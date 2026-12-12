// L032-declarations: the order of a body's declarations (DESIGN.md "Compile stages"). The `locals` stage has
// checked the targets on a copy. Here the names still have their source spelling. A use before a declaration
// can name an enclosing local, but cannot name a local declared later in this body.
//
// Each Scope holds one body's declarations and the reads made there. Its children look out through it for a
// binding, never for a read. The only thing all the scopes write together is the list of compile errors.

import { children, walk } from '../core/ast-walk.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { ASSIGN, ROOT_DOCUMENTS } from '../core/syntax.js';
import { compare } from '../core/value.js';

const wildcard = (name) => name === '_' || name.startsWith('_$');
const root = (head) => head.kind === 'Var' && ROOT_DOCUMENTS.includes(head.name);
const comprehensions = new Set(['ArrayCompr', 'ObjectCompr', 'SetCompr']);

function assigns(call) {
  if (call.kind !== 'Call' || call.args.length !== 2) return false;
  if (call.infix === ':=') return true;
  if (call.target) return call.target.kind === 'builtin' && call.target.name === ASSIGN;
  return call.fn?.head?.name === ASSIGN && call.fn.path.length === 0;
}

// Skip a function's name and the root of a document path. A bare document, the head of an ordinary ref
// and terms in a path all count. The generic walk includes object keys and template parts.
function operands(node) {
  if (node.kind === 'Call') return node.fn?.path?.length ? node.fn.path.concat(node.args) : node.args;
  if (node.kind === 'Ref' && node.path.length && root(node.head)) return node.path;
  return children(node);
}

// Gather the names before binding any of them. Even a key deep in a pattern is read before its values bind.
// Scalar keys give an assignment its declaration order. Leave the original entries in source order.
function pattern(terms, assignment) {
  const names = [];
  const reads = [];
  function collect(term) {
    if (term.kind === 'Var') names.push(term.name);
    else if (term.kind === 'ArrayTerm') term.items.forEach(collect);
    else if (term.kind === 'ObjectTerm') {
      const pairs = term.entries.slice();
      if (assignment && pairs.every(([key]) => key.kind === 'Scalar')) {
        pairs.sort(([left], [right]) => compare(left.value, right.value));
      }
      for (const [key, value] of pairs) {
        reads.push(key);
        collect(value);
      }
    } else if (assignment && term.kind === 'Ref' && !term.path.length && root(term.head)) names.push(term.head.name);
    else reads.push(term);
  }
  for (const term of terms) if (term) collect(term);
  return { names, reads };
}

class Scope {
  constructor(errors, parent = null) {
    this.errors = errors;
    this.parent = parent;
    this.bindings = new Map();
    this.reads = new Set();
  }

  child() {
    return new Scope(this.errors, this);
  }

  outerBinding(name) {
    for (let scope = this.parent; scope; scope = scope.parent) {
      if (scope.bindings.has(name)) return true;
    }
    return false;
  }

  declare(name, how) {
    const earlier = this.bindings.get(name);
    if (wildcard(name) || earlier === 'argument' || earlier === 'reported') return;
    let reason;
    if (earlier) reason = earlier === 'assigned' ? 'assigned' : 'declared';
    else if (this.reads.has(name) && !this.outerBinding(name)) reason = 'referenced';
    if (reason) {
      this.errors.push({ code: CODES.compile, message: `var ${name} ${reason} above` });
      // This still binds the name for inner bodies. Further declarations here would repeat the error.
      this.bindings.set(name, 'reported');
    } else this.bindings.set(name, how);
  }

  term(node, excluded) {
    if (!node || node.kind === 'Scalar') return;
    if (node.kind === 'Var') {
      const { name } = node;
      if (!wildcard(name) && !this.bindings.has(name) && !excluded?.has(name)) this.reads.add(name);
      return;
    }
    if (comprehensions.has(node.kind)) {
      const inner = this.child();
      inner.body(node.body);
      inner.head(node);
      return;
    }
    if (Array.isArray(node.body)) this.nested(node);
    else for (const child of operands(node)) this.term(child, excluded);
  }

  head(node) {
    for (const segment of node.ref?.path ?? []) this.term(segment);
    this.term(node.term);
    this.term(node.key);
    this.term(node.value);
  }

  nested(node) {
    for (const term of children({ ...node, body: [], with: [] })) this.term(term);
    this.child().body(node.body);
  }

  // Repetitions within a single iteration pattern unify. A some-in domain naming its own variable belongs
  // to the earlier `assigned before` check. Reads in preceding literals still count.
  iteration(node) {
    const { names, reads } = pattern([node.key, node.value], false);
    const distinct = new Set(names);
    const every = node.kind === 'Every';
    this.term(node.domain, every ? undefined : distinct);
    const scope = every ? this.child() : this;
    for (const read of reads) scope.term(read);
    for (const name of distinct) scope.declare(name, every ? 'declared' : 'pattern');
    if (every) scope.body(node.body);
  }

  modifiers(node) {
    for (const modifier of node.with ?? []) this.term(modifier.value);
  }

  literal(node) {
    if (node.kind === 'Expr' && !node.negated && assigns(node.term)) {
      const [target, rhs] = node.term.args;
      this.term(rhs);
      this.modifiers(node);
      const { names, reads } = pattern([target], true);
      for (const read of reads) this.term(read);
      for (const name of names) this.declare(name, 'assigned');
      return;
    }
    if (node.kind === 'Some') {
      for (const variable of node.vars) this.declare(variable.name, 'declared');
    } else if (node.kind === 'SomeIn' || node.kind === 'Every') this.iteration(node);
    else if (node.kind === 'And' || node.kind === 'Or') {
      const left = node.explicitLeft === false ? this : this.child();
      left.body(node.left);
      const right = node.explicitRight === false ? this : this.child();
      right.body(node.right);
    } else if (Array.isArray(node.body)) this.nested(node);
    else this.term(node.term);
    this.modifiers(node);
  }

  body(literals) {
    for (const literal of literals) {
      // Discard the direct reads of a negation, but still check any scopes under it.
      const scope = literal.negated ? this.child() : this;
      scope.literal(literal);
    }
  }

  rule(rule) {
    walk(rule.args ?? [], (term) => {
      if (term.kind === 'Var' && !wildcard(term.name)) this.bindings.set(term.name, 'argument');
      return !comprehensions.has(term.kind);
    });
    this.body(rule.body);
    this.head(rule);
  }
}

/** Checks each rule, each of its alternatives and finally the query, leaving the program as written. */
export function checkDeclarations(program) {
  const errors = [];
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (let branch = rule; branch; branch = branch.else) new Scope(errors).rule(branch);
    }
  }
  new Scope(errors).body(program.query);
  if (errors.length) throw compileErrors(errors);
}

defineStage('declarations', checkDeclarations);
