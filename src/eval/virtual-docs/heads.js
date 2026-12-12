// Dynamic portions of ref heads below a virtual document's ground prefix.

import { Env } from '../../core/env.js';
import { CODES, RegoError, regoError } from '../../core/errors.js';
import { evalBody, evaluate } from '../../core/eval.js';
import { childOf } from '../../core/rule-tree.js';
import { withDocuments } from '../../core/rule-values.js';
import { refPathText } from '../../core/text.js';
import { equal, keyOf, objectOf, setOf } from '../../core/value.js';

function conflict() {
  throw regoError(CODES.evalConflict, 'object keys must be unique');
}

// A branch is distinct from an object assigned as a whole. Delay creating
// either until the head has yielded a value, so undefined leaves leave no keys.
function insert(root, path, value, contains) {
  let slot = root;
  for (const key of path) {
    if (slot.members || slot.value !== undefined) conflict();
    const children = slot.children ??= new Map();
    const id = keyOf(key);
    if (!children.has(id)) children.set(id, { key });
    slot = children.get(id);
  }
  if (slot.children) conflict();
  if (contains) {
    if (slot.value !== undefined) conflict();
    (slot.members ??= []).push(value);
  } else if (slot.members) conflict();
  else if (slot.value === undefined) slot.value = value;
  else if (!equal(value, slot.value)) conflict();
}

function finish(slot) {
  if (slot.members) return setOf(slot.members);
  if (!slot.children) return slot.value;
  return objectOf([...slot.children.values()].map((child) => [child.key, finish(child)]));
}

function* guarded(ctx, values) {
  try {
    yield* values;
  } catch (error) {
    if (!(error instanceof RegoError) || ![CODES.evalType, CODES.evalBuiltin].includes(error.code)) throw error;
    ctx.builtinErrors.push(error);
    if (ctx.strict) throw error;
  }
}

function collect(root, rule, env, at, path, filter) {
  const segment = rule.ref.path[at];
  if (segment) {
    for (const [key, bound] of guarded(env.ctx, evaluate(segment, env))) {
      if (filter === undefined || equal(key, filter)) {
        collect(root, rule, bound, at + 1, [...path, key]);
      }
    }
    return;
  }
  const term = rule.key ?? rule.value;
  if (term === null) insert(root, path, true, false);
  else for (const [value] of guarded(env.ctx, evaluate(term, env))) {
    insert(root, path, value, rule.key !== null);
  }
}

function contribute(root, rule, ctx, filter) {
  const start = rule.ref.path.findIndex((term) => term.kind !== 'Scalar');
  for (const branch of [rule, rule.else]) {
    if (!branch) break;
    let held = false;
    for (const env of guarded(ctx, evalBody(branch.body, Env.of(ctx)))) {
      held = true;
      collect(root, branch, env, start, [], filter);
    }
    if (held) break;
  }
}

const active = new WeakMap();

// A filtered read builds only one subtree, never entering the rest of an
// unmatched head. A miss lets the caller continue lazily down the static tree.
export function refDocument(node, ctx, documentOf, filter) {
  const { rules } = node;
  const stack = active.get(ctx) ?? [];
  const at = stack.indexOf(rules);
  if (at >= 0) {
    const name = refPathText(rules.path);
    const cycle = stack.slice(at).map((rs) => refPathText(rs.path)).concat(name);
    throw regoError(CODES.recursion, `rule ${name} is recursive: ${cycle.join(' -> ')}`);
  }
  active.set(ctx, stack);
  stack.push(rules);
  try {
    const root = { children: new Map() };
    for (const rule of rules.rules) contribute(root, rule, ctx, filter);
    const value = finish(root);
    const read = (child) => documentOf(child, ctx);
    if (filter === undefined) return withDocuments(value, node.children.values(), read);
    const child = childOf(node, filter);
    if (!child || !value.has(filter)) return value.get(filter);
    return withDocuments(value, [child], read).get(filter);
  } finally {
    stack.pop();
  }
}
