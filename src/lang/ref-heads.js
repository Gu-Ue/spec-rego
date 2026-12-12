// L018-ref-heads. Rules with a dynamic suffix build a document at their
// ground prefix. A ground read can ask for just one part of that document.
import { writtenKey } from '../compiler/modules.js';
import { afterStages } from '../core/compile.js';
import { evaluate } from '../core/eval.js';
import { bindHeads } from '../core/iteration.js';
import { ruleEntries } from '../core/paths.js';
import { defineRule } from '../core/registry.js';
import { childOf, nodeAt } from '../core/rule-tree.js';
import { valueStep, walkWithStep } from '../eval/eval/lookup.js';
import { ruleSetValue } from '../eval/eval/rules.js';
import { assemble } from './ref-heads/collect.js';
import './ref-heads/keywords.js';

// At a shared prefix, p[k] := v is the one-segment form of a general
// rule. Normalize just that combination before modules checks the kinds.
// The key is already in the path. In a ref rule, key denotes "contains".
function groupRules(program) {
  const groups = new Map();
  for (const [path, rule] of ruleEntries(program)) {
    const end = path.indexOf(undefined);
    const id = JSON.stringify((end < 0 ? path : path.slice(0, end)).map(writtenKey));
    if (!groups.has(id)) groups.set(id, []);
    groups.get(id).push(rule);
  }
  for (const rules of groups.values()) {
    const kinds = new Set(rules.map((rule) => rule.kind));
    if (kinds.size !== 2 || !kinds.has('object') || !kinds.has('ref')) continue;
    for (const rule of rules) {
      if (rule.kind === 'object') {
        rule.kind = 'ref';
        rule.key = null;
      }
    }
  }
}

function prepare(program) {
  if (!program.modules.some((mod) => mod.rules.some((rule) => rule.kind === 'ref'))) return;
  groupRules(program);
  // Put iterating head refs at the end of the body. This exposes the bindings
  // to safety *before* recursion checking, and isolates builtin errors in a
  // head call to one iteration (p[i].r := 1/input[i]).
  const rules = program.modules.flatMap((mod) => mod.rules.filter((rule) => rule.kind === 'ref'));
  bindHeads({ modules: [{ rules }] });
}

// A partial object above a ref rule must also merge its children structurally.
// Keep the individual definitions intact and select the evaluator on the set.
const routes = new WeakSet();
function index(node) {
  let reaches = node.rules?.kind === 'ref';
  for (const child of node.children.values()) if (index(child)) reaches = true;
  if (reaches) {
    routes.add(node);
    if (node.rules?.kind === 'object') node.rules.kind = 'ref';
  }
  return reaches;
}

afterStages(({ tree }) => index(tree));

function value(rs, ctx) {
  return assemble(nodeAt(ctx.program.tree, rs.path), [], ctx);
}

function selected(node, keys, ctx) {
  // A completed whole value is safe to reuse. A projection, even a miss,
  // must never populate the whole-value cache.
  let result = ctx.cache.get(node.rules);
  if (result === undefined) result = keys.length ? assemble(node, keys, ctx) : ruleSetValue(node.rules, ctx);
  for (const key of keys) {
    result = valueStep(result, key);
    if (result === undefined) break;
  }
  return result;
}

function lookup(rs, key, ctx) {
  return selected(nodeAt(ctx.program.tree, rs.path), [key], ctx);
}

const open = (term, env) => term.kind === 'Var' && !env.isBound(term.name);

function* read(node, path, at, env, keys) {
  if (at === path.length || open(path[at], env)) {
    yield* walkWithStep(selected(node, keys, env.ctx), path, at, env, valueStep);
    return;
  }
  for (const [key, e] of evaluate(path[at], env)) yield* read(node, path, at + 1, e, [...keys, key]);
}

// Resolve computed segments once, retaining their bindings. When a path leaves
// the indexed subtree, give the existing data walker the keys already resolved.
function* route(ref, node, env, prefix, next) {
  const at = prefix.length;
  const { path } = ref;
  if (!routes.has(node) || (node.rules && node.rules.kind !== 'ref') || at === path.length) {
    yield* next({ ...ref, path: prefix.concat(path.slice(at)) }, env);
  } else if (node.rules) {
    yield* read(node, path, at, env, []);
  } else if (open(path[at], env)) {
    for (const [extent, e] of next({ ...ref, path: prefix }, env)) {
      yield* walkWithStep(extent, path, at, e, valueStep);
    }
  } else {
    for (const [key, e] of evaluate(path[at], env)) {
      const segment = { kind: 'Scalar', text: path[at].text, value: key };
      yield* route(ref, childOf(node, key), e, [...prefix, segment], next);
    }
  }
}

const wrappers = new WeakMap();
function wrapRef(next) {
  if (!wrappers.has(next)) {
    wrappers.set(next, (ref, env) => {
      const tree = env.ctx.program.tree;
      const data = ref.head.kind === 'Var' && ref.head.name === 'data' && !env.isBound('data');
      return data && routes.has(tree) ? route(ref, tree, env, [], next) : next(ref, env);
    });
  }
  return wrappers.get(next);
}

defineRule('ref', { prepare, value, lookup, wrapRef });
