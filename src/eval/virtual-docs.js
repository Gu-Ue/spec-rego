// L019-virtual-docs. Follow a data ref through the rule tree until it reaches a
// value. Only a read of a whole package needs all of its children's documents.

import { defaultValue } from '../core/definitions.js';
import { CODES, regoError } from '../core/errors.js';
import { evaluate, intercept } from '../core/eval.js';
import { landedRule } from '../core/landed.js';
import { defineHook } from '../core/registry.js';
import { childOf, nodeAt, sortTree } from '../core/rule-tree.js';
import { entriesOf } from '../core/rule-values.js';
import { EMPTY_OBJECT, equal, isObject, objectOf } from '../core/value.js';
import { baseStep, valueStep, walkWithStep } from './eval/lookup.js';
import { refDocument } from './virtual-docs/heads.js';

const prepared = new WeakSet();

// Extend has in place so every reader (including an object rule reading a child)
// can ask for any document. Keep the cache's own storage and default handling.
function prepare(ctx) {
  const { cache } = ctx;
  if (prepared.has(cache)) return;
  prepared.add(cache);
  sortTree(ctx.program.tree);
  const known = cache.has.bind(cache);
  cache.has = (rules) => {
    if (known(rules)) {
      if (rules?.kind === 'complete' && rules.default && cache.get(rules) === undefined) {
        cache.set(rules, defaultValue(rules, ctx));
      }
    } else if (rules?.kind === 'object' || rules?.kind === 'ref') {
      const evaluateRule = landedRule(rules.kind, 'value');
      const value = evaluateRule ? evaluateRule(rules, ctx)
        : refDocument(nodeAt(ctx.program.tree, rules.path), ctx, documentOf);
      cache.set(rules, value);
    } else return false;
    return true;
  };
}

function documentOf(node, ctx) {
  const replaced = ctx.overrides?.dataPath;
  if (replaced && node.path.length === replaced.length
    && node.path.every((key, i) => equal(key, replaced[i]))) {
    return replaced.reduce((value, key) => baseStep(value, key), ctx.data);
  }
  if (node.rules === null) return objectOf(childDocuments(node, ctx));
  if (node.rules.kind === 'function') return undefined;
  if (ctx.cache.has(node.rules)) return ctx.cache.get(node.rules);
}

function* childDocuments(node, ctx) {
  for (const child of node.children.values()) {
    const value = documentOf(child, ctx);
    if (value !== undefined) yield [child.key, value];
  }
}

function extent(node, ctx) {
  prepare(ctx);
  const value = documentOf(node, ctx);
  return isObject(value) ? value : EMPTY_OBJECT;
}

// The evaluation core's shallow merge until L020. At a shared key a virtual
// object replaces a base object, even when the virtual object is empty.
function merged(node, base, ctx) {
  const value = documentOf(node, ctx);
  if (base === undefined || !isObject(value) || node.rules?.kind === 'complete') return value;
  if (value.size === 0) return base;
  if (!isObject(base) || base.size === 0) return value;
  const overlay = value.entries().map(([key, v]) => {
    const prior = base.get(key);
    const empty = isObject(v) && v.size === 0;
    return [key, empty && prior !== undefined && !isObject(prior) ? prior : v];
  });
  return objectOf([...base, ...overlay]);
}

function lookup(node, child, key, ctx) {
  if (node.rules === null) return undefined;
  if (node.rules.kind === 'ref') return refDocument(node, ctx, documentOf, key);
  const value = landedRule('object', 'lookup')(node.rules, key, ctx);
  if (value !== undefined && child !== undefined) {
    const other = documentOf(child, ctx);
    if (other !== undefined && !equal(value, other)) {
      throw regoError(CODES.evalConflict, 'object keys must be unique');
    }
  }
  return value;
}

function* dispatch(node, base, path, at, env) {
  for (const [key, bound] of evaluate(path[at], env)) {
    const child = childOf(node, key);
    const hit = lookup(node, child, key, bound.ctx);
    if (hit === undefined) yield* walk(child, baseStep(base, key), path, at + 1, bound);
    else yield* walkWithStep(hit, path, at + 1, bound, valueStep);
  }
}

function* walkPackage(node, base, path, at, env) {
  const name = path[at].name;
  if (base === undefined || (isObject(base) && base.size === 0)) {
    // Stay on the tree. An early exit need never evaluate the next sibling.
    for (const child of node.children.values()) {
      yield* walk(child, undefined, path, at + 1, env.bind(name, child.key));
    }
    return;
  }
  // The merged keys are in value order. A path continuing into base data
  // still uses the store's string indices and number-to-string conversion.
  for (const [key, value] of entriesOf(merged(node, base, env.ctx))) {
    const step = childOf(node, key) ? valueStep : baseStep;
    yield* walkWithStep(value, path, at + 1, env.bind(name, key), step);
  }
}

function* walk(node, base, path, at, env) {
  const replaced = env.ctx.overrides?.dataPath;
  if (replaced && node && nodeAt(env.ctx.program.tree, replaced) === node) {
    yield* walkWithStep(base, path, at, env, valueStep);
    return;
  }
  if (!node || (at < path.length && !node.rules && !node.children.size)) {
    yield* walkWithStep(base, path, at, env, baseStep);
    return;
  }
  const segment = path[at];
  const open = segment?.kind === 'Var' && !env.isBound(segment.name);
  if (open && !node.rules) {
    yield* walkPackage(node, base, path, at, env);
  } else if (!segment || open || ['complete', 'set', 'function'].includes(node.rules?.kind)) {
    yield* walkWithStep(merged(node, base, env.ctx), path, at, env, valueStep);
  } else {
    yield* dispatch(node, base, path, at, env);
  }
}

defineHook('extent', extent);
intercept('node', 'Ref', ({ head, path }, env, next) => {
  if (head.kind !== 'Var' || head.name !== 'data' || env.isBound('data')) return next();
  prepare(env.ctx);
  return walk(env.ctx.program.tree, env.ctx.data, path, 0, env);
});
