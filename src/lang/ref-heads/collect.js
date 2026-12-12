// Collect just the definitions whose paths overlap the requested prefix. A leaf
// above the end of that prefix can still be read through (an array or a set, say).
import { Env } from '../../core/env.js';
import { CODES, RegoError, regoError } from '../../core/errors.js';
import { evalLiteral } from '../../core/eval.js';
import { headValues } from '../../core/rule-values.js';
import { refPathText } from '../../core/text.js';
import { equal } from '../../core/value.js';
import { ruleSetValue } from '../../eval/eval/rules.js';
import { document, insert } from './tree.js';

const active = new WeakMap();
const implicit = { kind: 'Scalar', value: true, text: 'true' };

// Guard each literal separately so a failed call does not discard later body
// environments. Demands from complete rules and document conflicts pass through.
function* guarded(ctx, results) {
  try {
    yield* results;
  } catch (err) {
    if (!(err instanceof RegoError) || ![CODES.evalBuiltin, CODES.evalType].includes(err.code)) throw err;
    if (ctx.builtinErrors.at(-1) !== err) ctx.builtinErrors.push(err);
    if (ctx.strict) throw err;
  }
}

function* answers(body, env, accepts, i = 0) {
  if (!accepts(env)) return;
  if (i === body.length) yield env;
  else for (const next of guarded(env.ctx, evalLiteral(body[i], env))) yield* answers(body, next, accepts, i + 1);
}

function matches(keys, wanted, env) {
  for (let i = 0; i < keys.length && i < wanted.length; i++) {
    const key = keys[i];
    const known = key.kind === 'Scalar' ? key.value : key.kind === 'Var' ? env.lookup(key.name) : undefined;
    if (known !== undefined && !equal(known, wanted[i])) return false;
  }
  return true;
}

function contribute(rule, path, wanted, ctx, root) {
  const start = rule.ref.path.findIndex((term) => term.kind !== 'Scalar');
  const keys = rule.ref.path.slice(start);
  const contains = rule.kind === 'ref' && rule.key !== null;
  const terms = [...keys, contains ? rule.key : rule.value ?? implicit];
  const accept = (i, key) => i === keys.length || i >= wanted.length || equal(key, wanted[i]);
  for (const env of answers(rule.body, Env.of(ctx), (e) => matches(keys, wanted, e))) {
    for (const tuple of guarded(ctx, headValues(terms, env, accept))) {
      const value = tuple.pop();
      insert(root, path.concat(tuple), contains ? 'set' : 'complete', contains ? [value] : value);
    }
  }
}

function definitions(rs, path, wanted, ctx, root) {
  if (!active.has(ctx)) active.set(ctx, []);
  const stack = active.get(ctx);
  const from = stack.indexOf(rs);
  if (from >= 0) {
    const cycle = stack.slice(from).concat(rs).map((item) => refPathText(item.path));
    throw regoError(CODES.recursion, `rule ${cycle[0]} is recursive: ${cycle.join(' -> ')}`);
  }
  stack.push(rs);
  try {
    for (const rule of rs.rules) contribute(rule, path, wanted, ctx, root);
  } finally {
    stack.pop();
  }
}

function collect(node, path, wanted, ctx, root) {
  const rs = node.rules;
  if (rs?.kind === 'function') return;
  if (rs?.kind === 'complete' || rs?.kind === 'set') {
    const value = ruleSetValue(rs, ctx);
    if (value !== undefined) insert(root, path, rs.kind, value);
    return;
  }
  // A partial rule defines an empty object even if none of its bodies hold.
  // Intermediate paths to undefined complete rules contribute nothing.
  if (path.length && (rs || !node.children.size)) insert(root, path, 'branch');
  if (rs) definitions(rs, path, wanted, ctx, root);
  for (const child of node.children.values()) {
    if (wanted.length && !equal(child.key, wanted[0])) continue;
    collect(child, [...path, child.key], wanted.slice(1), ctx, root);
  }
}

export function assemble(node, wanted, ctx) {
  const root = { kind: 'branch', children: new Map() };
  collect(node, [], wanted, ctx, root);
  return document(root);
}
