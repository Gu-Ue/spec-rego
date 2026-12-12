// L019-virtual-docs. Public results are sorted by row text. The evaluator's
// own iteration order and early exit are checked separately below.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { compileProgram } from '../src/core/compile.js';
import { Context, Env } from '../src/core/env.js';
import { evaluate, first } from '../src/core/eval.js';
import { hookOf } from '../src/core/registry.js';
import { nodeAt } from '../src/core/rule-tree.js';
import { EMPTY_OBJECT } from '../src/core/value.js';
import { parseModule, parseQuery } from '../src/parser/parser.js';
import { jsonOf } from '../src/result.js';

const policy = (rules) => ['package test\n' + rules];
const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const rows = (modules, query, extra) => JSON.parse(run(modules, query, extra)).map((row) => row.bindings);

function check(modules, query, expected, extra) {
  assert.deepEqual(rows(modules, query, extra), expected, query);
}

function value(modules, term, v, extra) {
  check(modules, term + ' = v', [{ v }], extra);
}

const conflict = { code: 'eval_conflict_error', message: 'object keys must be unique' };

test('extents include empty packages and omit functions and undefined rules', () => {
  const modules = ['package a.b', 'package a.c\np := 1 if false\nf(x) := x', 'package a.d\ndefault g(_) := 9'];
  value(modules, 'data', { a: { b: {}, c: {}, d: {} } });
  value(modules, 'data.a.b', {});
  value(modules, 'count(data.a)', 3);
  check(modules, 'data.a.c[k] = v', []);
  check(modules, 'data.a.c.p = v', []);
  check(modules, 'data.a.d[input] = v', [], { input: '"g"' });
  assert.throws(() => run(modules, 'data.a.c.f = v'), { code: 'rego_type_error' });
  value(modules, 'data.a.d.g(0)', 9);
});

test('default-only definitions, false, null and empty partial documents survive', () => {
  const modules = policy('default a := false\nb := null\ns contains 1 if false\no[k] := 1 if { k := "x"; false }');
  value(modules, 'data.test', { a: false, b: null, o: {}, s: [] });
  check(modules, 'data.test[k] = v', [
    { k: 'a', v: false }, { k: 'b', v: null }, { k: 'o', v: {} }, { k: 's', v: [] },
  ]);
  value(modules, 'data.test.s == set()', true);
  value(modules, 'data.test.o == {}', true);
  value(policy('default a.b.c := 2\na.b.c := 3 if false'), 'data.test.a', { b: { c: 2 } });
  value(policy('default a := 2\na := 3'), 'data.test', { a: 3 });
});

test('root and nested packages bind one variable per step', () => {
  const modules = ['package a.c\ny := 2', 'package a.b\nx := 1', 'package z'];
  const a = { b: { x: 1 }, c: { y: 2 } };
  check(modules, 'data[k] = v', [{ k: 'a', v: a }, { k: 'z', v: {} }]);
  check(modules, 'data.a[k] = v', [{ k: 'b', v: a.b }, { k: 'c', v: a.c }]);
  check(modules, 'data[k][j] = v', [{ j: 'b', k: 'a', v: a.b }, { j: 'c', k: 'a', v: a.c }]);
  check(modules, 'data[k][j][i] = v', [{ i: 'x', j: 'b', k: 'a', v: 1 }, { i: 'y', j: 'c', k: 'a', v: 2 }]);
  check(modules, 'data[k].c.y = v', [{ k: 'a', v: 2 }]);
  check(modules, 'data.a[_].x = v', [{ v: 1 }]);
  check(policy('p.a.a := 1\np.b.c := 2'), 'data.test.p[k][k] = v', [{ k: 'a', v: 1 }]);
});

test('data refs evaluate each key under the bindings from previous keys', () => {
  const modules = policy('a.p := 2\nb.p := 3');
  value(modules, 'data.test[input.key].p', 2, { input: '{"key":"a"}' });
  check(modules, 'k := "b"; data.test[k].p = v', [{ k: 'b', v: 3 }]);
  check(modules, 'data.test[["b","a"][i]].p = v', [{ i: 0, v: 3 }, { i: 1, v: 2 }]);
  check(modules, 'data.test[input[i]].p = v', [{ i: 0, v: 2 }, { i: 2, v: 2 }], { input: '["a","c","a"]' });
  check(modules, 'data.test[input.missing].p = v', []);
  check(modules, 'data := {"test":7}; data.test = v', [{ data: { test: 7 }, v: 7 }]);
});

test('iteration sees base and virtual keys together, with the existing shallow merge', () => {
  const modules = policy('p := 1');
  const extra = { data: '{"test":{"z":9},"a":0}' };
  check(modules, 'data.test[k] = v', [{ k: 'p', v: 1 }, { k: 'z', v: 9 }], extra);
  check(modules, 'data[k] = v', [{ k: 'a', v: 0 }, { k: 'test', v: { p: 1 } }], extra);
  value(modules, 'data.test', { p: 1, z: 9 }, extra);
  value(modules, 'data', { a: 0, test: { p: 1 } }, extra);
  value(['package test'], 'data.test', { z: 9 }, extra);
  value(modules, 'data.a', 0, extra);
  check(modules, 'data.missing[k] = v', [], extra);
});

test('a variable followed by an index keeps base and virtual lookup conventions separate', () => {
  const extra = { data: '{"items":[4,5],"prices":{"1":6}}' };
  check([], 'data[k]["01"] = v', [{ k: 'items', v: 5 }], extra);
  const modules = policy('p := 7');
  check(modules, 'data[k]["01"] = v', [{ k: 'items', v: 5 }], extra);
  check(modules, 'data[k][1] = v', [{ k: 'items', v: 5 }, { k: 'prices', v: 6 }], extra);
});

test('a replaced document in a derived context has its own keys and cache', () => {
  const modules = policy('p.a := 1\np.b := 2\nq := input.x');
  check(modules, 'data.test.p[k] = v with data.test.p as {"a":3,"c":4}', [{ k: 'a', v: 3 }, { k: 'c', v: 4 }]);
  check(modules, 'data.test.p[k] = v with data.test.p as {}', []);
  check(modules, 'data = v with data.test.p as {"a":3}', [{ v: { test: { p: { a: 3 } } } }]);
  check(modules, 'data.test = v with data.test.p as 7', [{ v: { p: 7 } }]);
  check(modules, 'data.test.q = x; data.test.q = y with input as {"x":2}; data.test.q = z',
    [{ x: 1, y: 2, z: 1 }], { input: '{"x":1}' });
  check(policy('p[x].r := input.a if x := "a"'), 'data.test.p = v; data.test.p = w with input as {"a":3}',
    [{ v: { a: { r: 2 } }, w: { a: { r: 3 } } }], { input: '{"a":2}' });
});

test('tree numbers use the written key, base and rule arrays have different indices', () => {
  const modules = policy('p[1] := "one"\na := [3,4]');
  const extra = { data: '{"test":{"p":{"1.0":"base"}},"items":[5,6]}' };
  value(modules, 'data.test.p[1]', 'one', extra);
  value(modules, 'data.test.p[1.0]', 'base', extra);
  check(modules, 'data.test.p[1.0] = v', []);
  value(modules, 'data.items["01"]', 6, extra);
  check(modules, 'data.test.a["1"] = v', []);
  value(modules, 'data.test.a[1.0]', 4);
  check(modules, 'data.test.a[k] = v', [{ k: 0, v: 3 }, { k: 1, v: 4 }]);
});

test('ground non-string children keep their types when bound', () => {
  const modules = policy('p[true] := 1\np[false] := 2\np[null] := 0\np[7] := 8');
  value(modules, 'data.test.p[true]', 1);
  value(modules, 'data.test.p[null]', 0);
  check(modules, 'data.test.p[k] = v', [{ k: 7, v: 8 }, { k: false, v: 2 }, { k: null, v: 0 }, { k: true, v: 1 }]);
  value(modules, 'data.test.p', { true: 1, false: 2, null: 0, 7: 8 });
});

test('partial sets, objects, complete objects and composite patterns', () => {
  const modules = policy('s contains 3\ns contains 2\no[[x,2]] := 5 if x := 1\np := {"x":4}');
  check(modules, 'data.test.s[k] = v', [{ k: 2, v: 2 }, { k: 3, v: 3 }]);
  value(modules, 'data.test.s[2]', 2);
  check(modules, 'data.test.s[0] = v', []);
  check(modules, 'data.test.o[k] = v', [{ k: [1, 2], v: 5 }]);
  check(modules, 'data.test.o[[i,2]] = v', [{ i: 1, v: 5 }]);
  value(modules, 'data.test.o[[1,2]]', 5);
  check(modules, 'data.test.p[k] = v', [{ k: 'x', v: 4 }]);
});

test('ground lookups isolate conflicts and whole documents report the first key in order', () => {
  const modules = policy('z := 1\nz := 2\nb := 3\nb := 4\na := 5');
  value(modules, 'data.test.a', 5);
  check(modules, 'data.test.missing = v', []);
  assert.throws(() => run(modules, 'data.test = v'), /rule data.test.b produced conflicting values/);
  assert.throws(() => run(modules, 'data.test[k] = v'), /rule data.test.b produced conflicting values/);
  const object = policy('p[x] := i if x := ["bad","ok","bad"][i]\np.fixed := 9');
  value(object, 'data.test.p.ok', 1);
  value(object, 'data.test.p.fixed', 9);
  assert.throws(() => run(object, 'data.test.p.bad = v'), conflict);
  assert.throws(() => run(object, 'data.test.p[k] = v'), conflict);
  assert.throws(() => run(policy('p[x] := 1 if x := "a"\np.a := 2'), 'data.test.p.a = v'), conflict);
});

test('rules read another package repeatedly through a diamond', () => {
  const modules = ['package leaf\ndefault n := 2', 'package middle\na := data.leaf\nb := data.leaf',
    'package top\np if data.middle == {"a":{"n":2},"b":{"n":2}}'];
  value(modules, 'data.top.p', true);
  check(modules, 'data.middle = x; data.middle = y', [{ x: { a: { n: 2 }, b: { n: 2 } }, y: { a: { n: 2 }, b: { n: 2 } } }]);
  assert.throws(() => run(policy('q := data.test'), 'data.test = v'), { code: 'rego_recursion_error' });
});

test('ref heads contribute paths under their ground prefix and coexist with static children', () => {
  const modules = policy('p.allow[x][y] if { x := "list"; y := "fruit" }\np.allow.see.all := true\np.other := 9');
  const allow = { list: { fruit: true }, see: { all: true } };
  value(modules, 'data.test.p', { allow, other: 9 });
  value(modules, 'data.test.p.allow', allow);
  value(modules, 'data.test.p.allow.list.fruit', true);
  value(modules, 'data.test.p.allow.see.all', true);
  check(modules, 'data.test.p.allow[k] = v', [{ k: 'list', v: allow.list }, { k: 'see', v: allow.see }]);
  value(modules, 'data[input.pkg].p[input.rule][input.action].fruit', true,
    { input: '{"pkg":"test","rule":"allow","action":"list"}' });
  check(modules, 'data.test.p.allow.none = v', []);
  value(policy('p[x] := 1 if x := "q"\np.fixed[t].r := 2 if t := "v"'), 'data.test.p', { q: 1, fixed: { v: { r: 2 } } });
});

test('ref keys can iterate, bind later keys and match composite patterns', () => {
  const modules = policy('p[input.keys[i]][i] := i');
  value(modules, 'data.test.p', { x: { 0: 0 }, y: { 1: 1 } }, { input: '{"keys":["x","y"]}' });
  value(modules, 'data.test.p', {});
  const keyed = policy('p[x].r := 2 if x := [1,2]');
  value(keyed, 'data.test.p[[1,2]].r', 2);
  check(keyed, 'data.test.p[[a,2]].r = v', [{ a: 1, v: 2 }]);
  check(keyed, 'data.test.p[k].r = v', [{ k: [1, 2], v: 2 }]);
  value(policy('p[x].r := 1 if x := null'), 'data.test.p[input].r', 1, { input: 'null' });
  value(policy('p[x].r := 1 if x := "q"\np[x].s := 2 if x := "q"'), 'data.test.p.q', { r: 1, s: 2 });
});

test('contains heads union members at each leaf', () => {
  const modules = policy('p[x] contains i if { x := "a"; i := [2,1,2][_] }\np[y] contains 3 if y := "a"');
  value(modules, 'data.test', { p: { a: [1, 2, 3] } });
  value(modules, 'data.test.p.a[2]', 2);
  check(modules, 'data.test.p.a[k] = v', [{ k: 1, v: 1 }, { k: 2, v: 2 }, { k: 3, v: 3 }]);
  check(modules, 'data.test.p.a[0] = v', []);
  value(policy('p[x].r contains 1 if x := "a"'), 'data.test.p.a.r', [1]);
});

test('filtered ref heads skip unrelated conflicts and deeper errors', () => {
  const modules = policy('p[x].r := i if x := ["bad","ok","bad"][i]');
  value(modules, 'data.test.p.ok.r', 1);
  check(modules, 'data.test.p.missing = v', []);
  for (const term of ['data.test', 'data.test.p', 'data.test.p[k]', 'data.test.p.bad.r']) {
    assert.throws(() => run(modules, term + ' = v'), conflict);
  }
  const broken = policy('p[x].r := 1 / 0 if x := "a"\np[x].r := 2 if x := "b"');
  value(broken, 'data.test.p.b.r', 2, { strict: true });
  value(broken, 'data.test.p', { b: { r: 2 } });
  assert.throws(() => run(broken, 'data.test.p = v', { strict: true }), { code: 'eval_builtin_error' });
  const deeper = policy('p[x][1 / 0] := 1 if x := "bad"\np[x].r := 2 if x := "b"');
  value(deeper, 'data.test.p.b.r', 2, { strict: true });
  const siblings = policy('p[x].r := 1 if x := "q"\np.a.z := 2\np.a.y := 3\np.a.y := 4');
  value(siblings, 'data.test.p.a.z', 2);
});

test('builtin errors skip a failed head value or body, preserving earlier answers', () => {
  const rules = 'p[x].r := 1 / n if n := [1,0,2][x]';
  const ctx = context(rules, 'data.test.p');
  const term = ctx.program.query[0].term;
  assert.equal(jsonOf(first(term, Env.of(ctx))[0]), '{"0":{"r":1},"2":{"r":0.5}}');
  assert.equal(ctx.builtinErrors.length, 1);
  assert.equal(ctx.builtinErrors[0].code, 'eval_builtin_error');
  first(term, Env.of(ctx));
  assert.equal(ctx.builtinErrors.length, 1);
  const body = policy('p[x].r := 1 if { x := "q"; 1 / 0 }\np[x].r := 2 if x := "b"');
  value(body, 'data.test.p', { b: { r: 2 } });
  assert.throws(() => run(body, 'data.test.p = v', { strict: true }), { code: 'eval_builtin_error' });
});

test('ref leaves preserve spelling, reject incompatible paths and detect recursion', () => {
  const agree = policy('p[x].r := 1.0 if x := "q"\np[x].r := 1 if x := "q"');
  assert.match(run(agree, 'data.test.p = v'), /"r":1\.0/);
  const branch = 'p[x].r := 1 if x := "q"';
  const deeper = 'p[x].r.s := 2 if x := "q"';
  for (const rules of [[branch, deeper], [deeper, branch], [branch, 'p.q := 2'], [branch, 'p[x].r contains 1 if x := "q"']]) {
    assert.throws(() => run(policy(rules.join('\n')), 'data.test.p = v'), conflict);
  }
  value(policy(branch + '\np.q := {"r":1}'), 'data.test.p.q', { r: 1 });
  const cycle = policy('p[x].r := data.test if x := "q"');
  assert.throws(() => run(cycle, 'data.test.p.q.r = v'), { code: 'rego_recursion_error' });
});

function context(rules, query) {
  const program = compileProgram([parseModule(policy(rules)[0], 0)], parseQuery(query));
  return new Context({ program, data: EMPTY_OBJECT });
}

test('extent hook works directly, including defaults and ref children in partial objects', () => {
  const ctx = context('default x := 3\ny[k] := 4 if k := "m"\ny.a[t].z := 5 if t := "b"', 'data.test');
  const extent = hookOf('extent');
  const node = nodeAt(ctx.program.tree, ['test']);
  assert.equal(jsonOf(extent(node, ctx)), '{"x":3,"y":{"a":{"b":{"z":5}},"m":4}}');
  assert.equal(jsonOf(extent(nodeAt(node, ['x']), ctx)), '{}');
  assert.equal(jsonOf(extent(nodeAt(node, ['y']), ctx)), '{"a":{"b":{"z":5}},"m":4}');
  assert.equal(jsonOf(extent(node, ctx.derive({}))), jsonOf(extent(node, ctx)));
});

test('the first binding can be consumed before a later conflict, in Rego key order', () => {
  const ctx = context('z := 1\nz := 2\na := 3', 'data.test[k]');
  const [answer, env] = first(ctx.program.query[0].term, Env.of(ctx));
  assert.equal(env.lookup('k'), 'a');
  assert.equal(jsonOf(answer), '3');
  const mixed = context('p[2] := 1\np[true] := 2\np[null] := 3\np[false] := 4', 'data.test.p[k]');
  const it = evaluate(mixed.program.query[0].term, Env.of(mixed));
  assert.deepEqual([...it].map(([, e]) => jsonOf(e.lookup('k'))), ['null', 'false', 'true', '2']);
});
