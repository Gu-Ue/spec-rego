// L018-ref-heads. Exercise the rule tree, head evaluation and reference walker together.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

function run(source, query, extra = {}) {
  const modules = Array.isArray(source) ? source : ['package test\n' + source];
  return rego({ modules, query, ...extra });
}

function rows(source, query, extra) {
  return JSON.parse(run(source, query, extra)).map((row) => row.bindings);
}

function check(source, expected, path = 'data.test.p', extra) {
  assert.deepEqual(rows(source, 'v := ' + path, extra), [{ v: expected }]);
}

function conflict(source, query = 'data.test.p') {
  assert.throws(() => run(source, query), { code: 'eval_conflict_error', message: 'object keys must be unique' });
}

const input = { input: '["b","a"]' };
const simple = 'p[k].x := 1 if k := "a"';
const duplicate = simple + '\np[j].x := 2 if j := "a"';
const siblings = duplicate + '\np[k].x := 3 if k := "b"\np[k].y := 4 if k := "a"';

test('a general head builds an object per variable key', () => {
  check('p[k].x := i if k := input[i]', { b: { x: 0 }, a: { x: 1 } }, undefined, input);
  check('p[k][j] if { k := "a"; j := ["b","c"][_] }', { a: { b: true, c: true } });
  check('p.q[k].r[j].s := null if { k := 2; j := "j" }', { q: { 2: { r: { j: { s: null } } } } });
  check('p[k][k] = false if k := "a"', { a: { a: false } });
});

test('head terms bind each other and can read sibling rules', () => {
  check('p[input[i]].r := i', { b: { r: 0 }, a: { r: 1 } }, undefined, input);
  check('p[k].r := input[k]', { 0: { r: 'b' }, 1: { r: 'a' } }, undefined, input);
  check('p[k] contains input[k]', { 0: ['b'], 1: ['a'] }, undefined, input);
  check('p[k].v := data.test.s[k]\ns := {"q": 9}', { q: { v: 9 } });
  check('index := "key"\np[index].z := index', { key: { z: 'key' } });
  check('f(x) := x\np[f("a")].z := 4', { a: { z: 4 } });
  check('p[data.k].z := 1', { name: { z: 1 } }, undefined, { data: '{"k":"name"}' });
});

test('an empty partial document is defined and undefined branches add no keys', () => {
  check('p[input.none].x := true', {});
  check('p[k].v := input.missing if k := "a"', {});
  check('p[k].x := 7 if { k := "a"; false }\np.b.y := 2 if false', {});
  check('p[input.none].x := true\np.c := 4\np.f(x) := x', { c: 4 });
  check('p[k].x contains input.missing if k := "a"', {});
});

test('contains collects unique elements in order and combines ground and dynamic sets', () => {
  check('p[k] contains 2 if k := "a"\np.a contains 1\np.a contains 2', { a: [1, 2] });
  const nested = 'p[k].s contains i if { k := "a"; i := [2,1,2][_] }\np.a.s contains 3';
  check(nested, { a: { s: [1, 2, 3] } });
  check(nested, 2, 'data.test.p.a.s[2]');
  assert.deepEqual(rows(nested, 'v := data.test.p.a.s[4]'), []);
  check('p[k][i] contains "x" if { k := "a"; i := "b" }', 'x', 'data.test.p.a.b.x');
});

test('complete values must agree and cannot be extended', () => {
  check(simple + '\np.a.x := 1', { a: { x: 1 } });
  conflict(duplicate);
  conflict('p[k].x := i if k := ["a","a"][i]');
  conflict(simple + '\np.a.x := 2');
  conflict(simple + '\np.a := 1');
  conflict(simple + '\np.a.x.y := 2');
  const object = 'p[k].x := {"y":{"z":1}} if k := "a"';
  for (const suffix of ['z := 2', 'w := 2', 'z := 1']) conflict(object + '\np.a.x.y.' + suffix);
  conflict(simple + '\np[k].x contains 1 if k := "a"');
  conflict(simple + '\np.a contains "x"');
  conflict('p[k].x := {1} if k := "a"\np.a.x contains 1');
});

test('object and ref definitions at one prefix merge in either order', () => {
  for (const reverse of [false, true]) {
    const together = (rule) => (reverse ? rule + '\n' + simple : simple + '\n' + rule);
    const disjoint = together('p[j] := 7 if j := "b"');
    check(disjoint, { a: { x: 1 }, b: 7 });
    check(disjoint, 7, 'data.test.p.b');
    check(disjoint, 1, 'data.test.p.a.x');
    conflict(together('p[k] := {"x":1} if k := "a"'));
    conflict(together('p[k] := 1 if k := "a"'), 'data.test.p.a.x');
  }
});

test('child objects, refs and ground documents merge at different depths', () => {
  const src = simple + '\np.a[j] := 2 if j := "y"\np.a[k].deep := 3 if k := "z"\np.b := 4';
  check(src, { a: { x: 1, y: 2, z: { deep: 3 } }, b: 4 });
  check(src, 3, 'data.test.p.a.z.deep');
  conflict(simple + '\np.a[j] := 2 if j := "x"');
  check(simple + '\np.b.y := p.a.x', { a: { x: 1 }, b: { y: 1 } });
});

test('a ground, bound or computed key selects a prefix before conflicts', () => {
  check(siblings, 3, 'data.test.p.b.x');
  check(siblings, 4, 'data.test.p.a.y');
  check(siblings, { x: 3 }, 'data.test.p.b');
  assert.deepEqual(rows(siblings, 'k := "b"; v := data.test.p[k].x'), [{ k: 'b', v: 3 }]);
  assert.deepEqual(rows(siblings, 'v := data.test.p[input[i]].x', { input: '["b","c"]' }), [{ i: 0, v: 3 }]);
  check(siblings, 3, 'data[input.pkg].p[input.k].x', { input: '{"pkg":"test","k":"b"}' });
  assert.deepEqual(rows(siblings, 'v := data.test.p.none'), []);
  conflict(siblings, 'data.test.p.a');
  conflict(siblings, 'data.test.p[k].y');
  conflict(siblings, 'data.test');
  conflict(siblings, 'data.test[k]');
});

test('lookup through an object ancestor and a ground child skips conflicting siblings', () => {
  const src = 'p[j] := 4 if j := "q"\n' + siblings.replaceAll('p[', 'p.inner[');
  check(src, 3, 'data.test.p.inner.b.x');
  check(src, 4, 'data.test.p.q');
  conflict(src);
  check(simple + '\np.b := 2\np.b := 3', 1, 'data.test.p.a.x');
  check(siblings + '\nanswer := p.b.x', 3, 'data.test.answer');
  check(simple + '\np[j].x := s[j] if j := "b"\ns.b := 1\ns.b := 2', 1, 'data.test.p.a.x');
});

test('queries above, at and below a nested prefix and iteration', () => {
  const src = 'p.q[k].s := i if k := ["a","b"][i]';
  const doc = { a: { s: 0 }, b: { s: 1 } };
  check(src, { p: { q: doc } }, 'data.test');
  check(src, doc, 'data.test.p.q');
  check(src, 1, 'data.test.p.q.b.s');
  assert.deepEqual(rows(src, 'v := data.test.p.q[i].s'), [{ i: 'a', v: 0 }, { i: 'b', v: 1 }]);
  assert.deepEqual(rows(src, 'v := data.test.p[i].a.s'), [{ i: 'q', v: 0 }]);
});

for (const key of ['null', 'true', 'false', '1', '[1,2]', '{"id":1}', '{1,2}']) {
  test('a dynamic key can be ' + key, () => {
    check('p[k].x := 8 if k := ' + key, 8, 'data.test.p[' + key + '].x');
  });
}

test('composite key terms and numeric equivalence preserve the first spelling', () => {
  check('p[[1,2]].v := 3', 3, 'data.test.p[[1.0,2]].v');
  check('p[{"a":1}].x := 7', 7, 'data.test.p[{"a":1}].x');
  check('p[{2,1}].x := 7', 7, 'data.test.p[{1,2}].x');
  const numeric = 'p[k].x := 1 if k := 1.0\np[1].y := 2';
  check(numeric, { x: 1, y: 2 }, 'data.test.p[1e0]');
  assert.match(run(numeric, 'data.test.p'), /"1\.0":\{"x":1,"y":2\}/);
  assert.deepEqual(rows(simple + '\nq[1] := "one"', 'v := data.test.q[1.0]'), []);
});

test('ordinary complete, default and else neighbors keep their evaluators', () => {
  const src = simple + '\ndefault p.other := 7\np.other := 1 if false\np.choice := 2 if false else := 8';
  check(src, { a: { x: 1 }, other: 7, choice: 8 });
  check(src + '\nanswer := p.other', 7, 'data.test.answer');
  check(src + '\nanswer := p', { a: { x: 1 }, other: 7, choice: 8 }, 'data.test.answer');
});

test('multiple modules can contribute to a nested package', () => {
  const modules = ['package test.lib\n' + simple, 'package test.lib.p.a\ny := 2', 'package test.lib\np[j] := 3 if j := "b"'];
  check(modules, { a: { x: 1, y: 2 }, b: 3 }, 'data.test.lib.p');
  check(modules, 2, 'data.test.lib.p.a.y');
});

test('builtin errors are guarded per body and head environment', () => {
  const failure = { code: 'eval_builtin_error', message: 'div: divide by zero' };
  for (const [rule, value] of [
    ['p[i].x := 4/i if i := [0,2][_]', { 2: { x: 2 } }],
    ['p[i].x := 1 if { i := [0,2][_]; 4/i }', { 2: { x: 1 } }],
    ['p[4/i].x := i if i := [0,2][_]', { 2: { x: 2 } }],
    ['p[i] contains 4/i if i := [0,2][_]', { 2: [2] }],
  ]) {
    check(rule, value);
    assert.throws(() => run(rule, 'data.test.p', { strict: true }), failure);
  }
  check('p[1/0].x := 1\n' + simple, { a: { x: 1 } });
  check('p[i].x := 4/input[i]', { 1: { x: 2 } }, undefined, { input: '[0,2]' });
});

const keywords = ['as', 'contains', 'default', 'else', 'every', 'false', 'if', 'import',
  'in', 'not', 'null', 'package', 'some', 'true', 'with'];
for (const name of keywords) {
  test(name + ' in a body and set heads', () => {
    const head = name + '.items';
    check('p if { ' + head + ' = {"a"}; items.' + name + ' == {"b"} }\n' +
      head + ' contains "a"\nitems.' + name + ' contains "b"', true);
  });
}

test('scalar keywords in term position require adjacent dots and fields', () => {
  check('p := true.foo\ntrue.foo := 7', 7);
  check('p := [false.foo,null.foo]\nfalse.foo := 1\nnull.foo := 2', [1, 2]);
  for (const query of ['true .foo', 'false. foo', '"x".foo', 'null.']) {
    assert.throws(() => run(simple, query), { code: 'rego_parse_error' });
  }
});

test('modules checks still reject unsafe names, recursion, undefined calls and other mixtures', () => {
  const rejected = (src, code) => assert.throws(() => run(src, 'true'), { code });
  rejected('p[k].x := 1', 'rego_unsafe_var_error');
  rejected('p[p.a].x := 1', 'rego_recursion_error');
  rejected('p[k].x := p if k := "a"', 'rego_recursion_error');
  rejected('p[k].x := p[k]', 'rego_recursion_error');
  rejected('p[missing(1)].x := 2', 'rego_type_error');
  rejected('input[k].x := 1 if k := "b"', 'rego_compile_error');
  for (const other of ['p := 7', 'p contains 1', 'p(x) := x', 'default p := 0']) {
    rejected(simple + '\n' + other, 'rego_type_error');
  }
  const mixed = simple + '\np[j] := 1 if j := "b"';
  rejected(mixed + '\nq[k].s := 1', 'rego_unsafe_var_error');
  rejected(mixed + '\nq := missing(2)', 'rego_type_error');
  rejected(mixed + '\nq := q', 'rego_recursion_error');
  rejected(mixed + '\nq := true\nq contains 1', 'rego_type_error');
});

test('a projection leaves the whole value uncached and a later whole read can be reused', () => {
  conflict(siblings, 'v := data.test.p.b.x; w := data.test.p');
  const src = simple + '\np.other := 2';
  assert.deepEqual(rows(src, 'v := data.test.p; w := data.test.p.other'), [{ v: { a: { x: 1 }, other: 2 }, w: 2 }]);
});

test('a separate input context has its own cache', () => {
  const query = 'x := data.test.p; y := data.test.p with input as "y"; z := data.test.p';
  const doc = { x: { item: 1 } };
  assert.deepEqual(rows('p[input].item := 1', query, { input: '"x"' }), [{ x: doc, y: { y: { item: 1 } }, z: doc }]);
});

test('unrelated base paths still use store lookup and base conflicts stay compile errors', () => {
  check(simple, 'one', 'data.other[1]', { data: '{"other":{"1":"one"}}' });
  assert.throws(() => run(simple, 'true', { data: '{"test":{"p":{}}}' }), { code: 'rego_compile_error' });
});

test('a default without a matching definition and an empty ground set are documents', () => {
  const src = simple + '\ndefault p.fallback := false\np.empty contains 1 if false';
  check(src, { a: { x: 1 }, fallback: false, empty: [] });
});

test('an operator in an early rule resolves later keyword heads', () => {
  check('p := 1 + 2\ndefault.foo contains "a"', { foo: ['a'] }, 'data.test.default');
  check('foo.else contains 1 + 2\nelse.foo contains "b"', { foo: ['b'] }, 'data.test.else');
});
