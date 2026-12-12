// L032-declarations: declaration order through rego(), and the scope walk on its own. A few of the bodies
// below meet an earlier stage's check, or use a term whose syntax is still another leaf's to supply.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { checkDeclarations } from '../src/compiler/declarations.js';
import { parseQuery } from '../src/parser/parser.js';

function errors(run, messages, context) {
  const code = 'rego_compile_error';
  assert.throws(run, (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', code, messages[0]]);
    assert.deepEqual(err.errors, messages.map((message) => ({ code, message })));
    return true;
  }, context);
}

const reject = (query, ...messages) => errors(() => rego({ query }), messages, query);
const check = (query, rules = []) => checkDeclarations({ modules: [{ rules }], query });
const refuses = (body, ...messages) => errors(() => check(body), messages);
const variable = (name) => ({ kind: 'Var', name });
const expr = (term) => ({ kind: 'Expr', term });
const closure = (kind, body, term = variable('x')) => ({ kind, body: parseQuery(body), term });

// Single-row queries with one expression per semicolon. Assignments and comparisons contribute true.
function row(query, bindings, values = [], extra = {}) {
  const expressions = query.split('; ').map((text, i) => ({ text, value: values[i] ?? true }));
  assert.equal(rego({ query, ...extra }), JSON.stringify([{ bindings, expressions }]), query);
}

test('a direct read before assignment includes unification, calls and ref heads', () => {
  for (const query of [
    'y := x; x := 1', 'x > 0; x := 1', 'x = 1; x := 2', 'count(x); x := [1]',
    'x[0] == 1; x := [1]', 'y := x.a; x := 1', 'y := x; assign(x, 1)', 'x = 1; [x] := [1]',
  ]) reject(query, 'var x referenced above');
  reject('a.b == 1; a := 2', 'var a referenced above');
  reject('x := input[i]; i := 1', 'var i referenced above');
  row('count([1]); count := 2', { count: 2 }, [1]);
});

test('flat duplicates and self-references keep the messages of the modules stage', () => {
  for (const query of ['x := 1; x := 2', 'x := 1; some x', '[x,x] := [1,2]']) reject(query, 'var x assigned above');
  for (const query of ['some x; x := 1', 'some x; some x']) reject(query, 'var x declared above');
  for (const query of ['x := x', '[x] := [x]', '{"a": x} := {"a": x}']) reject(query, 'var x referenced above');
  reject('[x,y] := [y,1]', 'var y referenced above');
});

test('a collection reads keys and values, and an assignment binds only values in key order', () => {
  for (const rhs of ['[a,b]', '{a,b}', '{a:b}']) {
    reject(`t := ${rhs}; a := 1; b := 2`, 'var a referenced above', 'var b referenced above');
  }
  reject('t := [a,b]; {"z":a,"a":[b]} := {"z":1,"a":[2]}', 'var b referenced above', 'var a referenced above');
  reject('{x: y} := {"a":1}; x := "a"', 'var x referenced above');
  reject('[x, {x:y}] := [1,{"a":1}]', 'var x referenced above');
  refuses(parseQuery('t := [a,b]; {k:a,"a":b} := input'), 'var a referenced above', 'var b referenced above');
});

test('assignment, unification and subsequent reads preserve the result', () => {
  row('x := 1; y := x', { x: 1, y: 1 });
  row('x := 1; x == 1', { x: 1 });
  row('some x; x = 1; y := x', { x: 1, y: 1 });
  row('[a, b] := [1, 2]; c := [b, a]', { a: 1, b: 2, c: [2, 1] });
});

test('wildcards never conflict, even when a pattern repeats their spelling', () => {
  row('_ := 1; _ := 2');
  row('[_, _] := [1, 2]');
  for (const name of ['_', '_$7']) {
    const v = variable(name);
    check([expr(v), { kind: 'Some', vars: [v, v] }]);
  }
  reject('y := _x; _x := 1', 'var _x referenced above');
});

test('only bare document reads conflict with a query declaration of the root', () => {
  reject('y := input; input := 2', 'var input referenced above');
  reject('y := data; data := 2', 'var data referenced above');
  reject('y := input; some input; input = 1', 'var input referenced above');
  reject('y := input; [input, x] := [1, 2]', 'var input referenced above');
  refuses(parseQuery('y := data; data := 2'), 'var data referenced above');
  row('input := 1; input', { input: 1 }, [true, 1]);
  row('[input, x] := [1, 2]', { input: 1, x: 2 });
  row('x := input.s; input := 2; input', { input: 2, x: 'x' }, [true, true, 2], { input: '{"s":"x"}' });
  row('input.x == 1; input := 2', { input: 2 }, [], { input: '{"x":1}' });
  row('x := data.s; data := 2; data', { data: 2, x: 4 }, [true, true, 2], { data: '{"s":4}' });
  check(parseQuery('some input; input = 1'));
});

test('with reads the replacement before assignment and ignores the target', () => {
  reject('x := 1 with input as x', 'var x referenced above');
  reject('true with input as x; x := 2', 'var x referenced above');
  row('true with input as 1; input := 2', { input: 2 });
  check(parseQuery('true with data[x] as 2; x := 1'));
});

test('errors in a right side and a with value precede those in the assignment pattern', () => {
  const [assignment] = parseQuery('[z,z] := 1 with input as 2');
  assignment.term.args[1] = closure('ArrayCompr', 'x := x');
  assignment.with[0].value = closure('SetCompr', 'some y; y := 2');
  refuses([assignment], 'var x referenced above', 'var y declared above', 'var z assigned above');
});

test('some and some-in check earlier reads and declarations in the same scope', () => {
  reject('x = 1; some x; x = 2', 'var x referenced above');
  reject('x = 1; some x in [2]', 'var x referenced above');
  reject('x = 1; y = 2; some y,x; x == y', 'var y referenced above', 'var x referenced above');
  reject('x := 1; some x in [2]', 'var x assigned above');
  for (const query of [
    'some x in [1]; x := 2', 'some x in [1]; some x in [2]', 'some x; some x in [1]', 'some x in [1]; some x; x == 1',
  ]) reject(query, 'var x declared above');
  reject('some k, v in [1]; k := 0; v := 1', 'var k declared above', 'var v declared above');
  reject('some y in x; x := [1]', 'var x referenced above');
  reject('some x in x', 'var x assigned before');
  check(parseQuery('some x in x'));
});

test('iteration variables may repeat within one key and value pattern', () => {
  row('some x, x in [0]', { x: 0 });
  assert.equal(rego({ query: 'some x, x in [1]' }), '[]');
  row('every x, x in [0] { x == 0 }');
  const [iteration] = parseQuery('some x, y in input');
  iteration.value = parseQuery('[x, {"a": [y, y]}]')[0].term;
  check([iteration]);
  refuses([iteration, ...parseQuery('x := 1; y := 2')], 'var x declared above', 'var y declared above');
  refuses([{ ...iteration, kind: 'Every', body: parseQuery('some y') }], 'var y declared above');
});

test('every binds its key and value in the body alone and reads its domain outside', () => {
  reject('every x in [1] { x := 2 }', 'var x declared above');
  reject('every x in [1] { some x; x == 1 }', 'var x declared above');
  reject('every k, v in [1] { v == 1; k := 2 }', 'var k declared above');
  reject('every k, v in [1] { k == 0; v := 2 }', 'var v declared above');
  reject('every y in x { y == 1 }; x := [1]', 'var x referenced above');
  row('every x in [1] { x == 1 }; x := 2', { x: 2 });
  check(parseQuery('x := 1; every x in [2] { x == 2 }'));
  check(parseQuery('every y in [1] { y == x }; x := 1'));
});

test('a read before an inner declaration may resolve to an outer declaration', () => {
  refuses(parseQuery('every y in [1] { z := x; x := 2 }'), 'var x referenced above');
  check(parseQuery('x := 1; every y in [1] { x := 2; x == 2 }'));
  check(parseQuery('x := 1; every y in [1] { z := x; x := 2; z == 1 }'));
  check(parseQuery('some x; every y in [1] { every z in [2] { x := x } }'));
  check(parseQuery('some x in [1]; every y in [1] { z := x; some x }'));
  refuses(parseQuery('every y in [1] { x := 1; x := 2 }'), 'var x assigned above');
  refuses(parseQuery('x == 1; every y in [1] { z := x; x := 2 }; x := 3'),
    'var x referenced above', 'var x referenced above');
});

test('rule bodies and alternatives are separate and their heads see their locals', () => {
  for (const rule of ['p := x if { y := x; x := 1 }', 'p := 0 if { false } else := x if { y := x; x := 1 }']) {
    errors(() => rego({ modules: [`package t\n${rule}`], query: 'data.t.p' }), ['var x referenced above']);
  }
  const modules = [`package t
p := x if { x := 1 }
q := x if { x := 2 }
f(a) := b if { b := a }
r[x] := 1 if { x := 1 }
s := x if { x := 1; false } else := x if { x := 2 }`];
  row('[data.t.p, data.t.q, data.t.f(3), data.t.r, data.t.s]', undefined, [[1, 2, 3, { 1: 1 }, 2]], { modules });
});

test('diagnostics follow module, rule, else and query order, once per name in each scope', () => {
  const modules = [
    'package t\np := 1 if { a := x; x := 1 } else := 2 if { b := y; y := 2 }\nq if { z = 1; z := 2 }',
    'package s\nr if { some k in [1]; k := 1 }',
  ];
  const query = 'x = 1; some x in [2]; some x in [3]; a := 1; some a in [1]';
  errors(() => rego({ modules, query }), [
    'var x referenced above', 'var y referenced above', 'var z referenced above',
    'var k declared above', 'var x referenced above', 'var a assigned above',
  ]);
  refuses(parseQuery('x := 1; x := 2; x := 3; some x; some y; some y; y := 3'),
    'var x assigned above', 'var y declared above');
});

test('comprehensions keep reads and declarations local, including in a head', () => {
  for (const kind of ['ArrayCompr', 'SetCompr']) {
    check([expr(closure(kind, 'x := 1')), ...parseQuery('x := 2')]);
    check([expr(closure(kind, 'y := x')), ...parseQuery('x := 2')]);
    check([...parseQuery('x := 1'), expr(closure(kind, 'y := x; x := 2'))]);
    refuses([expr(closure(kind, 'y := x; x := 2'))], 'var x referenced above');
    refuses([expr(closure(kind, '[x,x] := [1,2]'))], 'var x assigned above');
    refuses([expr(closure(kind, 'x := x'))], 'var x referenced above');
  }
  const inner = closure('ArrayCompr', 'x := x');
  check([expr(closure('ArrayCompr', 'x := 1', inner))]);
  const object = { kind: 'ObjectCompr', key: inner, value: variable('v'), body: parseQuery('x := 1; v := 2') };
  check([expr(object), ...parseQuery('v := 3')]);
  refuses([expr({ ...object, body: [], value: closure('SetCompr', 'some z; z := 2') })],
    'var x referenced above', 'var z declared above');
});

test('argument patterns bind across nested scopes and rule head terms are checked after the body', () => {
  const args = [parseQuery('[a, {"b": b}]')[0].term];
  const body = parseQuery('every i in [1] { a := a; b := b }; x := 1');
  const value = closure('ArrayCompr', 'x := x');
  check([], [{ args, body, value }]);
  check([], [{ args, body: parseQuery('a := 1; some b') }]);
  const ref = { path: [closure('ArrayCompr', 'a := a')] };
  errors(() => check([], [{ ref, key: closure('SetCompr', 'b := b'), body: [], value }]),
    ['var a referenced above', 'var b referenced above', 'var x referenced above']);
  errors(() => check([], [{ default: true, body: [], value }]), ['var x referenced above']);
});

test('explicit logical operands are separate bodies and implicit ones share the surrounding scope', () => {
  for (const kind of ['And', 'Or']) {
    const logic = { kind, left: parseQuery('x == 2'), right: parseQuery('some x') };
    check([logic, ...parseQuery('x := 2')]);
    refuses([{ ...logic, explicitLeft: false }, ...parseQuery('x := 1')], 'var x referenced above');
    refuses([{ ...logic, explicitRight: false }, ...parseQuery('x := 1')], 'var x declared above');
    refuses([{ ...logic, explicitLeft: false, explicitRight: false }], 'var x referenced above');
    refuses([{ kind, left: parseQuery('x := x'), right: parseQuery('x := x') }],
      'var x referenced above', 'var x referenced above');
  }
});

test('negation discards direct reads but still checks nested bodies and comprehensions', () => {
  check(parseQuery('not x == 1; x := 2'));
  check([{ kind: 'Not', body: parseQuery('y := x') }, ...parseQuery('x := 2')]);
  refuses([{ kind: 'Not', body: parseQuery('y := x; x := 1') }], 'var x referenced above');
  refuses([{ ...expr(closure('SetCompr', 'x := x')), negated: true }], 'var x referenced above');
});

test('template parts and non-variable ref heads are term positions', () => {
  const template = { kind: 'Template', parts: ['value ', variable('x')] };
  refuses([expr(template), ...parseQuery('x := 2')], 'var x referenced above');
  refuses(parseQuery('[x, 1][0]; x := 2'), 'var x referenced above');
});
