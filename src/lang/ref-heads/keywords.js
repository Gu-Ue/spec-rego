// A keyword immediately followed by a dot starts a name. The lexer keeps
// keywords distinct. Once a syntax entry has a parser, resolve the ambiguity
// for its remaining tokens too: an adjacent "else." can start the next rule.
import { CODES, regoError } from '../../core/errors.js';
import { defineSyntax, syntaxOf, wrapSyntax } from '../../core/registry.js';
import { KEYWORDS } from '../../core/syntax.js';
import { parseRefSuffixes } from '../../parser/expr.js';

const prepared = new WeakSet();

function names(p) {
  if (prepared.has(p)) return;
  prepared.add(p);
  for (let i = -p.mark().pos; p.peek(i).type !== 'eof'; i++) {
    const token = p.peek(i);
    if (token.type !== 'keyword') continue;
    const next = p.peek(i + 1);
    if (next.type === 'punct' && next.value === '.' && next.start === token.end) token.type = 'ident';
  }
}

const expression = syntaxOf('literal', 'ident');
wrapSyntax('literal', (key, parse) => {
  if (!parse && !KEYWORDS.includes(key)) return undefined;
  return (p, start) => {
    names(p);
    return (start.type === 'ident' || !parse ? expression : parse)(p, start);
  };
});

wrapSyntax('term', (_key, parse) => parse && ((p, start) => {
  names(p);
  return parse(p, start);
}));

// An operator in an early rule is another chance to resolve later rule heads
// before the parser reaches them. Operators with no entry keep the parser's
// own fallback, which a not-implemented error selects.
wrapSyntax('infix', (_key, parse) => (p, left, token) => {
  names(p);
  if (parse) return parse(p, left, token);
  throw regoError(CODES.notImplemented, 'spec-rego: not implemented: infix');
});

// A rule value may precede any registered literal or collection. The parser
// has already read true, false or null as a scalar when it encounters the dot.
defineSyntax('infix', '.', (p, left, dot) => {
  const token = p.peek(-2);
  if (left.kind !== 'Scalar' || token.end !== dot.start ||
      (left.value !== null && typeof left.value !== 'boolean')) p.fail('unexpected dot');
  const here = p.mark();
  p.reset({ ...here, pos: here.pos - 1 });
  const head = { kind: 'Var', name: token.value, text: token.text };
  return parseRefSuffixes(p, head, token, true);
});
