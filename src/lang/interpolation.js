// L036-interpolation: Template strings `$"…{expr}…"` and `` $`…` ``: values as text, escapes, undefined parts. Its
// row is in DESIGN.md "Leaves".
//
// The `$` lexeme scans the whole template into one `template` token whose value is its parts: decoded text as
// strings and each `{expr}` as the expression's source, brace-balanced with strings, raw strings, nested templates
// and comments seen through. `\{` is a literal `{` in both forms; the quoted form takes the string escapes, the raw
// form none other. The `template` syntax parses each expression source into its term. A Template evaluates its parts
// left to right: a string value stands as itself, any other value in its Rego text (core/text.js), and an undefined
// part as `<undefined>`, the whole still defined; a part with several values gives the template several.

import { CODES, regoError } from '../core/errors.js';
import { evaluate } from '../core/eval.js';
import { defineBuiltin, defineLexeme, defineNode, defineSyntax } from '../core/registry.js';
import { textOf } from '../core/text.js';
import { parseQuery } from '../parser/parser.js';

const ESCAPES = { '"': '"', '\\': '\\', '/': '/', b: '\b', f: '\f', n: '\n', r: '\r', t: '\t' };
const HEX4 = /^[0-9a-fA-F]{4}$/;

function readEscape(s) {
  if (s.eof()) s.fail('unterminated template string');
  const ch = s.advance();
  if (ESCAPES[ch] !== undefined) return ESCAPES[ch];
  if (ch !== 'u') s.fail(`invalid escape \\${ch}`);
  const hex = s.source.slice(s.pos, s.pos + 4);
  if (!HEX4.test(hex)) s.fail('invalid \\u escape');
  for (let i = 0; i < 4; i++) s.advance();
  return String.fromCharCode(parseInt(hex, 16));
}

// A quoted string inside a template expression, consumed whole so its braces do not count.
function skipString(s) {
  s.advance();
  while (!s.eof()) {
    const ch = s.peek();
    if (ch === '"') {
      s.advance();
      return;
    }
    if (ch === '\n') s.fail('invalid newline in string');
    if (ch === '\\') {
      s.advance();
      if (!s.eof()) s.advance();
    } else {
      s.advance();
    }
  }
  s.fail('unterminated string');
}

// A raw string inside a template expression, consumed whole.
function skipRawString(s) {
  s.advance();
  while (!s.eof()) {
    if (s.advance() === '`') return;
  }
  s.fail('unterminated raw string');
}

// The expression after a template's `{`, consumed through its closing `}`; its source text is the answer.
function scanExpression(s) {
  const start = s.pos;
  let depth = 1;
  while (!s.eof()) {
    const ch = s.peek();
    if (ch === '"') skipString(s);
    else if (ch === '`') skipRawString(s);
    else if (ch === '$' && (s.peek(1) === '"' || s.peek(1) === '`')) scanTemplate(s, false);
    else if (ch === '#') {
      while (!s.eof() && s.peek() !== '\n' && s.peek() !== '\r') s.advance();
    } else if (ch === '{') {
      depth += 1;
      s.advance();
    } else if (ch === '}') {
      depth -= 1;
      if (depth === 0) {
        const source = s.source.slice(start, s.pos);
        s.advance();
        return source;
      }
      s.advance();
    } else {
      s.advance();
    }
  }
  s.fail('unterminated template string');
}

// One template string at the scanner, `$` first: its token, whose value is the parts (text strings and
// `{expr}` sources). A nested template inside an expression is scanned the same way and its token thrown away.
function scanTemplate(s, nl) {
  const { pos: start, line, col } = s;
  s.advance();
  const quote = s.advance();
  const multiline = quote === '`';
  const parts = [];
  let text = '';
  const flush = () => {
    if (text !== '') parts.push(text.toWellFormed());
    text = '';
  };
  for (;;) {
    if (s.eof()) s.fail(multiline ? 'unterminated raw template string' : 'unterminated template string');
    const ch = s.peek();
    if (ch === quote) {
      s.advance();
      break;
    }
    if (ch === '\\' && s.peek(1) === '{') {
      s.advance();
      s.advance();
      text += '{';
    } else if (ch === '\\' && !multiline) {
      s.advance();
      text += readEscape(s);
    } else if (ch === '{') {
      flush();
      s.advance();
      parts.push({ expr: scanExpression(s) });
    } else if (!multiline && ch === '\n') {
      s.fail('invalid newline in string');
    } else if (!multiline && ch.charCodeAt(0) < 0x20 && ch !== '\r' && ch !== '\t') {
      s.fail('invalid control character in string');
    } else {
      text += s.advance();
    }
  }
  flush();
  return { type: 'template', value: parts, text: s.source.slice(start, s.pos), start, end: s.pos, line, col, nl };
}

let wildcardSeq = 0;

// A wildcard of an expression source is renamed apart from every other, as its own parse counted from zero.
function renameWildcards(term, names) {
  if (term === null || typeof term !== 'object') return term;
  if (Array.isArray(term)) return term.map((t) => renameWildcards(t, names));
  if (term.kind === 'Scalar') return term;
  if (term.kind === 'Var' && /^_\$\d+$/.test(term.name)) {
    if (!names.has(term.name)) names.set(term.name, `_$t${wildcardSeq++}`);
    return { ...term, name: names.get(term.name) };
  }
  const out = { ...term };
  for (const key of Object.keys(out)) {
    if (key !== 'text') out[key] = renameWildcards(out[key], names);
  }
  return out;
}

// The term of one `{expr}` part: a single expression, no literal around it.
function parseExpression(source) {
  const body = parseQuery(source);
  const literal = body.length === 1 ? body[0] : null;
  const term = literal?.kind === 'Expr' && !literal.negated && literal.with.length === 0 ? literal.term : null;
  if (term === null || (term.kind === 'Call' && (term.infix === '=' || term.infix === ':='))) {
    throw regoError(CODES.parse, 'expected template expression');
  }
  return renameWildcards(term, new Map());
}

function parseTemplate(p, token) {
  const parts = token.value.map((part) => (typeof part === 'string' ? part : parseExpression(part.expr)));
  return { kind: 'Template', text: token.text, parts, multiline: token.text[1] === '`' };
}

const format = (value) => (typeof value === 'string' ? value : textOf(value));

function* evalParts(parts, index, env, acc) {
  if (index === parts.length) {
    yield [acc, env];
    return;
  }
  const part = parts[index];
  if (typeof part === 'string') {
    yield* evalParts(parts, index + 1, env, acc + part);
    return;
  }
  let any = false;
  for (const [value, e] of evaluate(part, env)) {
    any = true;
    yield* evalParts(parts, index + 1, e, acc + format(value));
  }
  if (!any) yield* evalParts(parts, index + 1, env, `${acc}<undefined>`);
}

defineLexeme('$', scanTemplate);
defineSyntax('term', 'template', parseTemplate);
defineNode('Template', (node, env) => evalParts(node.parts, 0, env, ''));
defineBuiltin('internal.template_string', {
  fn: ([parts]) => parts.map(format).join(''),
});
