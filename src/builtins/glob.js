// L079-glob: glob.match with delimiters (gobwas/glob semantics), glob.quote_meta. Its row is in DESIGN.md "Leaves".
//
// OPA's glob.match compiles the pattern with gobwas/glob: `*` any run of non-delimiter characters, `**` any run of
// characters at all, `?` one non-delimiter character, `[...]`/`[!...]` character lists and ranges (a list matches
// its character even when it is a delimiter), `{a,b}` alternatives (nestable, an alternative may be empty), and
// `\` escaping the next character literally. Delimiters: null means none, an array contributes every rune of every
// element, and an empty array (or one yielding no runes) defaults to `.` as OPA's builtin does. A pattern that does
// not compile is a builtin error. glob.quote_meta backslash-escapes the glob meta characters `*?[]{},\`.

import { builtinError, operandElementError, operandOf } from '../core/operands.js';
import { defineBuiltin } from '../core/registry.js';

const META = new Set(['*', '?', '[', ']', '{', '}', ',', '\\']);

// Parses `chars` (code points) into a node list. A node is {kind} with kind literal (ch), single, any, super,
// class (negated, ranges of [lo, hi] code points) or alt (options, each a node list). Inside braces the sequence
// ends at a top-level ',' or '}'; at the top level those characters are literals. Throws Error on a bad pattern.
function parsePattern(chars, state, inBraces) {
  const nodes = [];
  while (state.i < chars.length) {
    const ch = chars[state.i];
    if (inBraces && (ch === ',' || ch === '}')) break;
    state.i += 1;
    if (ch === '*') {
      if (chars[state.i] === '*') {
        state.i += 1;
        nodes.push({ kind: 'super' });
      } else {
        nodes.push({ kind: 'any' });
      }
    } else if (ch === '?') {
      nodes.push({ kind: 'single' });
    } else if (ch === '[') {
      nodes.push(parseClass(chars, state));
    } else if (ch === '{') {
      nodes.push(parseAlternatives(chars, state));
    } else if (ch === '\\') {
      if (state.i >= chars.length) throw new Error('unexpected end of input');
      nodes.push({ kind: 'literal', ch: chars[state.i] });
      state.i += 1;
    } else {
      nodes.push({ kind: 'literal', ch });
    }
  }
  return nodes;
}

function parseAlternatives(chars, state) {
  const options = [];
  for (;;) {
    options.push(parsePattern(chars, state, true));
    const ch = chars[state.i];
    if (ch === ',') {
      state.i += 1;
    } else if (ch === '}') {
      state.i += 1;
      return { kind: 'alt', options };
    } else {
      throw new Error('unexpected end of input');
    }
  }
}

function classChar(chars, state) {
  const ch = chars[state.i];
  if (ch === undefined) throw new Error('unexpected end of input');
  state.i += 1;
  if (ch !== '\\') return ch;
  if (state.i >= chars.length) throw new Error('unexpected end of input');
  const escaped = chars[state.i];
  state.i += 1;
  return escaped;
}

function parseClass(chars, state) {
  let negated = false;
  if (chars[state.i] === '!') {
    negated = true;
    state.i += 1;
  }
  const ranges = [];
  for (;;) {
    if (state.i >= chars.length) throw new Error('unexpected end of input');
    if (chars[state.i] === ']') {
      state.i += 1;
      break;
    }
    const lo = classChar(chars, state);
    if (chars[state.i] === '-' && chars[state.i + 1] !== undefined && chars[state.i + 1] !== ']') {
      state.i += 1;
      const hi = classChar(chars, state);
      ranges.push([lo.codePointAt(0), hi.codePointAt(0)]);
    } else {
      ranges.push([lo.codePointAt(0), lo.codePointAt(0)]);
    }
  }
  if (ranges.length === 0) throw new Error('unexpected token ]');
  return { kind: 'class', negated, ranges };
}

// Thompson NFA over the node list: states are integers, epsilon edges and predicate edges. `any`/`super` loop on
// their predicate with an epsilon exit; alternatives branch and rejoin. Simulation keeps the live state set, so
// no pattern can backtrack exponentially.
function compile(nodes, delimiters) {
  const epsilon = [];
  const edges = [];
  const newState = () => {
    epsilon.push([]);
    edges.push([]);
    return epsilon.length - 1;
  };
  const build = (list) => {
    const start = newState();
    let tail = start;
    for (const node of list) {
      const next = newState();
      if (node.kind === 'literal') {
        edges[tail].push({ test: (ch) => ch === node.ch, to: next });
      } else if (node.kind === 'single') {
        edges[tail].push({ test: (ch) => !delimiters.has(ch), to: next });
      } else if (node.kind === 'any' || node.kind === 'super') {
        const test = node.kind === 'super' ? () => true : (ch) => !delimiters.has(ch);
        edges[tail].push({ test, to: tail });
        epsilon[tail].push(next);
      } else if (node.kind === 'class') {
        const { negated, ranges } = node;
        edges[tail].push({
          test: (ch) => {
            const cp = ch.codePointAt(0);
            const inside = ranges.some(([lo, hi]) => cp >= lo && cp <= hi);
            return negated ? !inside : inside;
          },
          to: next,
        });
      } else {
        for (const option of node.options) {
          const [optStart, optEnd] = build(option);
          epsilon[tail].push(optStart);
          epsilon[optEnd].push(next);
        }
      }
      tail = next;
    }
    return [start, tail];
  };
  const [start, accept] = build(nodes);
  return { epsilon, edges, start, accept };
}

function matches(nfa, chars) {
  const closure = (states) => {
    const live = new Set(states);
    const stack = [...live];
    while (stack.length > 0) {
      for (const to of nfa.epsilon[stack.pop()]) {
        if (!live.has(to)) {
          live.add(to);
          stack.push(to);
        }
      }
    }
    return live;
  };
  let live = closure([nfa.start]);
  for (const ch of chars) {
    const next = [];
    for (const state of live) {
      for (const edge of nfa.edges[state]) {
        if (edge.test(ch)) next.push(edge.to);
      }
    }
    if (next.length === 0) return false;
    live = closure(next);
  }
  return live.has(nfa.accept);
}

function globMatch([pattern, delimiters, match]) {
  operandOf('glob.match', 1, pattern, 'string');
  operandOf('glob.match', 2, delimiters, 'null', 'array');
  operandOf('glob.match', 3, match, 'string');
  const separatorSet = new Set();
  if (delimiters !== null) {
    for (const element of delimiters) {
      if (typeof element !== 'string') throw operandElementError('glob.match', 2, delimiters, element, 'string');
      for (const ch of element) separatorSet.add(ch);
    }
    if (separatorSet.size === 0) separatorSet.add('.');
  }
  let nodes;
  try {
    nodes = parsePattern([...pattern], { i: 0 }, false);
  } catch (err) {
    throw builtinError('glob.match', err.message);
  }
  return matches(compile(nodes, separatorSet), [...match]);
}

function globQuoteMeta([value]) {
  operandOf('glob.quote_meta', 1, value, 'string');
  let out = '';
  for (const ch of value) out += META.has(ch) ? `\\${ch}` : ch;
  return out;
}

defineBuiltin('glob.match', { fn: globMatch });
defineBuiltin('glob.quote_meta', { fn: globQuoteMeta });
