// L018-ref-heads: General ref heads: `p.q[x].r := v`, `a.b contains x`, variables anywhere in a
// head (DESIGN.md "Rules and documents"). The rule set sits at the head's ground prefix; its
// value is the nested object every definition's productions insert into: each body answer
// evaluates the remaining ref segments and the leaf (a `contains` element joins a set there,
// any other leaf is a complete value), and the documents of the tree nodes below the prefix
// merge in as further keys. A place two definitions both hold must agree exactly: a complete
// value is whole, so a key injected into it or a differing value under it is OPA's
// eval_conflict_error, while set leaves union.

import { treeNodeAt } from '../compiler/modules.js';
import { Env } from '../core/env.js';
import { CODES, RegoError, regoError } from '../core/errors.js';
import { evalBody, intercept } from '../core/eval.js';
import { defineRule } from '../core/registry.js';
import { headValues } from '../core/rule-values.js';
import { refPathText } from '../core/text.js';
import { isObject, isSet } from '../core/value.js';
import { finalize, insert, insertTrie, objNode } from './ref-heads/trie.js';
import { nodeDocument } from '../eval/eval/rules.js';

const activeStacks = new WeakMap();
const wrappedCaches = new WeakSet();
const trieCaches = new WeakMap();


function isBuiltinEvalError(err) {
  return err instanceof RegoError && (err.code === CODES.evalType || err.code === CODES.evalBuiltin);
}

function stackOf(ctx) {
  let stack = activeStacks.get(ctx);
  if (stack === undefined) {
    stack = [];
    activeStacks.set(ctx, stack);
  }
  return stack;
}

function enterRule(rs, ctx) {
  const stack = stackOf(ctx);
  const at = stack.indexOf(rs);
  if (at !== -1) {
    const cycle = [...stack.slice(at), rs].map((s) => refPathText(s.path)).join(' -> ');
    throw regoError(CODES.recursion, `rule ${refPathText(rs.path)} is recursive: ${cycle}`);
  }
  stack.push(rs);
  return stack;
}

// The segments of a head past its ground prefix (leading scalar segments): the part each
// production evaluates. The rule set sits at package + name + that prefix.
function remainingSegments(rule) {
  const path = rule.ref.path;
  let i = 0;
  while (i < path.length && path[i].kind === 'Scalar') i++;
  return path.slice(i);
}

function collectRule(rule, ctx, root) {
  const segments = remainingSegments(rule);
  const leafTerm = rule.key ?? rule.value;
  const terms = leafTerm === null ? segments : [...segments, leafTerm];
  try {
    for (const env of evalBody(rule.body, Env.of(ctx))) {
      for (const values of headValues(terms, env)) {
        const leaf = {
          set: rule.key !== null,
          value: leafTerm === null ? true : values[values.length - 1],
        };
        insert(root, values.slice(0, segments.length), leaf);
      }
    }
  } catch (err) {
    if (isBuiltinEvalError(err)) {
      ctx.builtinErrors.push(err);
      if (ctx.strict) throw err;
    } else {
      throw err;
    }
  }
}

// The documents below the prefix merge in at their own paths: a node with rules contributes
// its document (a set rule's set unions at any depth, a nested ref rule set merges as
// structure, an object rule's entries stand as complete leaves), a node without rules is
// walked through to its children.
function mergeChild(node, prefix, ctx, root) {
  const path = [...prefix, node.key];
  if (node.rules === null) {
    for (const child of node.children.values()) mergeChild(child, path, ctx, root);
    return;
  }
  if (node.rules.kind === 'ref') {
    const trie = buildTrie(node.rules, ctx);
    if (trie.kids.size > 0) insertTrie(root, path, trie);
    return;
  }
  const doc = nodeDocument(node, ctx);
  if (doc === undefined) return;
  if (node.rules.kind === 'set' && isSet(doc)) {
    if (doc.size === 0) insert(root, path, { set: true, empty: true });
    for (const el of doc.values()) insert(root, path, { set: true, value: el });
  } else if (node.rules.kind === 'object' && isObject(doc)) {
    for (const [k, v] of doc.entries()) insert(root, [...path, k], { set: false, value: v });
  } else {
    insert(root, path, { set: false, value: doc });
  }
}

function mergeChildren(rs, ctx, root) {
  const treeNode = treeNodeAt(ctx.program.tree, rs.path);
  if (treeNode === undefined) return;
  for (const child of treeNode.children.values()) mergeChild(child, [], ctx, root);
}

// One trie per rule set per context, so a nested ref set merged into its parent and later
// asked for its own value is computed once.
function buildTrie(rs, ctx) {
  let cache = trieCaches.get(ctx);
  if (cache === undefined) {
    cache = new Map();
    trieCaches.set(ctx, cache);
  }
  if (cache.has(rs)) return cache.get(rs);
  const stack = enterRule(rs, ctx);
  try {
    const root = objNode();
    cache.set(rs, root);
    for (const rule of rs.rules) collectRule(rule, ctx, root);
    mergeChildren(rs, ctx, root);
    return root;
  } finally {
    stack.pop();
  }
}

function evalRefHeads(rs, ctx) {
  const root = buildTrie(rs, ctx);
  return root.kids.size === 0 ? undefined : finalize(root);
}

// The evaluation core asks the context cache for a rule set's value; wrapping it (as the
// partial-object leaf does) is how a ref rule set answers with this evaluator.
class RefRuleCache {
  #ctx;
  #inner;
  #partial = new Map();

  constructor(ctx, inner) {
    this.#ctx = ctx;
    this.#inner = inner;
  }

  has(rs) {
    if (this.#inner.has(rs)) return true;
    if (rs !== null && typeof rs === 'object' && rs.kind === 'ref') {
      // A rule reading another key of its own set mid-computation sees the trie as it
      // stands (children already merged); the snapshot is not the set's final value.
      if (stackOf(this.#ctx).includes(rs)) {
        const trie = trieCaches.get(this.#ctx)?.get(rs);
        this.#partial.set(rs, trie === undefined || trie.kids.size === 0 ? undefined : finalize(trie));
        return true;
      }
      this.#inner.set(rs, evalRefHeads(rs, this.#ctx));
      return true;
    }
    return false;
  }

  get(rs) {
    return this.#inner.has(rs) ? this.#inner.get(rs) : this.#partial.get(rs);
  }

  set(rs, val) {
    this.#inner.set(rs, val);
    return this;
  }

  delete(rs) {
    return this.#inner.delete(rs);
  }

  clear() {
    this.#inner.clear();
  }

  get size() {
    return this.#inner.size;
  }
}

function ensureRefCache(ctx) {
  if (!wrappedCaches.has(ctx.cache)) {
    const wrapped = new RefRuleCache(ctx, ctx.cache);
    wrappedCaches.add(wrapped);
    ctx.cache = wrapped;
  }
}

intercept('node', 'Ref', (node, env, next) => {
  ensureRefCache(env.ctx);
  return next();
});

defineRule('ref', { value: evalRefHeads });
