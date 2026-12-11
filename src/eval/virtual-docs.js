// L019-virtual-docs: Virtual documents: a ref that stops above rules (a package as an object), variables in refs
// over the rule tree, dynamic dispatch (DESIGN.md "Rules and documents"). The extent of a rule-tree node is an
// object of every child's document: a rule child's value (a function child contributes nothing), a package child's
// extent, undefined children omitted. A ref into `data` walks the tree segment by segment; where it stops above
// rules, or its next segment is an unbound variable, it reads the node's extent (merged over the base document
// when one stands under the same path, as the seed's merge does until L020 lands) and walks on in it, so a
// variable binds every key of the extent, subpackages included.

import { writtenKey } from '../compiler/modules.js';
import { CODES, regoError } from '../core/errors.js';
import { evaluate, intercept } from '../core/eval.js';
import { landedRule } from '../core/landed.js';
import { defineHook } from '../core/registry.js';
import { equal, objectOf } from '../core/value.js';
import { baseStep, valueStep, walkWithStep } from './eval/lookup.js';
import { mergeDocs, objectRuleLookup, ruleSetValue } from './eval/rules.js';

const extents = new WeakMap();
const computing = new WeakMap();
// The base document each program started with. A `with data.… as …` literal evaluates under a derived context
// whose base document is a new object holding the replacement; a variable over a node with such a document
// under it iterates the replacement alone, as the seed's walk did, until L029-with-docs owns `with`.
const originals = new WeakMap();

function isDerived(ctx) {
  if (!originals.has(ctx.program)) originals.set(ctx.program, ctx.data);
  return ctx.data !== originals.get(ctx.program);
}

// A rule set's whole value through its landed leaf's entry when it has one (an object rule's conflict and
// children merge live there), else the evaluation core's.
function ruleValue(rs, ctx) {
  if (ctx.cache.has(rs)) return ctx.cache.get(rs);
  const value = landedRule(rs.kind, 'value');
  const result = value !== undefined ? value(rs, ctx) : ruleSetValue(rs, ctx);
  ctx.cache.set(rs, result);
  return result;
}

function childDocument(node, ctx) {
  if (node.rules !== null) {
    return node.rules.kind === 'function' ? undefined : ruleValue(node.rules, ctx);
  }
  return extent(node, ctx);
}

/** The extent of `node` under `ctx`: an object of every child's document, cached on the context. */
function extent(node, ctx) {
  let byNode = extents.get(ctx);
  if (byNode === undefined) {
    byNode = new Map();
    extents.set(ctx, byNode);
  }
  if (byNode.has(node)) return byNode.get(node);
  let active = computing.get(ctx);
  if (active === undefined) {
    active = new Set();
    computing.set(ctx, active);
  }
  if (active.has(node)) {
    const path = node.path.length > 0 ? `data.${node.path.join('.')}` : 'data';
    throw regoError(CODES.recursion, `rule ${path} is recursive`);
  }
  active.add(node);
  try {
    const pairs = [];
    for (const child of node.children.values()) {
      const value = childDocument(child, ctx);
      if (value !== undefined) pairs.push([child.key, value]);
    }
    const doc = objectOf(pairs);
    byNode.set(node, doc);
    return doc;
  } finally {
    active.delete(node);
  }
}

defineHook('extent', extent);

// The document at `node` with the base document `base` under it, when there is one.
const documentAt = (node, base, ctx) => (base !== undefined ? mergeDocs(base, node, ctx) : extent(node, ctx));

function* walkRuleNode(node, base, path, idx, env) {
  const seg = path[idx];
  const rs = node.rules;
  if (rs.kind === 'object' && idx < path.length && !(seg.kind === 'Var' && !env.isBound(seg.name))) {
    const lookup = landedRule('object', 'lookup') ?? objectRuleLookup;
    for (const [k, e] of evaluate(seg, env)) {
      const hit = lookup(rs, k, e.ctx);
      const child = node.children.get(writtenKey(k));
      if (hit !== undefined) {
        const childVal = child !== undefined ? childDocument(child, e.ctx) : undefined;
        if (childVal !== undefined && !equal(hit, childVal)) {
          throw regoError(CODES.evalConflict, 'object keys must be unique');
        }
        yield* walkWithStep(hit, path, idx + 1, e, valueStep);
      } else {
        const baseChild = base !== undefined ? baseStep(base, k) : undefined;
        yield* walkData(path, idx + 1, child, baseChild, e);
      }
    }
    return;
  }
  const ruleVal = ruleValue(rs, env.ctx);
  if (ruleVal !== undefined) yield* walkWithStep(ruleVal, path, idx, env, valueStep);
}

function* walkData(path, idx, node, base, env) {
  if (node === undefined) {
    yield* walkWithStep(base, path, idx, env, baseStep);
    return;
  }
  if (node.rules !== null) {
    yield* walkRuleNode(node, base, path, idx, env);
    return;
  }
  if (idx === path.length) {
    yield [documentAt(node, base, env.ctx), env];
    return;
  }
  const seg = path[idx];
  if (seg.kind === 'Var' && !env.isBound(seg.name)) {
    if (base !== undefined && isDerived(env.ctx)) {
      yield* walkWithStep(base, path, idx, env, baseStep);
      return;
    }
    yield* walkWithStep(documentAt(node, base, env.ctx), path, idx, env, valueStep);
    return;
  }
  for (const [k, e] of evaluate(seg, env)) {
    const child = node.children.get(writtenKey(k));
    const baseChild = base !== undefined ? baseStep(base, k) : undefined;
    yield* walkData(path, idx + 1, child, baseChild, e);
  }
}

intercept('literal', 'With', (literal, env, next) => {
  isDerived(env.ctx);
  return next();
});

intercept('node', 'Ref', (ref, env, next) => {
  if (ref.head.kind !== 'Var' || ref.head.name !== 'data' || env.isBound('data')) return next();
  return walkData(ref.path, 0, env.ctx.program.tree, env.ctx.data, env);
});
