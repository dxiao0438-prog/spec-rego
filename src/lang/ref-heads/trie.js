// The trie a general ref head's value is built in (L018-ref-heads): object nodes, complete
// leaves and set leaves, inserted production by production. A place two definitions both
// hold must agree exactly: a complete value is whole, so a key injected into it or a
// differing value under it is OPA's eval_conflict_error, while set leaves union.

import { CODES, regoError } from '../../core/errors.js';
import { equal, isObject, isSet, keyOf, objectOf, setOf } from '../../core/value.js';

const conflict = () => regoError(CODES.evalConflict, 'object keys must be unique');

export const objNode = () => ({ type: 'obj', kids: new Map() });

// A complete value arriving at a place the trie already holds: the two must agree whole.
// An object value may cover an object node key by key (extra keys stand as leaves, a key
// the node holds but the value lacks is an injection); a set value may cover a set leaf
// whose elements it already holds, and then fixes the set.
function mergeComplete(node, value) {
  if (node.type === 'leaf') {
    if (!equal(node.value, value)) throw conflict();
    return node;
  }
  if (node.type === 'set') {
    if (!isSet(value)) throw conflict();
    for (const el of node.values) if (!value.has(el)) throw conflict();
    node.fixed = value;
    return node;
  }
  if (!isObject(value)) throw conflict();
  for (const [k, v] of value.entries()) {
    const kid = node.kids.get(keyOf(k));
    if (kid === undefined) node.kids.set(keyOf(k), [k, { type: 'leaf', value: v }]);
    else kid[1] = mergeComplete(kid[1], v);
  }
  for (const [id] of node.kids) if (!value.has(node.kids.get(id)[0])) throw conflict();
  return node;
}

// One set element arriving at a place: it unions into a set leaf, or must already stand in
// a complete set value there; anything else held there conflicts. An empty set document
// (a child set rule with no productions) only claims the place as a set.
function mergeSetElement(node, leaf) {
  if (node.type === 'set') {
    if (leaf.empty) return node;
    if (node.fixed !== null && !node.fixed.has(leaf.value)) throw conflict();
    node.values.push(leaf.value);
    return node;
  }
  if (node.type === 'leaf' && isSet(node.value)) {
    if (leaf.empty) return node;
    if (!node.value.has(leaf.value)) throw conflict();
    return { type: 'set', values: [leaf.value], fixed: node.value };
  }
  throw conflict();
}

// Inserts `leaf` ({set, value}) at `path` under `node`, creating object nodes on the way.
// A complete value met on the way is whole: the rest of the path must already stand in it
// exactly, checked by folding the remaining insertion into a copy and comparing whole.
export function insert(node, path, leaf) {
  if (path.length === 0) {
    return leaf.set ? mergeSetElement(node, leaf) : mergeComplete(node, leaf.value);
  }
  if (node.type === 'leaf') {
    if (!isObject(node.value)) throw conflict();
    const inner = objNode();
    for (const [k, v] of node.value.entries()) inner.kids.set(keyOf(k), [k, { type: 'leaf', value: v }]);
    if (!equal(finalize(insert(inner, path, leaf)), node.value)) throw conflict();
    return node;
  }
  if (node.type !== 'obj') throw conflict();
  const [head, ...rest] = path;
  const id = keyOf(head);
  let kid = node.kids.get(id);
  if (kid === undefined) {
    const fresh = rest.length > 0
      ? objNode()
      : leaf.set
        ? { type: 'set', values: [], fixed: null }
        : { type: 'leaf', value: leaf.value };
    kid = [head, fresh];
    node.kids.set(id, kid);
  }
  kid[1] = insert(kid[1], rest, leaf);
  return node;
}

export function finalize(node) {
  if (node.type === 'leaf') return node.value;
  if (node.type === 'set') return node.fixed ?? setOf(node.values);
  return objectOf([...node.kids.values()].map(([k, kid]) => [k, finalize(kid)]));
}

function cloneNode(node) {
  if (node.type === 'leaf') return { type: 'leaf', value: node.value };
  if (node.type === 'set') return { type: 'set', values: [...node.values], fixed: node.fixed };
  const out = objNode();
  for (const [k, kid] of node.kids.values()) out.kids.set(keyOf(k), [k, cloneNode(kid)]);
  return out;
}

// Merges a whole trie `src` (a nested ref rule set's structure) into the trie node `dst`:
// object nodes merge key by key, leaves keep their wholeness through the same checks a
// single production insert makes.
function mergeTrie(dst, src) {
  if (src.type === 'leaf') return mergeComplete(dst, src.value);
  if (src.type === 'set') {
    let node = src.fixed !== null ? mergeComplete(dst, src.fixed) : dst;
    if (src.values.length === 0 && src.fixed === null) node = mergeSetElement(node, { empty: true });
    for (const el of src.values) node = mergeSetElement(node, { value: el });
    return node;
  }
  if (dst.type !== 'obj') return mergeComplete(dst, finalize(src));
  for (const [k, kid] of src.kids.values()) {
    const id = keyOf(k);
    const existing = dst.kids.get(id);
    if (existing === undefined) dst.kids.set(id, [k, cloneNode(kid)]);
    else existing[1] = mergeTrie(existing[1], kid);
  }
  return dst;
}

export function insertTrie(node, path, src) {
  if (path.length === 0) return mergeTrie(node, src);
  if (node.type === 'leaf') {
    if (!isObject(node.value)) throw conflict();
    const inner = objNode();
    for (const [k, v] of node.value.entries()) inner.kids.set(keyOf(k), [k, { type: 'leaf', value: v }]);
    if (!equal(finalize(insertTrie(inner, path, src)), node.value)) throw conflict();
    return node;
  }
  if (node.type !== 'obj') throw conflict();
  const [head, ...rest] = path;
  const id = keyOf(head);
  let kid = node.kids.get(id);
  if (kid === undefined) {
    kid = [head, objNode()];
    node.kids.set(id, kid);
  }
  kid[1] = insertTrie(kid[1], rest, src);
  return node;
}

