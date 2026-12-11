// L064-json-patch: json.patch (RFC 6902 over Rego values, sets included), json.pointer_escape. Its row is in
// DESIGN.md "Leaves".
//
// OPA's json.patch (v1/topdown/jsonpatch.go) applies each operation in order and atomically: any failure is a
// builtin error, so the call is undefined unless strict. A path is a JSON Pointer string ("" the whole document,
// "/a/b" or "a/b" the keys a then b, "~1" a slash and "~0" a tilde inside a segment) or an array of keys of any
// value. Over an object a segment is a key; over an array it is an index ("-" appends on add, an index past the
// end fails); over a set it is an element itself, so adding to a set needs the value to be the segment it is added
// at, and a path may descend into a set element and rebuild the set around its replacement. add creates or
// replaces an object key and inserts into an array; remove and replace need the target to exist; move is remove
// then add and may not move a value into its own child; copy is get then add; test needs the value at the path to
// equal the given one. json.pointer_escape escapes "~" then "/" in one reference token (RFC 6901).

import { isInteger, toBigInt } from '../core/number.js';
import { builtinError, operandElementError, operandOf } from '../core/operands.js';
import { defineBuiltin } from '../core/registry.js';
import { arrayOf, equal, isArray, isNumber, isObject, isSet, objectOf, setOf } from '../core/value.js';

const NAME = 'json.patch';
const OPS = new Set(['add', 'remove', 'replace', 'move', 'copy', 'test']);

function fail(message) {
  throw builtinError(NAME, message);
}

function parsePath(path) {
  if (typeof path === 'string') {
    if (path === '') return [];
    const segments = path.split('/');
    if (segments[0] === '') segments.shift();
    return segments.map((s) => s.replaceAll('~1', '/').replaceAll('~0', '~'));
  }
  if (isArray(path)) return [...path];
  return fail('path must be a string or an array');
}

function indexOf(segment, length, allowEnd) {
  let index = null;
  if (segment === '-' && allowEnd) index = length;
  else if (typeof segment === 'string' && /^(?:0|[1-9][0-9]*)$/.test(segment)) index = Number(segment);
  else if (isNumber(segment) && isInteger(segment)) {
    const big = toBigInt(segment);
    if (big !== null && big >= 0n && big <= BigInt(length)) index = Number(big);
  }
  if (index === null || index > length || (!allowEnd && index === length)) {
    fail(`invalid array index: ${typeof segment === 'string' ? segment : 'not a string'}`);
  }
  return index;
}

function elementOf(set, segment) {
  return set.values().find((v) => equal(v, segment));
}

function get(doc, path) {
  let current = doc;
  for (const segment of path) {
    if (isObject(current)) {
      if (!current.has(segment)) fail('path does not exist');
      current = current.get(segment);
    } else if (isArray(current)) {
      current = current[indexOf(segment, current.length, false)];
    } else if (isSet(current)) {
      const element = elementOf(current, segment);
      if (element === undefined) fail('path does not exist');
      current = element;
    } else {
      fail('path does not exist');
    }
  }
  return current;
}

function withEntry(object, key, value) {
  return objectOf([...object.entries().filter(([k]) => !equal(k, key)), [key, value]]);
}

function withoutEntry(object, key) {
  return objectOf(object.entries().filter(([k]) => !equal(k, key)));
}

function withElement(set, oldElement, newElement) {
  return setOf([...set.values().filter((v) => !equal(v, oldElement)), newElement]);
}

function updateObject(doc, segment, rest, op, value) {
  const exists = doc.has(segment);
  if (rest.length > 0) {
    if (!exists) fail('path does not exist');
    return withEntry(doc, segment, update(doc.get(segment), rest, op, value));
  }
  if (op === 'remove') {
    if (!exists) fail('path does not exist');
    return withoutEntry(doc, segment);
  }
  if (op === 'replace' && !exists) fail('path does not exist');
  return withEntry(doc, segment, value);
}

function updateArray(doc, segment, rest, op, value) {
  if (rest.length === 0 && op === 'add') {
    const index = indexOf(segment, doc.length, true);
    return arrayOf([...doc.slice(0, index), value, ...doc.slice(index)]);
  }
  const index = indexOf(segment, doc.length, false);
  if (rest.length > 0) {
    return arrayOf(doc.map((v, i) => (i === index ? update(v, rest, op, value) : v)));
  }
  if (op === 'remove') return arrayOf(doc.filter((_, i) => i !== index));
  return arrayOf(doc.map((v, i) => (i === index ? value : v)));
}

function updateSet(doc, segment, rest, op, value) {
  const element = elementOf(doc, segment);
  if (rest.length > 0) {
    if (element === undefined) fail('path does not exist');
    return withElement(doc, element, update(element, rest, op, value));
  }
  if (op === 'add') {
    if (!equal(segment, value)) fail('value does not match the set element it is added at');
    return setOf([...doc.values(), value]);
  }
  if (element === undefined) fail('path does not exist');
  if (op === 'remove') return setOf(doc.values().filter((v) => !equal(v, element)));
  return withElement(doc, element, value);
}

function update(doc, path, op, value) {
  if (path.length === 0) {
    if (op === 'remove') fail('removing the document root is not possible');
    return value;
  }
  const [segment, ...rest] = path;
  if (isObject(doc)) return updateObject(doc, segment, rest, op, value);
  if (isArray(doc)) return updateArray(doc, segment, rest, op, value);
  if (isSet(doc)) return updateSet(doc, segment, rest, op, value);
  return fail('path does not exist');
}

function isDescendant(path, from) {
  return path.length > from.length && from.every((segment, i) => equal(segment, path[i]));
}

function applyPatch(doc, patch) {
  if (!isObject(patch)) throw operandElementError(NAME, 2, arrayOf(), patch, 'object');
  const op = patch.get('op');
  if (typeof op !== 'string' || !OPS.has(op)) fail(`invalid op: ${typeof op === 'string' ? op : 'not a string'}`);
  if (!patch.has('path')) fail('patch has no path');
  const path = parsePath(patch.get('path'));
  if (op === 'move' || op === 'copy') {
    if (!patch.has('from')) fail(`patch op ${op} has no from`);
    const from = parsePath(patch.get('from'));
    if (op === 'move' && isDescendant(path, from)) fail('cannot move a value into its own child');
    const value = get(doc, from);
    return update(op === 'move' ? update(doc, from, 'remove') : doc, path, 'add', value);
  }
  if (op !== 'remove' && !patch.has('value')) fail(`patch op ${op} has no value`);
  const value = patch.get('value');
  if (op === 'test') {
    if (!equal(get(doc, path), value)) fail('test failed');
    return doc;
  }
  return update(doc, path, op, value);
}

defineBuiltin('json.patch', {
  fn: ([doc, patches]) => {
    operandOf(NAME, 2, patches, 'array');
    let current = doc;
    for (const patch of patches) current = applyPatch(current, patch);
    return current;
  },
});

defineBuiltin('json.pointer_escape', {
  fn: ([token]) => operandOf('json.pointer_escape', 1, token, 'string').replaceAll('~', '~0').replaceAll('/', '~1'),
});
