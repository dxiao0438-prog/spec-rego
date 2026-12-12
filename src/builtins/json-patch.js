// L064-json-patch: json.patch (RFC 6902 over Rego values, sets included), json.pointer_escape. Its row is in
// DESIGN.md "Leaves".
//
// OPA's json.patch (v1/topdown/json.go applyPatches over internal/edittree) applies each operation in order:
// add inserts at the path, remove deletes, replace is delete then insert, move is render then delete then
// insert, copy is render then insert, test renders and compares. Any failure is a builtin error, so the call
// is undefined unless strict, and the messages are OPA's own. A path is a string ("" the whole document;
// leading slashes are trimmed, segments are "/" separated with "~1" a slash and "~0" a tilde) or an array of
// segments of any value. Over an object a segment is a key; over an array it is an index ("-" is the length, so
// it appends on add and is out of bounds on delete); over a set it is an element itself, so inserting into a
// set needs the value to equal the segment it is inserted at, and a path may descend into a set element and
// rebuild the set around its replacement. Deleting the root leaves no document until a later operation inserts
// at the root again. json.pointer_escape escapes "~" then "/" in one reference token (RFC 6901).

import { builtinError, operandError, operandOf } from '../core/operands.js';
import { defineBuiltin } from '../core/registry.js';
import { textOf } from '../core/text.js';
import { arrayOf, equal, isArray, isNumber, isObject, isSet, objectOf, setOf, typeName } from '../core/value.js';

const NAME = 'json.patch';
const DELETED = Symbol('deleted root');
const GO_TYPE = { string: 'ast.String', number: 'ast.Number', boolean: 'ast.Boolean', null: 'ast.Null' };

function fail(message) {
  throw builtinError(NAME, message);
}

function parsePath(path) {
  if (typeof path === 'string') {
    if (path === '') return [];
    return path.replace(/^\/+/, '').split('/').map((s) => s.replaceAll('~1', '/').replaceAll('~0', '~'));
  }
  if (isArray(path)) return [...path];
  throw operandError(NAME, 2,
    `must be one of {set, array} containing string paths or array of path segments but got ${typeName(path)}`);
}

// OPA's toIndex: a number segment must be an integer in text (1.0 and 1e2 are not), a string segment is "-"
// (the length) or an integer in text with no leading zeros ("+1" and "-0" are integers, "01" is refused).
function toIndex(length, segment) {
  if (isNumber(segment)) {
    if (!/^-?[0-9]+$/.test(segment.text)) fail('invalid number type for indexing');
    return clampedInt(segment.text);
  }
  if (typeof segment === 'string') {
    if (segment === '-') return length;
    if (!/^[+-]?[0-9]+$/.test(segment)) fail('invalid string for indexing');
    if (segment !== '0' && segment.startsWith('0')) fail('leading zeros are not allowed in JSON paths');
    return clampedInt(segment);
  }
  return fail('invalid type for indexing');
}

// An index past any array's length, kept exact enough for the bounds checks and the messages that print it.
function clampedInt(text) {
  const big = BigInt(text);
  return big > 9007199254740991n || big < -9007199254740991n ? big : Number(big);
}

function elementOf(set, segment) {
  return set.values().find((v) => equal(v, segment));
}

function expectedComposite(segment, node) {
  return fail(`expected composite type for path ${textOf(segment)}, found value: ${textOf(node)} (type: ${GO_TYPE[typeName(node)]})`);
}

// The value at path in doc (OPA's RenderAtPath/Unfold), or the builtin error OPA's traversal raises.
function renderAt(doc, path) {
  let node = doc;
  for (const segment of path) {
    if (node === DELETED) fail('nil value encountered where composite value was expected');
    if (isObject(node)) {
      if (!node.has(segment)) fail(`path ${textOf(segment)} does not exist in object term ${textOf(node)}`);
      node = node.get(segment);
    } else if (isSet(node)) {
      const element = elementOf(node, segment);
      if (element === undefined) fail(`path ${textOf(segment)} does not exist in set term ${textOf(node)}`);
      node = element;
    } else if (isArray(node)) {
      const index = toIndex(node.length, segment);
      if (index < 0 || index >= node.length) fail(`path ${index} does not exist in array term ${textOf(node)}`);
      node = node[index];
    } else {
      expectedComposite(segment, node);
    }
  }
  return node;
}

function withEntry(object, key, value) {
  return objectOf([...object.entries().filter(([k]) => !equal(k, key)), [key, value]]);
}

function withElement(set, oldElement, newElement) {
  return setOf([...set.values().filter((v) => !equal(v, oldElement)), newElement]);
}

// doc with the value at path[:1] replaced by update(child), traversing as renderAt does.
function descend(doc, segment, update) {
  if (isObject(doc)) return withEntry(doc, segment, update(doc.get(segment)));
  if (isSet(doc)) {
    const element = elementOf(doc, segment);
    return withElement(doc, element, update(element));
  }
  const index = toIndex(doc.length, segment);
  return arrayOf(doc.map((v, i) => (i === index ? update(v) : v)));
}

function insertFinal(node, segment, value) {
  if (node === DELETED) fail('deleted node encountered during insert operation');
  if (isObject(node)) return withEntry(node, segment, value);
  if (isSet(node)) {
    if (!equal(segment, value)) fail(`set key ${textOf(segment)} does not equal value to be inserted ${textOf(value)}`);
    return setOf([...node.values(), value]);
  }
  if (isArray(node)) {
    const index = toIndex(node.length, segment);
    if (index < 0 || index > node.length) fail('index for array insertion out of bounds');
    return arrayOf([...node.slice(0, index), value, ...node.slice(index)]);
  }
  return fail(`expected composite type, found value: ${textOf(node)} (type: ${GO_TYPE[typeName(node)]})`);
}

function insertAt(doc, path, value) {
  if (value === DELETED) fail('cannot insert nil value into EditTree');
  if (path.length === 0) return value;
  renderAt(doc, path.slice(0, -1));
  const go = (node, rest) => (rest.length === 1
    ? insertFinal(node, rest[0], value)
    : descend(node, rest[0], (child) => go(child, rest.slice(1))));
  return go(doc, path);
}

function deleteFinal(node, segment) {
  if (node === DELETED) fail('deleted node encountered during delete operation');
  if (isObject(node)) {
    if (!node.has(segment)) fail(`cannot delete child key ${textOf(segment)} that does not exist`);
    return objectOf(node.entries().filter(([k]) => !equal(k, segment)));
  }
  if (isSet(node)) {
    const element = elementOf(node, segment);
    if (element === undefined) fail(`cannot delete child key ${textOf(segment)} that does not exist`);
    return setOf(node.values().filter((v) => !equal(v, element)));
  }
  if (isArray(node)) {
    const index = toIndex(node.length, segment);
    if (index < 0 || index > node.length - 1) fail('index for array delete out of bounds');
    return arrayOf(node.filter((_, i) => i !== index));
  }
  return fail(`expected composite type, found value: ${textOf(node)} (type: ${GO_TYPE[typeName(node)]})`);
}

function deleteAt(doc, path) {
  if (path.length === 0) {
    if (doc === DELETED) fail('deleted node encountered during delete operation');
    return DELETED;
  }
  renderAt(doc, path.slice(0, -1));
  const go = (node, rest) => (rest.length === 1
    ? deleteFinal(node, rest[0])
    : descend(node, rest[0], (child) => go(child, rest.slice(1))));
  return go(doc, path);
}

function missing(patch, attribute) {
  if (!patch.has(attribute)) fail(`missing required attribute '${attribute}'`);
  return patch.get(attribute);
}

function applyPatch(doc, patch) {
  if (!isObject(patch)) fail('must be an array of JSON-Patch objects, but at least one element is not an object');
  const rawPath = missing(patch, 'path');
  const op = missing(patch, 'op');
  if (typeof op !== 'string') fail(`attribute 'op' must be a string but found: ${typeName(op)}`);
  const path = parsePath(rawPath);
  switch (op) {
    case 'add':
      return insertAt(doc, path, missing(patch, 'value'));
    case 'remove':
      return deleteAt(doc, path);
    case 'replace': {
      const deleted = deleteAt(doc, path);
      return insertAt(deleted, path, missing(patch, 'value'));
    }
    case 'move': {
      const from = parsePath(missing(patch, 'from'));
      const chunk = renderAt(doc, from);
      return insertAt(deleteAt(doc, from), path, chunk);
    }
    case 'copy': {
      const from = parsePath(missing(patch, 'from'));
      return insertAt(doc, path, renderAt(doc, from));
    }
    case 'test': {
      const chunk = renderAt(doc, path);
      const value = missing(patch, 'value');
      if (chunk === DELETED || !equal(chunk, value)) {
        fail(`value from EditTree != patch value.\n\nExpected: ${textOf(value)}\n\nFound: ${chunk === DELETED ? '<nil>' : textOf(chunk)}`);
      }
      return doc;
    }
    default:
      return fail(`unrecognized op: '${op}'`);
  }
}

defineBuiltin('json.patch', {
  fn: ([doc, patches]) => {
    operandOf(NAME, 2, patches, 'array');
    let current = doc;
    for (const patch of patches) current = applyPatch(current, patch);
    // A document deleted at the root and never reinserted renders as no value in OPA; the call is undefined.
    if (current === DELETED) fail('deleted node encountered during delete operation');
    return current;
  },
});

defineBuiltin('json.pointer_escape', {
  fn: ([token]) => operandOf('json.pointer_escape', 1, token, 'string').replaceAll('~', '~0').replaceAll('/', '~1'),
});
