// L064-json-patch: json.patch (RFC 6902 over Rego values, sets included), json.pointer_escape. Its row is in
// DESIGN.md "Leaves". The seed's stub: everything it registers throws this leaf's not-implemented RegoError; the
// leaf's pull request replaces it whole.

import { notImplemented } from '../core/errors.js';
import { defineBuiltin } from '../core/registry.js';

const LEAF = 'L064-json-patch';
const stub = () => notImplemented(LEAF);

defineBuiltin('json.patch', { fn: stub });
defineBuiltin('json.pointer_escape', { fn: stub });
