// L038-arith: Arithmetic: `+ - * / %` and unary minus, exact over arbitrary-precision numbers, set difference, the
// text of a result. Its row is in DESIGN.md "Leaves".
//
// OPA's topdown/arithmetic.go over math/big: plus, minus and mul on two integer-valued numbers (1e30 and
// 10.00 are integers, whatever their text) are exact big.Int arithmetic; division, and arithmetic on numbers
// that are not integers, is binary floating point with a 64-bit
// mantissa (big.Float at prec 64, ToNearestEven), and a computed float prints as an integer when it is one, else
// as the shortest decimal that rounds back to it, in 'g' form (exponent below 1e-4 or from 1e6). rem is big.Int
// remainder (sign of the dividend) and refuses a non-integer operand. minus on two sets is set difference.
//
// L005-eval answers these five names inside the evaluator (SIMPLE_BUILTINS) as a stopgap with exact decimal
// arithmetic; registering the table entries alone would never be reached, so this module also retires the five
// names from SIMPLE_BUILTINS, as L015-compare does for its six.

import { builtinError, operandOf, operandTypeError } from '../core/operands.js';
import { decimalOf, num, toBigInt } from '../core/number.js';
import { defineBuiltin } from '../core/registry.js';
import { isNumber, isSet, setOf } from '../core/value.js';
import { SIMPLE_BUILTINS } from '../eval/eval/builtins.js';

const NAMES = ['plus', 'minus', 'mul', 'div', 'rem'];
for (const name of NAMES) SIMPLE_BUILTINS.delete(name);

const INT_TEXT = /^-?[0-9]+$/;
// The exact integer value of n, or null when n is not an integer: 1e30 + 1 is 1000000000000000000000000000001.
const intOf = (n) => (INT_TEXT.test(n.text) ? BigInt(n.text) : toBigInt(n));

// A prec-64 binary float: sign (-1, 0, 1) x m x 2^e, m a 64-bit bigint with its top bit set, or zero.
const PREC = 64n;
const TOP = 1n << (PREC - 1n);
const LIMIT = 1n << PREC;

function bitLength(x) {
  return BigInt(x.toString(2).length);
}

// The prec-64 float nearest sign x p/q (p, q positive bigints), ties to even.
function roundRational(sign, p, q) {
  if (p === 0n) return { sign: 0, m: 0n, e: 0n };
  let k = bitLength(p) - bitLength(q); // value in [2^(k-1), 2^(k+1))
  const scaled = (shift) => (shift >= 0n ? [p << shift, q] : [p, q << -shift]);
  let [numr, den] = scaled(PREC - 1n - k);
  let m = numr / den;
  if (m >= LIMIT) {
    k += 1n;
    [numr, den] = scaled(PREC - 1n - k);
    m = numr / den;
  } else if (m < TOP) {
    k -= 1n;
    [numr, den] = scaled(PREC - 1n - k);
    m = numr / den;
  }
  const r = numr - m * den;
  const twice = r * 2n;
  if (twice > den || (twice === den && m % 2n === 1n)) m += 1n;
  if (m === LIMIT) {
    m = TOP;
    k += 1n;
  }
  return { sign, m, e: k - (PREC - 1n) };
}

// The prec-64 float a RegoNumber parses as (big.ParseFloat at prec 64).
function floatOf(n) {
  const d = decimalOf(n);
  if (d.sign === 0) return { sign: 0, m: 0n, e: 0n, neg: n.text.startsWith('-') };
  const digits = BigInt(d.digits);
  const exp10 = d.exp - BigInt(d.digits.length); // value = digits x 10^exp10
  if (exp10 >= 0n) return roundRational(d.sign, digits * 10n ** exp10, 1n);
  return roundRational(d.sign, digits, 10n ** -exp10);
}

const negFloat = (f) => (f.sign === 0 ? { sign: 0, m: 0n, e: 0n, neg: !f.neg } : { sign: -f.sign, m: f.m, e: f.e });

// Exact sum of two prec-64 floats, rounded to prec 64.
function addFloat(a, b) {
  if (a.sign === 0 && b.sign === 0) return { sign: 0, m: 0n, e: 0n, neg: a.neg && b.neg };
  if (a.sign === 0) return b;
  if (b.sign === 0) return a;
  const diff = a.e - b.e;
  if (diff > 130n) return a; // b is far below a's ulp: the sum rounds to a
  if (diff < -130n) return b;
  const e = a.e < b.e ? a.e : b.e;
  const sum = BigInt(a.sign) * (a.m << (a.e - e)) + BigInt(b.sign) * (b.m << (b.e - e));
  if (sum === 0n) return { sign: 0, m: 0n, e: 0n };
  const sign = sum < 0n ? -1 : 1;
  const mag = sum < 0n ? -sum : sum;
  return e >= 0n ? roundRational(sign, mag << e, 1n) : roundRational(sign, mag, 1n << -e);
}

function mulFloat(a, b) {
  if (a.sign === 0 || b.sign === 0) {
    return { sign: 0, m: 0n, e: 0n, neg: (a.sign < 0 || a.neg) !== (b.sign < 0 || b.neg) };
  }
  const e = a.e + b.e;
  const p = a.m * b.m;
  return e >= 0n ? roundRational(a.sign * b.sign, p << e, 1n) : roundRational(a.sign * b.sign, p, 1n << -e);
}

function quoFloat(a, b) {
  if (a.sign === 0) return { sign: 0, m: 0n, e: 0n, neg: a.neg !== (b.sign < 0) };
  const e = a.e - b.e;
  return e >= 0n
    ? roundRational(a.sign * b.sign, a.m << e, b.m)
    : roundRational(a.sign * b.sign, a.m, b.m << -e);
}

// Whether decimal digits (value 0.digits x 10^dp) parse at prec 64 back to f.
function roundTrips(f, digits, dp) {
  const exp10 = BigInt(dp) - BigInt(digits.length);
  const g = exp10 >= 0n
    ? roundRational(f.sign, BigInt(digits) * 10n ** exp10, 1n)
    : roundRational(f.sign, BigInt(digits), 10n ** -exp10);
  return g.m === f.m && g.e === f.e;
}

// The shortest decimal digits for f (not an integer, not zero): [digits, dp], value 0.digits x 10^dp, the
// closest such decimal that rounds back to f, ties to an even last digit, as Go's shortest 'g' chooses.
function shortestDigits(f) {
  const exact = (f.m * 5n ** -f.e).toString(); // f = exact x 10^f.e, e < 0 here
  const dp = exact.length + Number(f.e);
  for (let d = 1; d <= 25; d++) {
    const head = exact.slice(0, d).padEnd(d, '0');
    const base = BigInt(head);
    const candidates = [];
    for (const c of [base - 1n, base, base + 1n]) {
      if (c <= 0n) continue;
      let digits = c.toString();
      let point = dp;
      if (digits.length > d) { digits = digits.slice(0, d); point += 1; }
      digits = digits.replace(/0+$/, '') || '0';
      if (!roundTrips(f, digits, point)) continue;
      // Exact distance |c x 10^(dp-d) - f| scaled by a common positive factor.
      const t = BigInt(dp - d);
      const lhs = t >= 0n ? c * 10n ** t * 2n ** -f.e : c * 2n ** -f.e;
      const rhs = t >= 0n ? f.m : f.m * 10n ** -t;
      const dist = lhs > rhs ? lhs - rhs : rhs - lhs;
      candidates.push([digits, point, dist]);
    }
    if (candidates.length > 0) {
      candidates.sort((x, y) => {
        if (x[2] !== y[2]) return x[2] < y[2] ? -1 : 1;
        return Number(BigInt(x[0]) % 2n) - Number(BigInt(y[0]) % 2n);
      });
      return [candidates[0][0], candidates[0][1]];
    }
  }
  return [exact.replace(/0+$/, ''), dp];
}

// The text a computed prec-64 float prints as: an integer in full, else shortest 'g'.
function floatText(f) {
  if (f.sign === 0) return f.neg ? '-0' : '0';
  const neg = f.sign < 0 ? '-' : '';
  if (f.e >= 0n) return neg + (f.m << f.e).toString();
  const shift = -f.e;
  if (shift < PREC && f.m % (1n << shift) === 0n) return neg + (f.m >> shift).toString();
  const [digits, dp] = shortestDigits(f);
  const exp = dp - 1;
  if (exp < -4 || exp >= 6) {
    const mant = digits.length > 1 ? `${digits[0]}.${digits.slice(1)}` : digits;
    const eText = String(Math.abs(exp)).padStart(2, '0');
    return `${neg}${mant}e${exp < 0 ? '-' : '+'}${eText}`;
  }
  if (dp <= 0) return `${neg}0.${'0'.repeat(-dp)}${digits}`;
  if (dp >= digits.length) return neg + digits + '0'.repeat(dp - digits.length);
  return `${neg}${digits.slice(0, dp)}.${digits.slice(dp)}`;
}

const floatNumber = (f) => num(floatText(f));

// plus/minus/mul over numbers: exact on two integer values, else prec-64 float.
function arith(name, a, b) {
  const x = intOf(a);
  const y = intOf(b);
  if (x !== null && y !== null) {
    if (name === 'plus') return num(x + y);
    if (name === 'minus') return num(x - y);
    return num(x * y);
  }
  const fa = floatOf(a);
  const fb = floatOf(b);
  if (name === 'plus') return floatNumber(addFloat(fa, fb));
  if (name === 'minus') return floatNumber(addFloat(fa, negFloat(fb)));
  return floatNumber(mulFloat(fa, fb));
}

function numberOperands(name, a, b) {
  operandOf(name, 1, a, 'number');
  operandOf(name, 2, b, 'number');
}

/** add(a, b): the RegoNumber a + b. */
export function add(a, b) {
  numberOperands('plus', a, b);
  return arith('plus', a, b);
}

/** subtract(a, b): the RegoNumber a - b. */
export function subtract(a, b) {
  numberOperands('minus', a, b);
  return arith('minus', a, b);
}

/** multiply(a, b): the RegoNumber a * b. */
export function multiply(a, b) {
  numberOperands('mul', a, b);
  return arith('mul', a, b);
}

/** divide(a, b): the RegoNumber a / b; throws div's errors. */
export function divide(a, b) {
  numberOperands('div', a, b);
  if (decimalOf(b).sign === 0) throw builtinError('div', 'divide by zero');
  return floatNumber(quoFloat(floatOf(a), floatOf(b)));
}

function minusBuiltin([a, b]) {
  if (isNumber(a) && isNumber(b)) return arith('minus', a, b);
  if (isSet(a) && isSet(b)) return setOf(a.values().filter((v) => !b.has(v)));
  if (!isNumber(a) && !isSet(a)) throw operandTypeError('minus', 1, a, 'number', 'set');
  if (isNumber(b)) throw operandTypeError('minus', 2, b, 'set');
  throw operandTypeError('minus', 2, b, 'number');
}

function remBuiltin([a, b]) {
  numberOperands('rem', a, b);
  const x = intOf(a);
  const y = intOf(b);
  if (x === null || y === null) throw builtinError('rem', 'modulo on floating-point number');
  if (y === 0n) throw builtinError('rem', 'modulo by zero');
  return num(x % y);
}

defineBuiltin('plus', { fn: ([a, b]) => add(a, b) });
defineBuiltin('minus', { fn: minusBuiltin });
defineBuiltin('mul', { fn: ([a, b]) => multiply(a, b) });
defineBuiltin('div', { fn: ([a, b]) => divide(a, b) });
defineBuiltin('rem', { fn: remBuiltin });
