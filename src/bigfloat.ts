/**
 * Arbitrary precision binary floating point numbers built on BigInt.
 * A value is `m * 2^e`. Every rounding operation takes the target precision in bits.
 */
export interface BF { readonly m: bigint; readonly e: number }
/** Complex number made of two big floats. */
export interface BC { readonly re: BF; readonly im: BF }

export const ZERO: BF = { m: 0n, e: 0 };
export const ONE: BF = { m: 1n, e: 0 };

const abs = (a: bigint) => (a < 0n ? -a : a);
export function bitLength(a: bigint): number {
  a = abs(a);
  if (a === 0n) return 0;
  const f = Number(a);
  if (f !== Infinity) { const e = Math.floor(Math.log2(f)) + 1, B = BigInt(e); return a >> B ? e + 1 : a >> (B - 1n) ? e : e - 1; }
  const hex = a.toString(16);
  return (hex.length - 1) * 4 + (32 - Math.clz32(parseInt(hex[0]!, 16)));
}
function shr(a: bigint, n: number): bigint { return n >= 0 ? a >> BigInt(n) : a << BigInt(-n); }

/** Round to p bits (half away from zero). */
export function rnd(a: BF, p: number): BF {
  if (a.m === 0n) return ZERO;
  const n = bitLength(a.m) - p;
  if (n <= 0) return a;
  const half = 1n << BigInt(n - 1);
  const m = a.m < 0n ? -((-a.m + half) >> BigInt(n)) : (a.m + half) >> BigInt(n);
  return { m, e: a.e + n };
}
export const fromInt = (n: bigint | number): BF => ({ m: BigInt(n), e: 0 });
export function fromNumber(x: number): BF {
  if (x === 0) return ZERO;
  if (!Number.isFinite(x)) throw new RangeError('not finite');
  let e = 0;
  // scale up in two steps so that subnormals survive
  while (!Number.isInteger(x)) { x *= 2; e--; }
  return norm({ m: BigInt(x), e });
}
function norm(a: BF): BF {
  if (a.m === 0n) return ZERO;
  let { m, e } = a;
  while ((m & 0xffffffffn) === 0n) { m >>= 32n; e += 32; }
  while ((m & 1n) === 0n) { m >>= 1n; e++; }
  return { m, e };
}
/** Exponent of the leading bit: 2^(mag-1) <= |a| < 2^mag. */
export const mag = (a: BF): number => (a.m === 0n ? -Infinity : bitLength(a.m) + a.e);
export const isZero = (a: BF) => a.m === 0n;
export const sgn = (a: BF): number => (a.m > 0n ? 1 : a.m < 0n ? -1 : 0);
export const neg = (a: BF): BF => ({ m: -a.m, e: a.e });
export const fabs = (a: BF): BF => (a.m < 0n ? neg(a) : a);
export function add(a: BF, b: BF, p: number): BF {
  if (a.m === 0n) return rnd(b, p);
  if (b.m === 0n) return rnd(a, p);
  const ma = mag(a), mb = mag(b);
  if (ma - mb > p + 4) return rnd(a, p);
  if (mb - ma > p + 4) return rnd(b, p);
  return a.e >= b.e
    ? rnd({ m: (a.m << BigInt(a.e - b.e)) + b.m, e: b.e }, p)
    : rnd({ m: a.m + (b.m << BigInt(b.e - a.e)), e: a.e }, p);
}
export const sub = (a: BF, b: BF, p: number) => add(a, neg(b), p);
export const mul = (a: BF, b: BF, p: number): BF => rnd({ m: a.m * b.m, e: a.e + b.e }, p);
export function div(a: BF, b: BF, p: number): BF {
  if (b.m === 0n) throw new RangeError('division by zero');
  if (a.m === 0n) return ZERO;
  const s = Math.max(0, p + 4 + bitLength(b.m) - bitLength(a.m));
  return rnd({ m: (a.m << BigInt(s)) / b.m, e: a.e - b.e - s }, p);
}
export const ldexp = (a: BF, n: number): BF => (a.m === 0n ? a : { m: a.m, e: a.e + n });
export function cmp(a: BF, b: BF): number {
  if (sgn(a) !== sgn(b)) return sgn(a) - sgn(b) > 0 ? 1 : -1;
  const e = Math.min(a.e, b.e);
  if (Math.abs(mag(a) - mag(b)) > 1) return (mag(a) > mag(b) ? 1 : -1) * sgn(a);
  const d = (a.m << BigInt(a.e - e)) - (b.m << BigInt(b.e - e));
  return d > 0n ? 1 : d < 0n ? -1 : 0;
}
export const fromRat = (p: bigint, q: bigint, prec: number): BF => div(fromInt(p), fromInt(q), prec);
export function isqrt(n: bigint): bigint {
  if (n < 0n) throw new RangeError('isqrt of negative');
  if (n < 2n) return n;
  let x = 1n << BigInt((bitLength(n) + 1) >> 1);
  for (;;) { const y = (x + n / x) >> 1n; if (y >= x) return x; x = y; }
}
export function sqrt(a: BF, p: number): BF {
  if (a.m === 0n) return ZERO;
  if (a.m < 0n) throw new RangeError('sqrt of negative');
  let s = Math.max(0, 2 * p + 6 - bitLength(a.m));
  if ((a.e - s) & 1) s++;
  return rnd({ m: isqrt(a.m << BigInt(s)), e: (a.e - s) / 2 }, p);
}
export function toNumber(a: BF): number {
  const r = rnd(a, 53), m = Number(r.m);
  if (r.e > 1100) return m === 0 ? 0 : m * Infinity;
  const h = Math.trunc(r.e / 2);
  return m * 2 ** h * 2 ** (r.e - h);
}
export function floor(a: BF): bigint { return a.e >= 0 ? a.m << BigInt(a.e) : a.m >> BigInt(-a.e); }
export function nint(a: BF): bigint { return floor(add(a, { m: 1n, e: -1 }, 1e9)); }
export const isInt = (a: BF): boolean => a.m === 0n || a.e >= 0 || (a.m & ((1n << BigInt(-a.e)) - 1n)) === 0n;

/** Fixed point integer round(a * 2^wp). */
const fix = (a: BF, wp: number): bigint => shr(a.m, -(a.e + wp));

// ---- constants -------------------------------------------------------------
function cached(f: (wp: number) => bigint): (p: number) => BF {
  let have = 0, val = 0n;
  return p => {
    const wp = p + 16;
    if (wp > have) { have = Math.ceil(wp * 1.2); val = f(have + 16) >> 16n; }
    return rnd({ m: val, e: -have }, p + 4);
  };
}
function atanInv(n: bigint, wp: number, hyper = false): bigint {
  let t = (1n << BigInt(wp)) / n, s = t, k = 1n;
  const n2 = n * n;
  while (t !== 0n) { t /= n2; k += 2n; s += !hyper && (k & 2n) ? -(t / k) : t / k; }
  return s;
}
export const pi = cached(wp => 4n * (4n * atanInv(5n, wp) - atanInv(239n, wp)));
export const ln2 = cached(wp => 18n * atanInv(26n, wp, true) - 2n * atanInv(4801n, wp, true) + 8n * atanInv(8749n, wp, true));
export const euler = cached(wp => {
  // Brent-McMillan
  const n = Math.ceil(wp * 0.1733) + 2, w = wp + 2 * bitLength(BigInt(n)) + 20;
  const N2 = BigInt(n) * BigInt(n);
  const l = fix(ln(fromInt(n), w), w);
  let a = -l, b = 1n << BigInt(w), u = a, v = b;
  for (let k = 1n; b !== 0n || abs(a) > 1n; k++) { b = (b * N2) / (k * k); a = ((a * N2) / k + b) / k; u += a; v += b; }
  return ((u << BigInt(w)) / v) >> BigInt(w - wp);
});
export const catalan = cached(wp => {
  // G = pi/8 log(2+sqrt3) + 3/8 sum 1/((2k+1)^2 binom(2k,k))
  let s = 0n, t = 1n << BigInt(wp);
  for (let k = 0n; t !== 0n; k++) { s += t / ((2n * k + 1n) ** 2n); t = (t * (k + 1n)) / (2n * (2n * k + 1n)); }
  const w = wp + 10, a = mul(pi(w), ln(add(fromInt(2), sqrt(fromInt(3), w), w), w), w);
  return fix(ldexp(a, -3), wp) + (3n * s) / 8n;
});

// ---- elementary functions ----------------------------------------------------
export function exp(x: BF, p: number): BF {
  if (x.m === 0n) return ONE;
  const mg = mag(x);
  if (mg > 40) throw new RangeError('exponent out of range');
  if (mg < -p - 4) return add(ONE, x, p + 8);
  const wp = p + Math.max(mg, 0) + 20;
  const l2 = ln2(wp);
  const n = mg > -1 ? nint(div(x, l2, Math.max(mg, 1) + 10)) : 0n;
  const k = Math.floor(Math.sqrt(wp) / 1.5), w = wp + 2 * k;
  let r = fix(sub(x, mul(fromInt(n), ln2(w + 10), w + 10), w + 10), w);
  r >>= BigInt(k);
  const one = 1n << BigInt(w), W = BigInt(w);
  let s = one + r, t = r;
  for (let i = 2n; t !== 0n && t !== -1n; i++) { t = ((t * r) >> W) / i; s += t; }
  for (let i = 0; i < k; i++) s = (s * s) >> W;
  return rnd({ m: s, e: -w + Number(n) }, p);
}
export function ln(x: BF, p: number): BF {
  if (x.m <= 0n) throw new RangeError('ln of non-positive');
  let n = mag(x), y = ldexp(x, -n); // y in [1/2, 1)
  if (cmp(y, { m: 3n, e: -2 }) < 0) { y = ldexp(y, 1); n--; }
  const d = sub(y, ONE, 1e9);
  if (d.m === 0n && n === 0) return ZERO;
  const extra = n === 0 ? Math.max(0, -mag(d)) : 0;
  const k = Math.floor(Math.sqrt(p) / 2) + 1, wp = p + extra + k + 20;
  for (let i = 0; i < k; i++) y = sqrt(y, wp + 10);
  const z = fix(div(sub(y, ONE, wp + 10), add(y, ONE, wp + 10), wp + 10), wp + 10), W = BigInt(wp + 10);
  const z2 = (z * z) >> W;
  let t = z, s = z;
  for (let i = 3n; t !== 0n && t !== -1n; i += 2n) { t = (t * z2) >> W; s += t / i; }
  const r: BF = { m: s, e: -wp - 10 + k + 1 };
  return n === 0 ? rnd(r, p) : add(r, mul(fromInt(n), ln2(wp + 10), wp + 10), p);
}
export function sincos(x: BF, p: number): [BF, BF] {
  if (x.m === 0n) return [ZERO, ONE];
  const mg = mag(x), wp = p + Math.max(mg, 0) + 20 + Math.max(0, mg < 0 ? -mg : 0);
  let q = 0n, r = x;
  if (mg > -1) {
    const h = ldexp(pi(wp + 10), -1);
    q = nint(div(x, h, mg + 20));
    r = sub(x, mul(fromInt(q), h, wp + 10), wp + 10);
  }
  const W = BigInt(wp), z = fix(r, wp), z2 = (z * z) >> W;
  let s = z, c = 1n << W, ts = z, tc = c;
  for (let i = 1n; ts !== 0n || tc !== 0n; i += 2n) {
    tc = -((tc * z2) >> W) / (i * (i + 1n)); c += tc;
    ts = -((ts * z2) >> W) / ((i + 1n) * (i + 2n)); s += ts;
    if (abs(tc) <= 1n && abs(ts) <= 1n) break;
  }
  const S = rnd({ m: s, e: -wp }, p), C = rnd({ m: c, e: -wp }, p);
  switch (Number(((q % 4n) + 4n) % 4n)) {
    case 0: return [S, C];
    case 1: return [C, neg(S)];
    case 2: return [neg(S), neg(C)];
    default: return [neg(C), S];
  }
}
export function atan(x: BF, p: number): BF {
  if (x.m === 0n) return ZERO;
  if (x.m < 0n) return neg(atan(neg(x), p));
  const mg = mag(x);
  if (mg > 0 && cmp(x, ONE) > 0) return sub(ldexp(pi(p + 10), -1), atan(div(ONE, x, p + 10), p + 10), p);
  if (mg < -p) return rnd(x, p);
  const k = Math.max(0, Math.floor(Math.sqrt(p) / 2) + mg), wp = p + k + 20 + Math.max(0, -mg);
  let y = x;
  for (let i = 0; i < k; i++) y = div(y, add(ONE, sqrt(add(ONE, mul(y, y, wp), wp), wp), wp), wp);
  const W = BigInt(wp), z = fix(y, wp), z2 = (z * z) >> W;
  let s = z, t = z;
  for (let i = 3n; t !== 0n && t !== -1n; i += 2n) { t = -((t * z2) >> W); s += t / i; }
  return rnd({ m: s, e: -wp + k }, p);
}
export function atan2(y: BF, x: BF, p: number): BF {
  if (y.m === 0n) return x.m >= 0n ? ZERO : pi(p);
  if (x.m === 0n) return y.m > 0n ? ldexp(pi(p), -1) : neg(ldexp(pi(p), -1));
  const a = atan(div(y, x, p + 10), p + 10);
  if (x.m > 0n) return rnd(a, p);
  return y.m > 0n ? add(a, pi(p + 10), p) : sub(a, pi(p + 10), p);
}

// ---- decimal conversion ------------------------------------------------------
export function fromDecimal(s: string, p: number): BF {
  const m = /^([+-]?)(\d*)\.?(\d*)(?:[eE]([+-]?\d+))?$/.exec(s.trim());
  if (!m || (!m[2] && !m[3])) throw new SyntaxError(`bad number: ${s}`);
  const ex = parseInt(m[4] ?? '0', 10) - m[3]!.length;
  const n = BigInt((m[2] ?? '') + (m[3] ?? '')) * (m[1] === '-' ? -1n : 1n);
  return ex >= 0 ? rnd(fromInt(n * 10n ** BigInt(ex)), p) : fromRat(n, 10n ** BigInt(-ex), p);
}
/** Decimal digits and exponent: value = 0.d1d2d3... * 10^exp. */
function digitsOf(a: BF, digits: number): [string, number] {
  const L = 0.30102999566398120;
  let ex = Math.floor(mag(a) * L);
  for (;;) {
    const s = digits - ex; // want integer N ~ |a| * 10^s with `digits` digits
    let num = abs(a.m), den = 1n;
    if (s >= 0) num *= 10n ** BigInt(s); else den *= 10n ** BigInt(-s);
    if (a.e >= 0) num <<= BigInt(a.e); else den <<= BigInt(-a.e);
    const N = (2n * num + den) / (2n * den), str = N.toString();
    if (str.length === digits) return [str, ex];
    ex += str.length - digits;
  }
}
/** SymPy style decimal string with the requested number of significant digits. */
export function toDecimal(a: BF, digits: number, strip = false): string {
  if (a.m === 0n) return '0';
  const [d0, ex] = digitsOf(a, digits), sign = a.m < 0n ? '-' : '';
  const cut = (s: string) => { if (strip) { s = s.replace(/0+$/, ''); if (s.endsWith('.')) s += '0'; } return s; };
  if (ex > digits || ex < -4) {
    const body = cut(d0[0] + '.' + (d0.slice(1) || '0'));
    return `${sign}${body}e${ex - 1 >= 0 ? '+' : '-'}${Math.abs(ex - 1)}`;
  }
  if (ex <= 0) return sign + cut('0.' + '0'.repeat(-ex) + d0);
  return sign + cut(d0.slice(0, ex) + '.' + (d0.slice(ex) || (strip ? '0' : '')));
}

// ---- complex numbers -----------------------------------------------------------
export const C = (re: BF, im: BF = ZERO): BC => ({ re, im });
export const C0 = C(ZERO), C1 = C(ONE), CI = C(ZERO, ONE);
export const cint = (n: number | bigint): BC => C(fromInt(n));
export const cadd = (a: BC, b: BC, p: number): BC => C(add(a.re, b.re, p), add(a.im, b.im, p));
export const csub = (a: BC, b: BC, p: number): BC => C(sub(a.re, b.re, p), sub(a.im, b.im, p));
export const cneg = (a: BC): BC => C(neg(a.re), neg(a.im));
export const cconj = (a: BC): BC => C(a.re, neg(a.im));
export const cisZero = (a: BC) => a.re.m === 0n && a.im.m === 0n;
export const creal = (a: BC) => a.im.m === 0n;
export const cldexp = (a: BC, n: number): BC => C(ldexp(a.re, n), ldexp(a.im, n));
export const cmag = (a: BC): number => Math.max(mag(a.re), mag(a.im));
export function cmul(a: BC, b: BC, p: number): BC {
  if (creal(a) && creal(b)) return C(mul(a.re, b.re, p));
  const w = p + 10;
  return C(sub(mul(a.re, b.re, 2 * w), mul(a.im, b.im, 2 * w), p), add(mul(a.re, b.im, 2 * w), mul(a.im, b.re, 2 * w), p));
}
export function cdiv(a: BC, b: BC, p: number): BC {
  if (creal(b)) return C(div(a.re, b.re, p), div(a.im, b.re, p));
  const w = p + 10, n = add(mul(b.re, b.re, w), mul(b.im, b.im, w), w), t = cmul(a, cconj(b), w);
  return C(div(t.re, n, p), div(t.im, n, p));
}
export function cabs(a: BC, p: number): BF {
  if (creal(a)) return rnd(fabs(a.re), p);
  if (isZero(a.re)) return rnd(fabs(a.im), p);
  return sqrt(add(mul(a.re, a.re, 2 * p + 20), mul(a.im, a.im, 2 * p + 20), 2 * p + 20), p);
}
export function csqrt(a: BC, p: number): BC {
  if (creal(a)) return a.re.m >= 0n ? C(sqrt(a.re, p)) : C(ZERO, sqrt(neg(a.re), p));
  const w = p + 10, r = cabs(a, w);
  if (a.re.m >= 0n) {
    const s = sqrt(ldexp(add(r, a.re, w), -1), w);
    return C(rnd(s, p), div(a.im, ldexp(s, 1), p));
  }
  const s = sqrt(ldexp(sub(r, a.re, w), -1), w), u = div(fabs(a.im), ldexp(s, 1), p);
  return C(u, rnd(a.im.m < 0n ? neg(s) : s, p));
}
export function cexp(a: BC, p: number): BC {
  const r = exp(a.re, p + 5);
  if (creal(a)) return C(rnd(r, p));
  const [s, c] = sincos(a.im, p + 5);
  return C(mul(r, c, p), mul(r, s, p));
}
export const carg = (a: BC, p: number): BF => atan2(a.im, a.re, p);
export function cln(a: BC, p: number): BC {
  if (cisZero(a)) throw new RangeError('ln(0)');
  return C(creal(a) ? ln(fabs(a.re), p) : ldexp(ln(add(mul(a.re, a.re, 1e9), mul(a.im, a.im, 1e9), 2 * p + 40), p), -1), carg(a, p));
}
export function cpowi(a: BC, n: bigint, p: number): BC {
  if (n < 0n) return cdiv(C1, cpowi(a, -n, p + 10), p);
  const w = p + 2 * bitLength(n) + 5;
  let r = C1;
  for (const bit of n.toString(2)) { r = cmul(r, r, w); if (bit === '1') r = cmul(r, a, w); }
  return C(rnd(r.re, p), rnd(r.im, p));
}
export function cpow(a: BC, b: BC, p: number): BC {
  if (creal(b) && isInt(b.re) && mag(b.re) < 24) return cpowi(a, floor(b.re), p);
  if (cisZero(a)) { if (sgn(b.re) > 0) return C0; throw new RangeError('0**negative'); }
  if (creal(b) && b.re.m === 1n && b.re.e === -1) return csqrt(a, p);
  const w = p + 20 + Math.max(0, cmag(b));
  return cexp(cmul(b, cln(a, w), w), p);
}
export function csincos(a: BC, p: number): [BC, BC] {
  if (creal(a)) { const [s, c] = sincos(a.re, p); return [C(s), C(c)]; }
  const w = p + 20 + Math.max(0, -mag(a.im)), [s, c] = sincos(a.re, w), e = exp(a.im, w), ei = div(ONE, e, w);
  const ch = ldexp(add(e, ei, w), -1), sh = ldexp(sub(e, ei, w), -1);
  return [C(mul(s, ch, p), mul(c, sh, p)), C(mul(c, ch, p), neg(mul(s, sh, p)))];
}
export function csinhcosh(a: BC, p: number): [BC, BC] {
  const [s, c] = csincos(C(neg(a.im), a.re), p + Math.max(0, -cmag(a))); // sin(iz) = i sinh z
  return [C(s.im, neg(s.re)), c];
}
/** atan(z) = (i/2)(ln(1-iz) - ln(1+iz)) */
export function catan(a: BC, p: number): BC {
  if (creal(a)) return C(atan(a.re, p));
  const w = p + 20 + Math.max(0, -cmag(a)), iz = C(neg(a.im), a.re);
  const d = csub(cln(csub(C1, iz, w), w), cln(cadd(C1, iz, w), w), w);
  return C(rnd(ldexp(neg(d.im), -1), p), rnd(ldexp(d.re, -1), p));
}
export function casin(a: BC, p: number): BC {
  const w = p + 20 + Math.max(0, -2 * cmag(a));
  const r2 = csub(C1, cmul(a, a, 2 * w), w);
  if (creal(a) && sgn(r2.re) >= 0) return isZero(r2.re) ? C(ldexp(sgn(a.re) > 0 ? pi(p) : neg(pi(p)), -1)) : C(atan(div(a.re, sqrt(r2.re, w), w), p));
  // SymPy/mpmath convention on the cuts: asin(2) = pi/2 - i ln(2+sqrt3)
  const iz = C(neg(a.im), a.re), l = cln(cadd(iz, csqrt(r2, w), w), w);
  if (creal(a) && sgn(a.re) > 0) return C(rnd(l.im, p), neg(rnd(fabs(l.re), p)));
  if (creal(a)) return C(rnd(l.im, p), rnd(fabs(l.re), p));
  return C(rnd(l.im, p), rnd(neg(l.re), p));
}
export function cacos(a: BC, p: number): BC { return csub(C(ldexp(pi(p + 10), -1)), casin(a, p + 10), p); }

// ---- special functions -----------------------------------------------------------
const bern: [bigint, bigint][] = [[1n, 1n], [1n, 6n]];
const gcd = (a: bigint, b: bigint): bigint => { a = abs(a); b = abs(b); while (b) [a, b] = [b, a % b]; return a; };
/** Bernoulli number B_{2n} as a reduced fraction. */
export function bernoulli2(n: number): [bigint, bigint] {
  for (let m = bern.length; m <= n; m++) {
    // sum_{j<=2m} C(2m+1, j) B_j = 0
    let num = -(BigInt(2 * m + 1)), den = 2n, c = 1n; // B_1 term: C(2m+1,1)*(-1/2)
    const M = BigInt(2 * m + 1);
    for (let j = 0; j < m; j++) {
      const [p, q] = bern[j]!;
      num = num * q + c * p * den; den *= q;
      const g = gcd(num, den); num /= g; den /= g;
      const J = BigInt(2 * j);
      c = (c * (M - J) * (M - J - 1n)) / ((J + 1n) * (J + 2n));
    }
    num = -num; den *= M;
    const g = gcd(num, den);
    bern.push([num / g, den / g]);
  }
  return bern[n]!;
}
/** log Gamma for Re z > 0 through Stirling's series (continuous branch). */
export function cloggamma(z: BC, p: number): BC {
  const w = p + 30;
  if (sgn(z.re) <= 0 && creal(z) && isInt(z.re)) throw new RangeError('gamma pole');
  const need = Math.ceil(w * 0.12) + 3;
  let shift = C0, y = z, k = 0;
  while (toNumber(y.re) < need) { shift = cadd(shift, cln(y, w), w); y = cadd(y, C1, w + 40); if (++k > 1e5) throw new RangeError('argument too large'); }
  const l = cln(y, w), half: BF = { m: 1n, e: -1 };
  let s = csub(cmul(csub(y, C(half), w), l, w), y, w);
  s = cadd(s, C(ldexp(ln(ldexp(pi(w), 1), w), -1)), w);
  let t = cdiv(C1, y, w);
  const t2 = cmul(t, t, w);
  for (let n = 1; n < 2 * need + 20; n++) {
    const [bp, bq] = bernoulli2(n), term = cmul(t, C(fromRat(bp, bq * BigInt(2 * n * (2 * n - 1)), w)), w);
    s = cadd(s, term, w);
    if (cmag(term) < -w) break;
    t = cmul(t, t2, w);
  }
  return csub(s, shift, p);
}
export function cgamma(z: BC, p: number): BC {
  const w = p + 20 + Math.max(0, 2 * cmag(z));
  if (creal(z) && isInt(z.re)) {
    if (sgn(z.re) <= 0) throw new RangeError('gamma pole');
    if (mag(z.re) < 12) { let r = 1n; const n = floor(z.re); for (let i = 2n; i < n; i++) r *= i; return C(rnd(fromInt(r), p)); }
  }
  if (toNumber(z.re) < 0.5) {
    const P = C(pi(w)), s = csincos(cmul(P, z, w), w)[0];
    return cdiv(P, cmul(s, cgamma(csub(C1, z, w), w), w), p);
  }
  const r = cexp(cloggamma(z, w), p);
  return creal(z) ? C(r.re) : r;
}
/** Hurwitz zeta by Euler-Maclaurin summation. */
export function chzeta(s: BC, a: BC, p: number): BC {
  const w = p + 40 + Math.max(0, 4 * cmag(s)), N = Math.ceil(w * 0.25) + Math.ceil(Math.abs(toNumber(s.im))) + 5;
  let sum = C0;
  const ms = cneg(s);
  for (let k = 0; k < N; k++) sum = cadd(sum, cpow(cadd(a, cint(k), w), ms, w), w);
  const x = cadd(a, cint(N), w), xs = cpow(x, ms, w);
  sum = cadd(sum, cdiv(cmul(x, xs, w), csub(s, C1, w), w), w);
  sum = cadd(sum, cldexp(xs, -1), w);
  let t = cdiv(cmul(s, xs, w), x, w), f = 2n;
  const xi2 = cdiv(C1, cmul(x, x, w), w);
  for (let k = 1; k < 4 * N; k++) {
    const [bp, bq] = bernoulli2(k), term = cmul(t, C(fromRat(bp, bq * f, w)), w);
    sum = cadd(sum, term, w);
    if (cisZero(term) || cmag(term) < cmag(sum) - p - 8) break;
    const k2 = 2 * k;
    t = cmul(cmul(t, cmul(cadd(s, cint(k2 - 1), w), cadd(s, cint(k2), w), w), w), xi2, w);
    f *= BigInt((k2 + 1) * (k2 + 2));
  }
  return C(rnd(sum.re, p), rnd(sum.im, p));
}
export function czeta(s: BC, p: number): BC {
  if (toNumber(s.re) < 0) {
    // reflection: zeta(s) = 2^s pi^(s-1) sin(pi s/2) Gamma(1-s) zeta(1-s)
    const w = p + 30 + Math.max(0, 2 * cmag(s)), P = C(pi(w)), t = csub(C1, s, w);
    if (creal(s) && isInt(s.re) && (floor(s.re) & 1n) === 0n) return C0;
    let r = cmul(cpow(cint(2), s, w), cpow(P, cneg(t), w), w);
    r = cmul(r, csincos(cldexp(cmul(P, s, w), -1), w)[0], w);
    return cmul(cmul(r, cgamma(t, w), w), chzeta(t, C1, w), p);
  }
  return chzeta(s, C1, p);
}
export function cpolygamma(n: number, z: BC, p: number): BC {
  const w = p + 30;
  if (creal(z) && isInt(z.re) && sgn(z.re) <= 0) throw new RangeError('polygamma pole');
  if (n > 0) {
    let f = 1n; for (let i = 2n; i <= BigInt(n); i++) f *= i;
    let head = C0, y = z;
    while (toNumber(y.re) <= 0) { head = cadd(head, cpowi(y, BigInt(-n - 1), w), w); y = cadd(y, C1, w + 40); }
    return cmul(cint(n % 2 ? f : -f), cadd(head, chzeta(cint(n + 1), y, w), w), p);
  }
  let y = z, s = C0;
  while (toNumber(y.re) < w * 0.12 + 3) { s = csub(s, cdiv(C1, y, w), w); y = cadd(y, C1, w + 40); }
  s = csub(cadd(s, cln(y, w), w), cdiv(C1, cldexp(y, 1), w), w);
  const y2 = cdiv(C1, cmul(y, y, w), w);
  let t = y2;
  for (let k = 1; k < w; k++) {
    const [bp, bq] = bernoulli2(k), term = cmul(t, C(fromRat(bp, bq * BigInt(2 * k), w)), w);
    s = csub(s, term, w);
    if (cmag(term) < -w) break;
    t = cmul(t, y2, w);
  }
  return C(rnd(s.re, p), rnd(s.im, p));
}
const sizeBits = (z: BC) => { const n = Math.abs(toNumber(z.re)) + Math.abs(toNumber(z.im)); if (n > 1e4) throw new RangeError('argument too large'); return Math.ceil(n * 3); };
/** Sum t_k with t_{k+1} = t_k * ratio(k); terms are weighted by weight(k). */
function hyp(first: BC, ratio: (k: number, w: number) => BC, w: number, weight?: (k: number) => BC): BC {
  let t = first, s = C0;
  for (let k = 0; ; k++) {
    const u = weight ? cmul(t, weight(k), w) : t;
    s = cadd(s, u, w);
    if (k > 2 && (cisZero(t) || cmag(t) < -w)) return s;
    if (k > 2e5) throw new RangeError('series does not converge');
    t = cmul(t, ratio(k, w), w);
  }
}
export function cerf(z: BC, p: number): BC {
  if (cisZero(z)) return C0;
  if (creal(z) && Math.abs(toNumber(z.re)) > Math.sqrt(p) + 3) return cint(sgn(z.re));
  const z2n = toNumber(z.re) ** 2 + toNumber(z.im) ** 2;
  if (z2n > 1e5) throw new RangeError('argument too large');
  const w = p + 30 + Math.ceil(z2n * 1.5) + Math.max(0, -cmag(z)), z2 = cneg(cmul(z, z, w));
  const s = hyp(z, k => cdiv(z2, cint(k + 1), w), w, k => C(fromRat(1n, BigInt(2 * k + 1), w)));
  return cmul(s, C(div(fromInt(2), sqrt(pi(w), w), w)), p);
}
export function cerfc(z: BC, p: number): BC {
  const x = toNumber(z.re), w = p + 30;
  if (creal(z) && x * x > 0.35 * p + 4 && x > 0) {
    // continued fraction, evaluated bottom-up
    const n = Math.ceil((w * w) / (x * x) / 4) + 20;
    let f = z;
    for (let k = n; k > 0; k--) f = cadd(z, cdiv(C(fromRat(BigInt(k), 2n, w)), f, w), w);
    return cdiv(cexp(cneg(cmul(z, z, w)), w), cmul(f, C(sqrt(pi(w), w)), w), p);
  }
  const extra = creal(z) && x > 0 ? Math.ceil(x * x * 1.5) : 0;
  return csub(C1, cerf(z, p + 20 + extra), p + 20 + extra);
}
/** Entire part of the exponential integral: sum z^k/(k k!). */
export function cein(z: BC, p: number): BC {
  const w = p + 30 + sizeBits(z);
  return cisZero(z) ? C0 : hyp(z, k => cdiv(z, cint(k + 2), w), w, k => C(fromRat(1n, BigInt(k + 1), w)));
}
export function cSi(z: BC, p: number): BC {
  const w = p + 30 + sizeBits(z), z2 = cneg(cmul(z, z, w));
  return cisZero(z) ? C0 : hyp(z, k => cdiv(z2, cint((2 * k + 2) * (2 * k + 3)), w), w, k => C(fromRat(1n, BigInt(2 * k + 1), w)));
}
/** Cin part: sum_{k>=1} (-z^2)^k / (2k (2k)!) */
export function cCi0(z: BC, p: number): BC {
  const w = p + 30 + sizeBits(z), z2 = cneg(cmul(z, z, w));
  return cisZero(z) ? C0 : hyp(cldexp(z2, -1), k => cdiv(z2, cint((2 * k + 3) * (2 * k + 4)), w), w, k => C(fromRat(1n, BigInt(2 * k + 2), w)));
}
/** Fresnel S (which = 1) and C (which = 0) integrals with the pi/2 normalisation. */
export function cfresnel(z: BC, which: 0 | 1, p: number): BC {
  if (cisZero(z)) return C0;
  const w0 = p + 30, h = cldexp(cmul(C(pi(w0)), cmul(z, z, w0), w0), -1), w = w0 + sizeBits(h);
  const q = cldexp(cmul(C(pi(w)), cmul(z, z, w), w), -1), q2 = cneg(cmul(q, q, w));
  return hyp(which ? cmul(z, q, w) : z, k => cdiv(q2, cint((2 * k + 1 + which) * (2 * k + 2 + which)), w), w, k => C(fromRat(1n, BigInt(4 * k + 1 + 2 * which), w)));
}
/** Bessel J (sign = -1) or I (sign = 1) of order nu via the ascending series. */
export function cbessel(nu: BC, z: BC, sign: 1 | -1, p: number): BC {
  if (cisZero(z)) { if (cisZero(nu)) return C1; if (sgn(nu.re) > 0) return C0; throw new RangeError('bessel pole'); }
  if (creal(nu) && isInt(nu.re) && sgn(nu.re) < 0) {
    const r = cbessel(cneg(nu), z, sign, p);
    return sign < 0 && (floor(nu.re) & 1n) ? cneg(r) : r;
  }
  const w = p + 40 + sizeBits(z), h = cldexp(z, -1), h2 = cmul(cmul(h, h, w), cint(sign), w);
  const first = cdiv(cpow(h, nu, w), cgamma(cadd(nu, C1, w), w), w);
  return hyp(first, k => cdiv(h2, cmul(cint(k + 1), cadd(nu, cint(k + 1), w), w), w), w);
}
export function clambertw(z: BC, k: number, p: number): BC {
  if (cisZero(z)) { if (k === 0) return C0; throw new RangeError('LambertW pole'); }
  const x = toNumber(z.re), y = toNumber(z.im), br = x + Math.exp(-1);
  let w: BC;
  const near = Math.hypot(br, y) < 0.3;
  if (near && (k === 0 || (k === -1 && y >= 0) || (k === 1 && y < 0))) {
    const s = csqrt(cldexp(cadd(cmul(z, C(exp(ONE, 80)), 80), C1, 80), 1), 80), pm = k === 0 ? s : cneg(s);
    w = cadd(csub(cint(-1), cdiv(cmul(pm, pm, 80), cint(3), 80), 80), pm, 80);
  } else if (k === 0 && Math.hypot(x, y) < 3) w = cln(cadd(C1, z, 60), 60);
  else if (k === -1 && y === 0 && x < 0) { const l = Math.log(-x); w = C(fromNumber(l - Math.log(-l))); }
  else { const l = cadd(cln(z, 60), C(ZERO, mul(ldexp(pi(60), 1), fromInt(k), 60)), 60); w = csub(l, cln(l, 60), 60); }
  for (let prec = 60, i = 0; i < 200; i++) {
    const q = Math.min(prec, p + 20), e = cexp(w, q), f = csub(cmul(w, e, q), z, q), w1 = cadd(w, C1, q);
    if (cisZero(w1) || cisZero(f)) { if (prec >= p + 20) break; prec *= 2; continue; }
    const d = csub(cmul(e, w1, q), cdiv(cmul(cadd(w, cint(2), q), f, q), cldexp(w1, 1), q), q), step = cdiv(f, d, q);
    w = csub(w, step, q);
    if (cmag(step) < cmag(w) - q / 2 + 2) { if (prec >= p + 20) break; prec = prec * 2 + 10; }
  }
  return C(rnd(w.re, p), rnd(w.im, p));
}
/** Complete elliptic integrals K(m), E(m) with AGM. */
export function cellip(m: BC, p: number): [BC, BC] {
  const w = p + 30;
  let a = C1, b = csqrt(csub(C1, m, w), w), s = cldexp(m, -1), t = 0;
  if (cisZero(b)) throw new RangeError('elliptic pole');
  for (let i = 0; i < 200; i++) {
    const c = cldexp(csub(a, b, w), -1);
    if (cisZero(c) || cmag(c) < -w + 4) break;
    const a1 = cldexp(cadd(a, b, w), -1);
    b = csqrt(cmul(a, b, w), w); a = a1;
    s = cadd(s, cldexp(cmul(c, c, w), t++), w);
  }
  const K = cdiv(C(ldexp(pi(w), -1)), a, w);
  return [C(rnd(K.re, p), rnd(K.im, p)), cmul(K, csub(C1, s, w), p)];
}
