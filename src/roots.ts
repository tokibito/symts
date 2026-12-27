/** Exact and numerical roots of univariate polynomials. */
import * as B from './bigfloat.ts';
import type { BC } from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, S, Func, I, add, div, exp, expand, func, half, hooks, int, inv, is, isInt, isNeg, isNumeric, isPos, isRat, isReal, mul, neg, none, one, pi, pow, rat, rcmp, same, sqrt, sub, two, zero, isMul, coeffMul, bgcd, isPow, mulFactors, isFunc, defs, digitsToBits,
} from './core.ts';
import { evalfC, raw, special, NotNumeric } from './evalf.ts';
import { cos, sin } from './functions.ts';
import { type UP, NotPolynomial, cnorm, factor, polyIn, uExpr, uFactor, uTrim } from './polys.ts';
import { sqrtdenest, simplify, radsimp } from './simplify.ts';

/** Complex roots in double precision by the Aberth iteration. */
export function numericRoots(c: BC[], prec = 64): BC[] {
  const n = c.length - 1;
  if (n < 1) return [];
  const w = prec + 30 + 4 * n, lc = c[n]!, a = c.map(x => B.cdiv(x, lc, w));
  // starting radius from the Fujiwara bound
  let r = 0;
  for (let i = 0; i < n; i++) { const m = B.cmag(a[i]!); if (m > -Infinity) r = Math.max(r, 2 ** Math.min(500, m / (n - i))); }
  let z = Array.from({ length: n }, (_, k) => { const t = (2 * Math.PI * k) / n + 0.4; return B.C(B.fromNumber((r || 1) * 0.7 * Math.cos(t)), B.fromNumber((r || 1) * 0.7 * Math.sin(t))); });
  const ev = (x: BC, p: number): [BC, BC] => { let f = a[n]!, d = B.C0; for (let i = n - 1; i >= 0; i--) { d = B.cadd(B.cmul(d, x, p), f, p); f = B.cadd(B.cmul(f, x, p), a[i]!, p); } return [f, d]; };
  for (let it = 0; it < 500; it++) {
    const p = Math.min(w, 80 + it * 20); let big = -Infinity;
    z = z.map((x, i) => {
      const [f, d] = ev(x, p);
      if (B.cisZero(f)) return x;
      let s = B.C0;
      z.forEach((y, j) => { if (j !== i) { const q = B.csub(x, y, p); if (!B.cisZero(q)) s = B.cadd(s, B.cdiv(B.C1, q, p), p); } });
      if (B.cisZero(d)) return B.cadd(x, B.C(B.fromNumber(1e-3), B.fromNumber(1e-3)), p);
      const nt = B.cdiv(f, d, p), den = B.csub(B.C1, B.cmul(nt, s, p), p);
      if (B.cisZero(den)) return x;
      const st = B.cdiv(nt, den, p);
      big = Math.max(big, B.cmag(st) - Math.max(B.cmag(x), -prec));
      return B.csub(x, st, p);
    });
    if (big < -prec - 8 && p >= Math.min(w, prec + 30)) break;
  }
  const tol = -prec * 0.75;
  z = z.map(x => { const m = B.cmag(x); return B.C(B.mag(x.re) < m + tol ? B.ZERO : B.rnd(x.re, prec), B.mag(x.im) < m + tol ? B.ZERO : B.rnd(x.im, prec)); });
  // real roots ascending, then complex ones by real part with the lower conjugate first
  return z.sort((x, y) => { const p = B.creal(x), q = B.creal(y); if (p !== q) return p ? -1 : 1; const d = B.sub(x.re, y.re, prec); if (!p && B.mag(d) < Math.max(B.cmag(x), 0) + tol / 2) return B.cmp(x.im, y.im); return B.cmp(x.re, y.re); });
}
/** All numeric roots of a polynomial with numeric coefficients. */
export function nroots(e: ExprLike, digits = 15): Expr[] {
  const x0 = S(e), x = x0.freeSymbols[0], p = x && polyIn(x0, x);
  if (!p) throw new NotPolynomial('nroots expects a polynomial in one variable');
  const c = p.map(a => evalfC(a, digitsToBits(digits) + 40));
  if (c.some(a => !a)) throw new NotPolynomial('coefficients must be numbers');
  return numericRoots(c as BC[], digitsToBits(digits) + 10).map(z => hooks.ops.N!(add(new FloatOf(z.re, digits).e, mul(new FloatOf(z.im, digits).e, I)), digits));
}
class FloatOf { e: Expr; constructor(v: B.BF, d: number) { this.e = B.isZero(v) ? zero : hooks.ops.mkFloat!(v, d); } }

special.set('CRootOf', (e, p) => {
  const [f, i] = e.args as [Expr, Rat], x = f.freeSymbols[0]!, c = polyIn(f, x)!.map(a => raw(a, 2 * p + 60)), rs = numericRoots(c, Math.max(p, 64)), r = rs[Number(i.p)];
  if (!r) throw new NotNumeric('root index out of range');
  return r;
});
/** Isolate real numbers: is the i-th root real? */
defs.set('CRootOf', { evalf: () => undefined, is: ([f, i], p) => { if (p !== 'real' && p !== 'finite') return undefined; if (p === 'finite') return true; const v = evalfC(new Func('CRootOf', [f!, i!]), 64); return v ? B.isZero(v.im) : undefined; } });
/** Sum of expr(t) over all roots t of poly(t). */
special.set('RootSum', (e, p) => {
  const [f, t, g] = e.args as [Expr, any, Expr], c = polyIn(f, t)!.map(a => raw(a, p + 60));
  return numericRoots(c, p + 20).map(r => raw(g, p + 10, new Map([[t.key, r]]))).reduce((a, b) => B.cadd(a, b, p));
});
defs.set('RootSum', { evalf: () => undefined });

const third = rat(1, 3), S3 = sqrt(3);
/** exp(2*pi*i*k/n)-type values as cos + i sin when these are elementary. */
function unit(r: Rat): Expr {
  const a = mul(r, pi), c = cos(a), s = sin(a);
  return add(c, mul(I, s));
}
const nice = (e: Expr): Expr => { if (!isNumeric(e)) return e; const r = sqrtdenest(radsimp(e)); return r; };
/** Any square root of a perfect square, else the principal root. */
export function anySqrt(e: Expr): Expr {
  if (isRat(e)) return sqrt(e);
  const f = factor(e), [c0, r] = coeffMul(f), ng = isNeg(c0);
  const out: Expr[] = [sqrt(ng ? neg(c0) : c0)], keep: Expr[] = ng ? [none] : [];
  for (const t of mulFactors(r)) if (isPow(t) && isInt(t.exp) && !(t.exp.p & 1n)) out.push(pow(t.base, div(t.exp, two))); else keep.push(t);
  return mul(...out, sqrt(keep.length ? expand(mul(...keep)) : one));
}
export function quadratic(a: Expr, b: Expr, c: Expr): [Expr, Expr] {
  if (b === zero) { const w = simplifyRatio(neg(div(c, a))), r = isNumeric(w) ? nice(sqrt(w)) : anySqrt(w); return isNeg(r) ? [r, neg(r)] : [neg(r), r]; }
  const D = cnormE(sub(mul(b, b), mul(int(4), a, c))), d = isNumeric(D) ? nice(sqrt(D)) : anySqrt(D), t = mul(two, a);
  const mk = (s: Expr) => { const n = add(neg(b), s); return isRat(t) || isNumeric(a) ? expand(div(n, t)) : isMul(n) || d.kind !== 'pow' ? hooks.ops.cancel!(div(n, t)) : div(n, t); };
  return [mk(neg(d)), mk(d)];
}
const simplifyRatio = (e: Expr) => (isNumeric(e) ? e : hooks.ops.cancel!(e));
const cnormE = (e: Expr) => (isRat(e) ? e : isNumeric(e) ? cnorm(e) : expand(e));
function cubic(c: UP): Expr[] {
  const [d0, c0, b0] = c.map(x => cnorm(div(x, c[3]!))) as [Expr, Expr, Expr];
  const sh = div(b0, int(3)), p = cnormE(sub(c0, div(mul(b0, b0), int(3)))), q = cnormE(add(d0, neg(div(mul(b0, c0), int(3))), mul(rat(2, 27), pow(b0, int(3)))));
  if (p === zero) return binomial(3, neg(q)).map(r => expand(sub(r, sh)));
  if (q === zero) { const [u, v] = quadratic(one, zero, p); return [zero, u, v].map(r => sub(r, sh)); }
  const D = cnormE(add(div(mul(q, q), int(4)), div(pow(p, int(3)), int(27))));
  if (isReal(p) && isReal(q) && isNeg(D)) {
    // three real roots: Viete's trigonometric form keeps the result manifestly real
    const m = sqrt(expand(div(p, int(-3)))), t = div(func('acos', nice(mul(rat(3, 2), div(q, p), inv(m)))), int(3));
    return [0, 1, 2].map(k => sub(mul(two, m, cos(sub(t, mul(rat(2 * k, 3), pi)))), sh)).sort((a, b) => a.toNumber() - b.toNumber());
  }
  const sD = sqrt(D);
  let h = nice(add(neg(div(q, two)), sD));
  // choose the larger radicand to avoid a vanishing or negative cube root
  if (isNumeric(h) && isReal(h) && isPos(q)) h = nice(sub(neg(div(q, two)), sD));
  const u = isNeg(h) ? neg(pow(neg(h), third)) : pow(h, third), v = neg(div(p, mul(int(3), u)));
  const w = [one, add(rat(-1, 2), mul(rat(-1, 2), S3, I)), add(rat(-1, 2), mul(rat(1, 2), S3, I))];
  return w.map((z, i) => add(i ? mul(z, u) : u, i ? mul(w[3 - i]!, v) : v, neg(sh)));
}
function quartic(c: UP): Expr[] {
  const [e0, d0, c0, b0] = c.map(x => cnorm(div(x, c[4]!))) as [Expr, Expr, Expr, Expr];
  if (b0 === zero && d0 === zero) return biquadratic(c0, e0);
  // depressed quartic y^4 + p y^2 + q y + r
  const b2 = mul(b0, b0), sh = div(b0, int(4)), p = cnormE(sub(c0, mul(rat(3, 8), b2))), q = cnormE(add(d0, neg(div(mul(b0, c0), two)), div(mul(b2, b0), int(8))));
  const r = cnormE(add(e0, neg(div(mul(b0, d0), int(4))), div(mul(b2, c0), int(16)), mul(rat(-3, 256), b2, b2)));
  if (q === zero) return biquadratic(p, r).map(x => expand(sub(x, sh)));
  // resolvent cubic for m: 8m^3 + 8p m^2 + (2p^2 - 8r) m - q^2 = 0
  const res = [neg(mul(q, q)), cnormE(sub(mul(two, p, p), mul(int(8), r))), mul(int(8), p), int(8)], ms = isNumeric(p) && isNumeric(q) && isNumeric(r) ? polyRoots(res).roots.map(x => x[0]) : cubic(res);
  const m = ms.find(z => isPos(z)) ?? ms.find(z => is(z, 'zero') === false) ?? ms[0]!, s = nice(sqrt(mul(two, m)));
  const out: Expr[] = [];
  for (const g of [one, none]) { const t = nice(sqrt(expand(add(mul(int(-2), p), mul(int(-2), m), neg(div(mul(g, two, q), s)))))); for (const h of [none, one]) out.push(sub(div(add(mul(g, s), mul(h, t)), two), sh)); }
  return out;
}
function biquadratic(b: Expr, c: Expr): Expr[] {
  const D = cnormE(sub(mul(b, b), mul(int(4), c)));
  if (isNeg(D) && isPos(c)) {
    const s = sqrt(c), u = nice(sqrt(expand(sub(mul(two, s), b)))), v = nice(sqrt(expand(add(mul(two, s), b))));
    return [[none, none], [none, one], [one, none], [one, one]].map(([g, h]) => add(mul(half, g!, u), mul(half, h!, v, I)));
  }
  return quadratic(one, b, c).flatMap(y => { const r = nice(sqrt(isNumeric(y) ? expand(y) : y)); return [neg(r), r]; });
}
/** Roots of x^n = a. */
function binomial(n: number, a: Expr): Expr[] {
  const out: Expr[] = [];
  if (isReal(a) && isNeg(a)) { const m = nice(pow(neg(a), rat(1, n))); for (let k = 0; k < n; k++) out.push(expand(mul(m, unit(rat(2 * k + 1, n))))); } else { const m = nice(pow(a, rat(1, n))); for (let k = 0; k < n; k++) out.push(expand(mul(m, unit(rat(2 * k, n))))); }
  return out;
}
export interface Roots { roots: [Expr, number][]; /** False when some roots could not be expressed. */ complete: boolean }
/** Roots with multiplicity. With `implicit`, unsolvable numeric factors give CRootOf objects. */
export function polyRoots(p: UP, o: { implicit?: boolean; x?: Expr } = {}): Roots {
  p = uTrim(p.map(cnorm));
  if (p.length <= 1) return { roots: [], complete: p.length === 1 };
  const x = o.x ?? hooks.ops.dummyX!(), out: [Expr, number][] = [];
  let complete = true;
  let fs: [UP, number][];
  try { fs = uFactor(p, x)[1]; } catch (e) { if (!(e instanceof NotPolynomial)) throw e; fs = [[p, 1]]; }
  for (const [f, m] of fs) { const r = irreducibleRoots(f, x, o.implicit ?? false); if (r) out.push(...r.map(z => [z, m] as [Expr, number])); else complete = false; }
  // merge equal roots
  const merged: [Expr, number][] = [];
  for (const [r, m] of out) { const h = merged.find(q => same(q[0], r)); if (h) h[1] += m; else merged.push([r, m]); }
  return { roots: merged.sort(rootOrder), complete };
}
function rootOrder(a: [Expr, number], b: [Expr, number]): number {
  if (!isNumeric(a[0]) || !isNumeric(b[0])) return 0;
  const x = evalfC(a[0], 40), y = evalfC(b[0], 40);
  if (!x || !y) return 0;
  const p = B.isZero(x.im), q = B.isZero(y.im);
  if (p !== q) return p ? -1 : 1;
  const d = B.toNumber(B.sub(x.re, y.re, 40));
  return Math.abs(d) > 1e-9 ? d : B.cmp(x.im, y.im);
}
function irreducibleRoots(f: UP, x: Expr, implicit: boolean): Expr[] | undefined {
  const n = f.length - 1;
  if (n === 1) return [cnorm(neg(div(f[0]!, f[1]!)))];
  if (n === 2) return quadratic(f[2]!, f[1]!, f[0]!);
  // polynomial in x^k
  let k = 0; f.forEach((c, i) => { if (c !== zero) k = Number(bgcd(BigInt(k), BigInt(i))); });
  if (k === n) return n <= 12 || !f.every(isNumeric) ? binomial(n, cnorm(neg(div(f[0]!, f[n]!)))) : implicitRoots(f, x);
  if (n === 4 && k === 2) return quartic(f);
  if (k > 1) { const g = irreducibleRoots(f.filter((_, i) => i % k === 0), x, false); if (g) return g.flatMap(y => binomial(k, y)); }
  if (n === 3) return cubic(f);
  if (n === 4 && (!implicit || f.some(c => !isRat(c)))) return quartic(f);
  if (n === 4) return quartic(f);
  // cyclotomic polynomials
  if (f.every(isInt) && f[n] === one && f[0] === one) { const c = cyclotomicIndex(f as Rat[]); if (c) { const r: Expr[] = []; for (let j = 1; j < c; j++) if (bgcd(BigInt(j), BigInt(c)) === 1n) r.push(unit(rat(2 * j, c))); return r; } }
  // palindromic: y = x + 1/x halves the degree
  if (n % 2 === 0 && n <= 8 && f.every((c, i) => same(c, f[n - i]!))) {
    const h = n / 2; let g: UP = Array(h + 1).fill(zero);
    // T_k(y) = x^k + x^-k
    const T: UP[] = [[two], [zero, one]]; for (let i = 2; i <= h; i++) T.push(uTrim(Array.from({ length: i + 1 }, (_, j) => sub(T[i - 1]![j - 1] ?? zero, T[i - 2]![j] ?? zero))));
    g = g.map((_, j) => add(f[h] !== undefined && j === 0 ? f[h]! : zero, ...Array.from({ length: h }, (_, i) => mul(f[h + i + 1]!, T[i + 1]![j] ?? zero))));
    const ys = polyRoots(g);
    if (ys.complete && ys.roots.reduce((s, r) => s + r[1], 0) === h) return ys.roots.flatMap(([y]) => quadratic(one, neg(y), one));
  }
  return implicit ? implicitRoots(f, x) : undefined;
}
function implicitRoots(f: UP, x: Expr): Expr[] | undefined { if (!f.every(isRat)) return undefined; const v = hooks.ops.rootVar!(x), e = uExpr(f, v); return f.slice(1).map((_, i) => new Func('CRootOf', [e, int(i)])); }
hooks.ops.rootVar = (x: Expr) => x;
function cyclotomicIndex(f: Rat[]): number | undefined {
  const n = f.length - 1;
  for (let m = n + 1; m <= 6 * n + 6; m++) {
    let t = m; for (let p = 2, r = m; r > 1; p++) if (r % p === 0) { t -= t / p; while (r % p === 0) r /= p; }
    if (t !== n) continue;
    const e = hooks.ops.cyclotomic!(m) as Rat[];
    if (e.length === f.length && e.every((c, i) => rcmp(c, f[i]!) === 0)) return m;
  }
  return undefined;
}
hooks.ops.cyclotomic = (m: number): Rat[] => {
  let c: bigint[] = Array(m + 1).fill(0n); c[0] = -1n; c[m] = 1n;
  for (let d = 1; d < m; d++) if (m % d === 0) { const q = (hooks.ops.cyclotomic!(d) as Rat[]).map(r => r.p), r = c.slice(), out: bigint[] = Array(c.length - q.length + 1).fill(0n); for (let i = out.length - 1; i >= 0; i--) { out[i] = r[i + q.length - 1]!; for (let j = 0; j < q.length; j++) r[i + j]! -= out[i]! * q[j]!; } c = out; }
  return c.map(int);
};
/** Real roots of a polynomial, exact where possible. */
export function realRoots(e: ExprLike, v?: ExprLike): Expr[] { const f = S(e), x = v === undefined ? f.freeSymbols[0]! : S(v), p = polyIn(expand(f), x); if (!p) throw new NotPolynomial(`${f} is not a polynomial`); return polyRoots(p, { implicit: true, x }).roots.filter(([r]) => { const z = evalfC(r, 60); return z && B.isZero(z.im); }).flatMap(([r, m]) => Array<Expr>(m).fill(r)); }
export { simplify, exp, isFunc };
