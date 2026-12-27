/** Fast double precision evaluation (`lambdify`) and numerical quadrature, root finding and summation. */
import * as B from './bigfloat.ts';
import type { BC, BF } from './bigfloat.ts';
import { type Expr, type ExprLike, type Rat, type Sym, dict, S, E, Flt, False, True, dummy, hooks, isFunc, isInt, isRat, isSym, half, none, noo, oo, digitsToBits, add, mul, I, zero, diff } from './core.ts';
import { NotNumeric, raw, special, type Env } from './evalf.ts';

type Fn = (v: number[]) => number;
const lg = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
function gammaD(x: number): number {
  if (Number.isInteger(x)) { if (x <= 0) return NaN; if (x < 171) { let r = 1; for (let i = 2; i < x; i++) r *= i; return r; } }
  if (x < 0.5) return Math.PI / (Math.sin(Math.PI * x) * gammaD(1 - x));
  if (x > 171.7) return Infinity;
  x -= 1; let a = lg[0]!; const t = x + 7.5;
  for (let i = 1; i < 9; i++) a += lg[i]! / (x + i);
  return Math.sqrt(2 * Math.PI) * t ** ((x + 0.5) / 2) * Math.exp(-t) * t ** ((x + 0.5) / 2) * a;
}
const M = Math;
const f1: Record<string, (x: number) => number> = dict<(x: number) => number>({
  sin: M.sin, cos: M.cos, tan: M.tan, cot: x => 1 / M.tan(x), sec: x => 1 / M.cos(x), csc: x => 1 / M.sin(x), asin: M.asin, acos: M.acos, atan: M.atan, acot: x => (x === 0 ? M.PI / 2 : M.atan(1 / x)), asec: x => M.acos(1 / x), acsc: x => M.asin(1 / x),
  sinh: M.sinh, cosh: M.cosh, tanh: M.tanh, coth: x => 1 / M.tanh(x), sech: x => 1 / M.cosh(x), csch: x => 1 / M.sinh(x), asinh: M.asinh, acosh: M.acosh, atanh: M.atanh, acoth: x => M.atanh(1 / x), log: M.log, Abs: M.abs, sign: M.sign, floor: M.floor, ceiling: M.ceil,
  frac: x => x - M.floor(x), gamma: gammaD, factorial: x => gammaD(x + 1), re: x => x, im: () => 0, conjugate: x => x, arg: x => (x >= 0 ? 0 : M.PI),
});
/**
 * Compile an expression to a function of numbers. Non-real intermediate values give NaN.
 * Built from closures: no eval/new Function, so it works under a strict CSP.
 */
export function lambdify(vars: ExprLike | ExprLike[], e: ExprLike): (...v: number[]) => number {
  const vs = (Array.isArray(vars) ? vars : [vars]).map(v => S(v) as Sym), idx = new Map(vs.map((v, i) => [v.key, i])), f = comp(S(e), idx, vs);
  return (...v) => f(v);
}
function comp(e: Expr, idx: Map<string, number>, vs: Sym[]): Fn {
  const go = (x: Expr) => comp(x, idx, vs);
  if (!e.free.size && !(e.kind === 'func' && (e.name === 'Tuple'))) { if (e === oo) return () => Infinity; if (e === noo) return () => -Infinity; if (e === True) return () => 1; if (e === False) return () => 0; const v = isRat(e) ? Number(e.p) / Number(e.q) : e.toNumber(); if (Number.isFinite(v) || e.kind !== 'func') { const w = isRat(e) && !Number.isFinite(v) ? e.toNumber() : v; return () => w; } }
  switch (e.kind) {
    case 'sym': { const i = idx.get(e.key); if (i === undefined) throw new NotNumeric(`${e.name} is not an argument`); return v => v[i]!; }
    case 'add': { const fs = e.args.map(go); return fs.length === 2 ? (([a, b]) => (v: number[]) => a!(v) + b!(v))(fs) : v => { let s = 0; for (const f of fs) s += f(v); return s; }; }
    case 'mul': { const fs = e.args.map(go); return fs.length === 2 ? (([a, b]) => (v: number[]) => a!(v) * b!(v))(fs) : v => { let s = 1; for (const f of fs) s *= f(v); return s; }; }
    case 'pow': {
      if (e.base === E) { const x = go(e.exp); return v => M.exp(x(v)); }
      const b = go(e.base);
      if (e.exp === half) return v => M.sqrt(b(v));
      if (e.exp === none) return v => 1 / b(v);
      const x = go(e.exp); return v => b(v) ** x(v);
    }
    case 'func': {
      const g = f1[e.name];
      if (g && e.args.length === 1) { const a = go(e.args[0]!); return v => g(a(v)); }
      if (e.name === 'Piecewise') { const ps = e.args.map(p => [go(p.args[0]!), go(p.args[1]!)] as const); return v => { for (const [x, c] of ps) if (c(v)) return x(v); return NaN; }; }
      const as = isFunc(e, 'Integral') || special.has(e.name) ? [] : e.args.map(go), [a, b] = as as [Fn, Fn];
      switch (e.name) {
        case 'Eq': return v => +(a(v) === b(v)); case 'Ne': return v => +(a(v) !== b(v));
        case 'Lt': return v => +(a(v) < b(v)); case 'Le': return v => +(a(v) <= b(v)); case 'Gt': return v => +(a(v) > b(v)); case 'Ge': return v => +(a(v) >= b(v));
        case 'And': return v => +as.every(f => f(v)); case 'Or': return v => +as.some(f => f(v)); case 'Not': return v => +!a(v);
        case 'Max': return v => M.max(...as.map(f => f(v))); case 'Min': return v => M.min(...as.map(f => f(v)));
        case 'Mod': return v => { const x = a(v), y = b(v); return x - y * M.floor(x / y); };
        case 'atan2': return v => M.atan2(a(v), b(v));
        case 'Heaviside': return v => { const x = a(v); return x > 0 ? 1 : x < 0 ? 0 : b ? b(v) : 0.5; };
      }
      // everything else goes through the arbitrary precision evaluator
      return v => { try { const env = new Map(vs.map((s, i) => [s.key, B.C(B.fromNumber(v[i]!))] as const)), z = raw(e, 70, env); return B.isZero(z.im) || B.mag(z.im) < B.mag(z.re) - 50 ? B.toNumber(z.re) : NaN; } catch { return NaN; } };
    }
  }
  throw new NotNumeric(e.kind);
}

// ---- quadrature ------------------------------------------------------------------
/** Double-exponential rule for a double valued function; returns value and error estimate. */
export function quadD(f: (x: number) => number, a: number, b: number): [number, number] {
  if (a === b) return [0, 0];
  if (a > b) { const [v, e] = quadD(f, b, a); return [-v, e]; }
  let g: (t: number) => number, T: number;
  const safe = (x: number, w: number) => { if (w === 0) return 0; const y = f(x); return Number.isFinite(y) ? y * w : y !== y ? NaN : 0; };
  if (Number.isFinite(a) && Number.isFinite(b)) {
    const h = (b - a) / 2, c = (a + b) / 2;
    g = t => { const u = (M.PI / 2) * M.sinh(t), q = 1 / (M.exp(M.abs(u)) * M.cosh(u)), w = (h * (M.PI / 2) * M.cosh(t)) / M.cosh(u) ** 2; const x = t > 0 ? b - h * q : t < 0 ? a + h * q : c; return x <= a || x >= b ? 0 : safe(x, w); };
    T = 4.2;
  } else if (Number.isFinite(a) || Number.isFinite(b)) {
    const s = Number.isFinite(a) ? 1 : -1, o = s > 0 ? a : b;
    g = t => { const x = M.exp((M.PI / 2) * M.sinh(t)); return Number.isFinite(x) && x > 0 ? safe(o + s * x, x * (M.PI / 2) * M.cosh(t)) : 0; }; T = 5;
  } else { g = t => { const x = M.sinh((M.PI / 2) * M.sinh(t)); return Number.isFinite(x) ? safe(x, M.cosh((M.PI / 2) * M.sinh(t)) * (M.PI / 2) * M.cosh(t)) : 0; }; T = 5; }
  let h = 0.5, s = g(0);
  for (let t = h; t <= T; t += h) s += g(t) + g(-t);
  let v = s * h, err = Infinity;
  for (let k = 0; k < 7; k++) { h /= 2; for (let t = h; t <= T; t += 2 * h) s += g(t) + g(-t); const n = s * h; err = M.abs(n - v); v = n; if (err <= 1e-13 * (1 + M.abs(v)) && k > 1) break; if (v !== v) break; }
  return [v, err];
}
/** Integrate with subdivision, tolerating kinks between grid points. */
export function quadSplit(f: (x: number) => number, a: number, b: number, pts: number[] = []): [number, number] {
  const ps = [a, ...pts.filter(p => p > a && p < b).sort((x, y) => x - y), b];
  let v = 0, e = 0;
  const rec = (l: number, r: number, d: number) => { const [x, er] = quadD(f, l, r); if (er > 1e-9 * (1 + M.abs(x)) && d > 0 && Number.isFinite(l) && Number.isFinite(r)) { const m = (l + r) / 2; rec(l, m, d - 1); rec(m, r, d - 1); } else { v += x; e += er; } };
  for (let i = 0; i + 1 < ps.length; i++) { const l = ps[i]!, r = ps[i + 1]!; if (!Number.isFinite(l) && !Number.isFinite(r)) { rec(l, 0, 0); rec(0, r, 0); } else rec(l, r, 9); }
  return [v, e];
}
/** Arbitrary precision tanh-sinh quadrature for complex valued integrands. */
export function quadB(f: (x: BF, p: number) => BC, a: BF | number, b: BF | number, p: number): BC {
  const w = p + 30, hp = B.ldexp(B.pi(w), -1), inf = (x: BF | number): x is number => typeof x === 'number';
  const node = (t: BF): [BF, BF] | undefined => {
    const e = B.exp(t, w), ei = B.div(B.ONE, e, w), sh = B.mul(hp, B.ldexp(B.sub(e, ei, w), -1), w), ch = B.mul(hp, B.ldexp(B.add(e, ei, w), -1), w);
    if (inf(a) && inf(b)) { const x = B.exp(sh, w), xi = B.div(B.ONE, x, w); return [B.ldexp(B.sub(x, xi, w), -1), B.mul(ch, B.ldexp(B.add(x, xi, w), -1), w)]; }
    if (inf(a) || inf(b)) { if (B.mag(sh) > 24) return undefined; const x = B.exp(sh, w), s = inf(b) ? 1 : -1, o = (inf(b) ? a : b) as BF; return [s > 0 ? B.add(o, x, 2 * w) : B.sub(o, x, 2 * w), B.mul(ch, x, w)]; }
    const h = B.ldexp(B.sub(b, a, w), -1), q = B.exp(B.ldexp(B.fabs(sh), 1), w), d = B.div(B.fromInt(2), B.add(q, B.ONE, w), w), off = B.mul(h, d, w); // distance to the nearer end
    if (B.mag(off) < -2 * w) return undefined;
    return [B.sgn(t) >= 0 ? B.sub(b, off, 3 * w) : B.add(a, off, 3 * w), B.mul(B.mul(h, ch, w), B.mul(d, B.sub(B.fromInt(2), d, w), w), w)];
  };
  const at = (t: BF): BC => { const n = node(t); if (!n || B.isZero(n[1])) return B.C0; let v: BC; try { v = f(n[0], w); } catch (e) { if (e instanceof RangeError) return B.C0; throw e; } return B.cmul(v, B.C(n[1]), w); };
  const T = M.asinh((w * 0.7 + 20) / M.PI * 1.3) + 0.6;
  let k = 1, s = at(B.ZERO);
  const sweep = (step: number, from: number, exp: number) => { for (const g of [1, -1]) { let small = 0; for (let i = from; i * 2 ** exp <= T; i += step) { const v = at({ m: BigInt(g * i), e: exp }); s = B.cadd(s, v, w); if (B.cmag(v) < B.cmag(s) - w) { if (++small > 4) break; } else small = 0; } } };
  sweep(1, 1, -k);
  let v = B.cldexp(s, -k);
  for (; k < 14; ) { k++; sweep(2, 1, -k); const n = B.cldexp(s, -k), d = B.cmag(B.csub(n, v, w)); v = n; if (d < B.cmag(v) - p / 2 - 4 && k > 3) { if (d < B.cmag(v) - p + 4) break; } if (k > 11) throw new NotNumeric('quadrature did not converge'); if (B.cisZero(v) && k > 5) break; }
  return v;
}
special.set('Integral', (e, p) => {
  const lims = e.args.slice(1), l = lims[lims.length - 1]!;
  if (l.args.length !== 3) throw new NotNumeric('indefinite integral');
  const f = lims.length > 1 ? new (e.constructor as any)('Integral', e.args.slice(0, -1)) as Expr : e.args[0]!;
  const [x, lo, hi] = l.args as [Expr, Expr, Expr], pt = (a: Expr): BF | number => (a === oo ? 1 : a === noo ? -1 : raw(a, p + 60).re);
  let a = pt(lo), b = pt(hi), sg = false;
  if (lo === oo || hi === noo) { [a, b] = [b, a]; sg = true; }
  const cuts = (hooks.ops.kinks?.(f, x) as Expr[] | undefined ?? []).map(c => raw(c, p + 60).re).filter(c => (typeof a === 'number' || B.cmp(c, a) > 0) && (typeof b === 'number' || B.cmp(c, b) < 0)).sort(B.cmp);
  const ps: (BF | number)[] = [a, ...cuts, b];
  let s = B.C0;
  for (let i = 0; i + 1 < ps.length; i++) s = B.cadd(s, quadB((t, w) => raw(f, w, new Map([[x.key, B.C(t)]])), ps[i]!, ps[i + 1]!, p), p + 10);
  return sg ? B.cneg(s) : s;
});

// ---- summation ---------------------------------------------------------------------
/** Sum f(k) for k >= a: direct summation with Levin/Richardson style acceleration by Euler-Maclaurin tails. */
special.set('Sum', (e, p) => {
  const l = e.args[1]!, [k, a, b] = l.args as [Expr, Expr, Expr], f = e.args[0]!;
  if (!isInt(a)) throw new NotNumeric('sum bounds');
  const term = (n: bigint, w: number) => raw(f, w, new Map([[k.key, B.cint(n)]]));
  const w = p + 40;
  if (isInt(b)) { if (b.p - a.p > 100000n) throw new NotNumeric('too many terms'); let s = B.C0; for (let n = a.p; n <= b.p; n++) s = B.cadd(s, term(n, w), w); return s; }
  if (b !== oo) throw new NotNumeric('sum bounds');
  // geometric convergence: sum directly
  const m = (n: bigint) => B.cmag(term(n, 60)), r = Math.min(m(a.p + 40n) - m(a.p + 80n), m(a.p + 41n) - m(a.p + 81n));
  if (r > 4 || r !== r) { let s = B.C0; for (let n = a.p, small = 0; n < a.p + 200000n; n++) { const t = term(n, w); s = B.cadd(s, t, w); if (B.cmag(t) < B.cmag(s) - w) { if (++small > 5) return s; } else small = 0; } throw new NotNumeric('slow convergence'); }
  // alternating series: Cohen-Villegas-Zagier acceleration
  const sg = [10n, 11n, 12n, 13n].map(i => term(a.p + i, 60)); 
  if (sg.every(B.creal) && B.sgn(sg[0]!.re) * B.sgn(sg[1]!.re) < 0 && B.sgn(sg[1]!.re) * B.sgn(sg[2]!.re) < 0 && B.sgn(sg[2]!.re) * B.sgn(sg[3]!.re) < 0) {
    if (m(a.p + 1000n) > m(a.p + 10n) - 2) throw new NotNumeric('divergent');
    const n = Math.ceil(w * 0.4), W = w + 2 * n, sq = B.sqrt(B.fromInt(8), W), d0 = B.cpowi(B.C(B.add(B.fromInt(3), sq, W)), BigInt(n), W).re, d = B.ldexp(B.add(d0, B.div(B.ONE, d0, W), W), -1);
    let bb = B.neg(B.ONE), c = B.neg(d), s = B.C0;
    for (let j = 0; j < n; j++) { c = B.sub(bb, c, W); const t = term(a.p + BigInt(j), W); s = B.cadd(s, B.cmul(B.C(j % 2 ? B.neg(c) : c), t, W), W); bb = B.div(B.mul(bb, B.fromInt(BigInt(j + n) * BigInt(j - n)), W), B.mul({ m: BigInt(2 * j + 1), e: -1 }, B.fromInt(j + 1), W), W); }
    return B.cdiv(s, B.C(d), p + 10);
  }
  // Euler-Maclaurin: explicit part, integral tail and derivative corrections
  const N0 = a.p + BigInt(Math.ceil(w * 0.35) + 10); let s = B.C0;
  if (!(m(a.p + 4000n) < m(a.p + 1000n) - 2)) throw new NotNumeric('divergent or too slowly convergent');
  for (let n = a.p; n < N0; n++) s = B.cadd(s, term(n, w), w);
  const x = dummy('x'), g = f.subs(k, x), env = new Map([[x.key, B.cint(N0)]]);
  s = B.cadd(s, B.cldexp(raw(g, w, env), -1), w);
  s = B.cadd(s, quadB((t, q) => raw(g, q, new Map([[x.key, B.C(t)]])), B.fromInt(N0), 1, p + 10), w);
  let d: Expr = diff(g, x), fct = 2n;
  for (let j = 1; j < 60; j++) { const [bp, bq] = B.bernoulli2(j), t = B.cmul(raw(d, w, env), B.C(B.fromRat(bp, bq * fct, w)), w); s = B.csub(s, t, w); if (B.cisZero(t) || B.cmag(t) < B.cmag(s) - p - 4) return s; d = diff(diff(d, x), x); fct *= BigInt((2 * j + 1) * (2 * j + 2)); if (size(d) > 3000) break; }
  throw new NotNumeric('Euler-Maclaurin did not converge');
});
const size = (e: Expr): number => 1 + e.args.reduce((s, a) => s + size(a), 0);
special.set('Product', (e, p) => { const [k, a, b] = e.args[1]!.args as [Expr, Expr, Expr]; if (!isInt(a)) throw new NotNumeric('product bounds'); if (isInt(b)) { let r = B.C1; for (let n = a.p; n <= b.p; n++) r = B.cmul(r, raw(e.args[0]!, p + 20, new Map([[k.key, B.cint(n)]])), p + 20); return r; } const s = hooks.ops.logSum!(e) as Expr; return B.cexp(special.get('Sum')!(s, p + 20), p); });

// ---- root finding -------------------------------------------------------------------
/** Numerical solution of f(x) = 0 near x0 (or in a bracketing interval) with Newton/secant refinement. */
export function nsolve(f0: ExprLike, v0: ExprLike, x0: ExprLike | [ExprLike, ExprLike], digits = 15): Expr {
  let f = S(f0); const x = S(v0);
  if (isFunc(f, 'Eq')) f = f.args[0]!.sub(f.args[1]!);
  if (!isSym(x)) throw new TypeError('nsolve needs a symbol');
  const p = digitsToBits(digits) + 20, ev = (z: BC, w: number): BC => raw(f, w, new Map([[x.key, z]])) as BC;
  let a: BC, b: BC;
  if (Array.isArray(x0)) {
    let l = raw(S(x0[0]), p).re, r = raw(S(x0[1]), p).re, fl = ev(B.C(l), p).re;
    if (B.sgn(fl) * B.sgn(ev(B.C(r), p).re) > 0) throw new RangeError('no sign change in the bracket');
    for (let i = 0; i < 60; i++) { const m = B.ldexp(B.add(l, r, p), -1), fm = ev(B.C(m), p).re; if (B.isZero(fm)) { l = r = m; break; } if (B.sgn(fm) === B.sgn(fl)) { l = m; fl = fm; } else r = m; }
    a = B.C(l); b = B.C(r);
    if (B.cmp(l, r) === 0) return mkf(a, digits);
  } else { a = raw(S(x0), p); b = B.cadd(a, B.C(B.fromNumber(0.0078125)), p); }
  const d = tryDiff(f, x);
  let z = a, prev = b, ok = false;
  for (let i = 0; i < 200; i++) {
    const w = p + 20, y = ev(z, w);
    if (B.cisZero(y)) { ok = true; break; }
    let s: BC;
    const dv = d && raw(d, w, new Map([[x.key, z]]));
    if (dv && !B.cisZero(dv)) s = B.cdiv(y, dv, w); else { const y1 = ev(prev, w), q = B.csub(y1, y, w); if (B.cisZero(q)) { z = B.cadd(z, B.C(B.fromNumber(0.1)), w); continue; } s = B.cdiv(B.cmul(y, B.csub(prev, z, w), w), q, w); }
    prev = z; z = B.csub(z, s, w);
    if (B.cisZero(z) ? B.cmag(s) < -p + 10 : B.cmag(s) < B.cmag(z) - p + 12) { ok = true; break; }
  }
  if (!ok || B.cmag(ev(z, p + 40)) > -p / 3) throw new RangeError('nsolve did not converge; try another starting point');
  return mkf(z, digits);
}
const tryDiff = (f: Expr, x: Sym) => { try { const d = diff(f, x); return d.free.size > 1 || d.has('Derivative') || d.has('Subs') || d.has('DiracDelta') ? undefined : d; } catch { return undefined; } };
const mkf = (z: BC, d: number): Expr => { const c = B.cmag(z) - digitsToBits(d) - 5; return add(B.isZero(z.re) || B.mag(z.re) < c ? zero : new Flt(z.re, d), B.isZero(z.im) || B.mag(z.im) < c ? zero : mul(new Flt(z.im, d), I)); };
hooks.ops.mkFloat = (v: BF, d: number) => new Flt(v, d);
hooks.ops.dummyX = () => dummy('x');
export type { Rat, Env };
