/** Symbolic sums and products: Faulhaber, geometric, Gosper, polygamma and hypergeometric methods. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, type Sym, S, E, EulerGamma, Func, I, True, add, addTerms, babs, cbrt, coeffMul, compareNum, diff, div, dummy, exp, expand, func, freeOf, half, has, hooks, int, inv, is, isAdd, isFunc, isInfinite, isInt, isMul, isNeg, isNonneg, isNumeric, isPos, isPow, isRat, isSym, mul, mulFactors, nan, neg, none, noo, one, oo, pi, pow, preorder, radd, rat, rcmp, rsub, same, sqrt, sub, subs, transform, tuple, two, zero, zoo,
} from './core.ts';
import { evalfC, NotNumeric } from './evalf.ts';
import { Abs, And, Gt, Le, Lt, Ne, atanh, atan, asin, asinh, bernoulliPoly, binom, cos, cot, factorial, gamma, harmonic, log, polygamma, polylog, sin, zeta, fact, besselj, besseli } from './functions.ts';
import { type UP, NotPolynomial, asFrac, cancel, cnorm, factor, partials, polyIn, uExpr, uFactor, uMul, uResultant, uTrim } from './polys.ts';
import { polyRoots } from './roots.ts';
import { solveLinear } from './linalg.ts';
import { gammasimp, powsimp, simplify, toExp, toSinCos, countOps } from './simplify.ts';
import { LimitError, NoSeries, limit } from './series.ts';
import { integrate } from './integrate.ts';

type Maybe = Expr | undefined;
const X = <T>(f: () => T): T | undefined => { try { return f(); } catch (e) { if (e instanceof NoSeries || e instanceof NotPolynomial || e instanceof RangeError || e instanceof NotNumeric || e instanceof LimitError) return undefined; throw e; } };
const ex = (e: Expr) => expand(e, { log: false, powerBase: false });
const split = (t: Expr, k: Sym): [Expr, Expr] => { const c: Expr[] = [], r: Expr[] = []; for (const g of mulFactors(t)) (freeOf(g, k) ? c : r).push(g); return [mul(...c), mul(...r)]; };
const at = (e: Expr, k: Sym, v: Expr): Expr => { const r = isInfinite(v) ? limit(e, k, v) : subs(e, k, v); if (has(r, 'Limit')) throw new NoSeries('limit'); return r; };

/** Write f = R(k) * z^k * (rest) with exponentials in k collected. */
function geometric(f: Expr, k: Sym): { z: Expr; rest: Expr } | undefined {
  const z: Expr[] = [], rest: Expr[] = [];
  for (const g of mulFactors(powsimpK(f, k))) {
    if (isPow(g) && freeOf(g.base, k) && !freeOf(g.exp, k)) { const p = polyIn(g.exp, k); if (p?.length !== 2) { rest.push(g); continue; } z.push(pow(g.base, p[1]!)); rest.push(pow(g.base, p[0]!)); } else rest.push(g);
  }
  return z.length ? { z: mul(...z), rest: mul(...rest) } : undefined;
}
const powsimpK = (f: Expr, k: Sym) => transform(f, p => (isPow(p) && isMul(p.base) && !freeOf(p.exp, k) ? mul(...p.base.args.map(b => pow(b, p.exp))) : p));

// ---- indefinite summation: antidifference T with T(k+1) - T(k) = f(k) --------------------
function antidifference(f: Expr, k: Sym): Maybe {
  if (freeOf(f, k)) return mul(f, k);
  const p = polyIn(f, k);
  if (p) return add(...p.map((c, n) => mul(c, rat(1, n + 1), bernoulliPoly(n + 1, k))));
  const g = geometric(f, k);
  if (g) { const q = polyIn(g.rest, k); if (q) { if (g.z === one) return antidifference(g.rest, k); const r = polyGeo(q, g.z); return r && mul(uExpr(r, k), pow(g.z, k)); } }
  if ((isFunc(f, 'cos') || isFunc(f, 'sin'))) { const l = polyIn(f.args[0]!, k); if (l?.length === 2) { const t = l[1]!, s = mul(two, sin(div(t, two))), u = add(mul(t, sub(k, half)), l[0]!); return s === zero ? undefined : f.name === 'cos' ? div(sin(u), s) : neg(div(cos(u), s)); } }
  return gosper(f, k);
}
/** Solve z q(k+1) - q(k) = p(k) for a polynomial q. */
function polyGeo(p: UP, z: Expr): UP | undefined {
  const n = p.length, q: UP = Array(n).fill(zero), d = sub(z, one);
  for (let i = n - 1; i >= 0; i--) { let s = p[i]!; for (let j = i + 1; j < n; j++) s = sub(s, mul(z, q[j]!, int(binom(BigInt(j), BigInt(i))))); q[i] = isNumeric(d) ? cancel(div(s, d)) : div(s, d); }
  return q.map(c => X(() => factor(c)) ?? c);
}
/** Term ratio f(k+1)/f(k) as polynomials when f is hypergeometric. */
function ratio(f: Expr, k: Sym): [UP, UP] | undefined {
  const r = X(() => gammaRatio(f, k)); if (!r || [...preorder(r)].some(p => p.kind === 'func' && !freeOf(p, k)) || [...preorder(r)].some(p => isPow(p) && !freeOf(p.exp, k))) return undefined;
  const [n, d] = asFrac(r), a = polyIn(n, k), b = polyIn(d, k); return a && b ? [a, b] : undefined;
}
function gammaRatio(f: Expr, k: Sym): Expr {
  const g = powsimpK(f, k), out: Expr[] = [], gm = (x: Expr, e: Expr) => { // Gamma(x(k+1))/Gamma(x(k))
    const p = polyIn(x, k); if (!p || p.length > 2) throw new NotPolynomial('gamma argument'); const s = p[1] ?? zero; if (!isInt(s)) throw new NotPolynomial('gamma step');
    if (babs(s.p) > 40n) throw new NotPolynomial('gamma step');
    let r: Expr = one; for (let i = 0n; i < s.p; i++) r = mul(r, add(x, int(i))); for (let i = 1n; i <= -s.p; i++) r = div(r, sub(x, int(i))); out.push(pow(r, e)); };
  for (const h of mulFactors(g)) {
    const [b, e] = isPow(h) ? [h.base, h.exp] : [h, one];
    if (!freeOf(e, k)) { const d = ex(sub(subs(e, k, add(k, one)), e)); if (!freeOf(d, k) || !freeOf(b, k)) throw new NotPolynomial('exponent'); out.push(pow(b, d)); continue; }
    if (b.kind === 'func' && !freeOf(b, k)) {
      const [x, y] = b.args as [Expr, Expr];
      switch (b.name) {
        case 'factorial': gm(add(x, one), e); continue;
        case 'gamma': gm(x, e); continue;
        case 'binomial': gm(add(x, one), e); gm(add(y, one), neg(e)); gm(add(x, neg(y), one), neg(e)); continue;
        case 'RisingFactorial': gm(add(x, y), e); gm(x, neg(e)); continue;
        case 'FallingFactorial': gm(add(x, one), e); gm(add(x, neg(y), one), neg(e)); continue;
        case 'catalan': gm(add(mul(two, x), one), e); gm(add(x, one), neg(e)); gm(add(x, two), neg(e)); continue;
      }
      throw new NotPolynomial('not hypergeometric');
    }
    out.push(pow(div(subs(b, k, add(k, one)), b), e));
  }
  return cancel(mul(...out));
}
const shiftP = (p: UP, h: Expr): UP => { const x = dummy('x'); return polyIn(ex(subs(uExpr(p, x), x, add(x, h))), x)!; };
function gosper(f: Expr, k: Sym): Maybe {
  const r = ratio(f, k); if (!r) return undefined;
  let [q, d] = r, p: UP = [one];
  // dispersion via the resultant of q(k) and d(k+h)
  if (q.length > 1 && d.length > 1) {
    const h = dummy('h'), res = X(() => uResultant(q, shiftP(d, h))), rp = res && polyIn(asFrac(res)[0], h), js = rp ? polyRoots(rp).roots.map(z => z[0]).filter(z => isInt(z) && z.p >= 0n) as Rat[] : [];
    for (const j of js.sort(rcmp)) {
      const g = X(() => gcdU(q, shiftP(d, j))); if (!g || g.length <= 1) continue;
      q = divU(q, g); d = divU(d, shiftP(g, rat(-j.p)));
      for (let i = 1n; i <= j.p; i++) p = uMul(p, shiftP(g, int(-i)));
    }
  }
  // p(k) = q(k) s(k+1) - d(k-1) s(k)
  const d1 = shiftP(d, none), sum = uTrimAdd(q, d1, 1), dif = uTrimAdd(q, d1, -1), dp = p.length - 1, a = dif.length - 1, b = sum.length - 1;
  let N: number;
  if (a >= b) N = dp - a; else { const cand = [dp - b + 1], lc = cancel(div(mul(int(-2), dif[b - 1] ?? zero), sum[b]!)); if (isInt(lc) && lc.p >= 0n) cand.push(Number(lc.p)); N = Math.max(...cand); }
  if (N < 0 || N > 30) return undefined;
  const cols = Array.from({ length: N + 1 }, (_, i) => { const m: UP = [...Array(i).fill(zero), one]; return uTrimAdd(uMul(q, shiftP(m, one)), uMul(d1, m), -1); }), M = Math.max(p.length, ...cols.map(c => c.length));
  const s = solveLinear(Array.from({ length: M }, (_, i) => cols.map(c => c[i] ?? zero)), Array.from({ length: M }, (_, i) => p[i] ?? zero)); if (!s) return undefined;
  return mul(cancel(div(mul(uExpr(d1, k), uExpr(s, k)), uExpr(p, k))), f);
}
const uTrimAdd = (a: UP, b: UP, s: number): UP => uTrim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => cnorm(add(a[i] ?? zero, mul(int(s), b[i] ?? zero)))));
function gcdU(a: UP, b: UP): UP { const x = dummy('x'); const g = hooks.ops.gcdExpr!(uExpr(a, x), uExpr(b, x)) as Expr; return polyIn(g, x)!; }
function divU(a: UP, b: UP): UP { const x = dummy('x'); return polyIn(cancel(div(uExpr(a, x), uExpr(b, x))), x)!; }

// ---- rational summands ---------------------------------------------------------------------
/** Integer poles k0 >= a of the summand. */
function integerPoles(f: Expr, k: Sym, a: Expr, b: Expr): bigint[] {
  const out: bigint[] = [], [, d] = X(() => tuple(...asFrac(f)))?.args ?? [], p = d && polyIn(d, k); if (!p || !p.every(isNumeric)) return out;
  for (const [z] of polyRoots(p).roots) if (isInt(z) && (compareNum(z, a) ?? -1) >= 0 && (compareNum(z, b) ?? -1) <= 0 && subs(f, k, z) !== zero && hasPole(f, k, z)) out.push(z.p);
  return out.sort((x, y) => (x < y ? -1 : 1));
}
const hasPole = (f: Expr, k: Sym, z: Expr): boolean => { const v = subs(f, k, z); return v === zoo || v === nan || has(v, zoo); };
function rational(f: Expr, k: Sym, a: Expr, b: Expr): Maybe {
  const [n, d] = asFrac(f), p = polyIn(n, k), q = polyIn(d, k); if (!p || !q || q.length < 2) return undefined;
  const [poly, ps] = partials(p, q, k), out: Expr[] = [];
  if (poly.length && b === oo) return infinite(poly[poly.length - 1]!);
  if (poly.length) { const t = antidifference(uExpr(poly, k), k)!; out.push(sub(at(t, k, add(b, one)), at(t, k, a))); }
  const terms: [Expr, Expr, number][] = []; // coefficient, shift, power
  for (const [num, fac, m] of ps) {
    if (fac.length === 2) terms.push([div(num[0]!, pow(fac[1]!, int(m))), cancel(div(fac[0]!, fac[1]!)), m]);
    else { if (m > 1) return undefined; const r = polyRoots(fac); if (!r.complete || fac.length > 5) return undefined; const df = fac.map((c, i) => mul(int(i), c)).slice(1); for (const [z] of r.roots) terms.push([cancel(div(uExpr(num, z), uExpr(df, z))), neg(z), 1]); }
  }
  for (const m of new Set(terms.map(t => t[2]))) {
    const ts = terms.filter(t => t[2] === m);
    if (m === 1) {
      const tot = simplify(add(...ts.map(t => t[0])));
      if (b === oo) { if (tot !== zero) return infinite(tot); out.push(...shiftClasses(ts, a, -1)); }
      else { const s0 = ts.length === 1 && ts[0]![1] === zero && a === one; if (s0) out.push(mul(ts[0]![0], harmonic(b))); else if (ts.every(t => isInt(add(t[1], a)) && (add(t[1], a) as Rat).p > 0n) && tot !== zero) { for (const [c, s] of ts) { const j = (radd(s as Rat, a as Rat)).p; out.push(mul(c, sub(shiftH(b, s as Rat), int1H(j - 1n)))); } } else out.push(...shiftClasses(ts, add(b, one), 1), ...shiftClasses(ts, a, -1)); }
    } else for (const [c, s] of ts) {
      const u = add(a, s), v = b === oo ? zero : zeta(int(m), add(b, s, one));
      if (b !== oo && u === one) { out.push(mul(c, harmonic(add(b, s), int(m)))); continue; }
      out.push(mul(c, sub(zeta(int(m), u), v)));
    }
  }
  return add(...out);
}
const int1H = (n: bigint): Expr => harmonic(int(n));
/** H(b + s) written through H(b) when s is a small integer. */
const shiftH = (b: Expr, s: Rat): Expr => { let r = harmonic(b); for (let i = 1n; i <= s.p && i < 40n; i++) r = add(r, inv(add(b, int(i)))); for (let i = 0n; i > s.p && i > -40n; i--) r = sub(r, inv(add(b, int(i)))); return babs(s.p) < 40n ? r : harmonic(add(b, s)); };
/** sign * sum c_i psi(x + s_i), telescoping classes whose shifts differ by integers. */
function shiftClasses(ts: [Expr, Expr, number][], x: Expr, sign: number): Expr[] {
  const cl: [Expr, Expr][][] = [], out: Expr[] = [];
  for (const [c, s] of ts) { const h = cl.find(g => isInt(cancel(sub(g[0]![1], s)))); if (h) h.push([c, s]); else cl.push([[c, s]]); }
  const psi: [Expr, Expr][] = [];
  for (const g of cl) {
    const mn = g.reduce((m, t) => ((cancel(sub(t[1], m)) as Rat).p < 0n ? t[1] : m), g[0]![1]);
    for (const [c, s] of g) { const n = (cancel(sub(s, mn)) as Rat).p; if (n > 400n) throw new RangeError('shift too large'); for (let i = 0n; i < n; i++) out.push(mul(int(sign), c, inv(add(x, mn, int(i))))); }
    const tot = simplify(add(...g.map(t => t[0]))); if (tot !== zero) psi.push([mul(int(sign), tot), cancel(add(x, mn))]);
  }
  // reflection: psi(1-z) - psi(z) = pi cot(pi z)
  while (psi.length) {
    const [c, z] = psi.shift()!, j = psi.findIndex(([d, w]) => simplify(add(c, d)) === zero && isInt(cancel(add(z, w))));
    if (j < 0) { out.push(mul(c, polygamma(zero, z))); continue; }
    const w = psi.splice(j, 1)[0]![1], n = (cancel(add(z, w)) as Rat).p; // w = n - z: psi(n - z) = psi(1 - z) + sum
    let t: Expr = neg(mul(pi, cot(mul(pi, z)))); for (let i = 1n; i < n; i++) t = sub(t, inv(sub(int(i), z))); for (let i = 0n; i >= n; i--) t = add(t, inv(sub(int(i), z)));
    out.push(mul(c, t));
  }
  return out;
}
const infinite = (c: Expr): Maybe => (isPos(c) ? oo : isNeg(c) ? noo : undefined);

// ---- infinite hypergeometric series ------------------------------------------------------------
/** Closed form of pFq(a; b; z) for elementary cases, with z a positive dummy. */
function pFq(a: Expr[], b: Expr[], z: Sym): Maybe {
  a = a.slice(); b = b.slice();
  for (let i = a.length - 1; i >= 0; i--) { const j = b.findIndex(t => same(t, a[i]!)); if (j >= 0) { a.splice(i, 1); b.splice(j, 1); } }
  const theta = (F: Expr) => mul(z, diff(F, z));
  // a_i = b_j + m: polynomial factor, applied as an operator
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) {
    const m = cancel(sub(a[i]!, b[j]!));
    if (isInt(m) && m.p > 0n && m.p < 12n) { const u = b[j]!, F = pFq(a.filter((_, q) => q !== i), b.filter((_, q) => q !== j), z); if (!F) return undefined; let r = F; for (let t = 0n; t < m.p; t++) r = div(add(theta(r), mul(add(u, int(t)), r)), add(u, int(t))); return simplify(r); }
  }
  const s = sqrt(z), H = (x: Expr) => same(x, half), T = (x: Expr) => same(x, rat(3, 2)), key = `${a.length}F${b.length}`;
  if (key === '0F0') return exp(z);
  if (key === '1F0') return pow(sub(one, z), neg(a[0]!));
  if (key === '0F1') { const c = b[0]!; if (H(c)) return func('cosh', mul(two, s)); if (T(c)) return div(func('sinh', mul(two, s)), mul(two, s)); return mul(gamma(c), pow(s, sub(one, c)), besseli(sub(c, one), mul(two, s))); }
  if (key === '1F1' && isInt(sub(b[0]!, a[0]!)) || key === '2F1' || key === '3F2' || key === '1F2' || key === '2F2') {
    if (key === '2F1') {
      const [p, q] = a as [Expr, Expr], c = b[0]!;
      if ((H(p) && q === one || p === one && H(q)) && T(c)) return div(atanh(s), s);
      if (H(p) && H(q) && T(c)) return div(asin(s), s);
      if (p === one && q === one && T(c)) return div(asin(s), mul(s, sqrt(sub(one, z))));
      if (p === one && q === one && H(c)) return add(inv(sub(one, z)), div(mul(s, asin(s)), pow(sub(one, z), rat(3, 2))));
      if (p === one && q === one && c === two) return neg(div(log(sub(one, z)), z));
    }
    // b_j = a_i + m: lower the parameter through an integral, t^(-u) int t^(u-1) F dt
    for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) {
      const m = cancel(sub(b[j]!, a[i]!));
      if (isInt(m) && m.p === 1n && isPos(a[i]!)) { const u = a[i]!, F = pFq(a.filter((_, q) => q !== i), b.filter((_, q) => q !== j), z); if (!F) return undefined; const G = integrate(mul(pow(z, sub(u, one)), F), z); if (has(G, 'Integral')) return undefined; const g0 = limit(G, z, zero); if (has(g0, 'Limit') || isInfinite(g0)) return undefined; return simplify(mul(u, pow(z, neg(u)), sub(G, g0))); }
      if (isInt(m) && m.p > 1n && m.p < 8n) { // partial fraction in one step
        const u = a[i]!, n = Number(m.p), rest = [a.filter((_, q) => q !== i), b.filter((_, q) => q !== j)] as const; let r: Expr = zero, C: Expr = one; for (let t = 0; t < n; t++) C = mul(C, add(u, int(t)));
        for (let t = 0; t < n; t++) { let w: Expr = one; for (let v = 0; v < n; v++) if (v !== t) w = mul(w, int(v - t)); const ut = add(u, int(t)), F = pFq([...rest[0], ut], [...rest[1], add(ut, one)], z); if (!F) return undefined; r = add(r, div(mul(C, F), mul(w, ut))); }
        return simplify(r);
      }
    }
  }
  return undefined;
}
function hypergeometric(f0: Expr, k: Sym, a: Expr): Maybe {
  let f = subs(f0, k, add(k, a)), skip: Expr = zero;
  if (!isInt(a)) return undefined;
  // move the start past vanishing leading terms
  let t0 = subs(f, k, zero); for (let i = 0; t0 === zero && i < 20; i++) { f = subs(f, k, add(k, one)); t0 = subs(f, k, zero); }
  if (t0 === zero || t0 === zoo || t0 === nan || has(t0, zoo)) return undefined;
  const r = ratio(f, k); if (!r) return undefined;
  const [n, d] = r, rn = polyRoots(n), rd = polyRoots(d); if (!rn.complete || !rd.complete) return undefined;
  const as = rn.roots.flatMap(([x, m]) => Array<Expr>(m).fill(neg(x))), bs = rd.roots.flatMap(([x, m]) => Array<Expr>(m).fill(neg(x))), arg = cancel(div(n[n.length - 1]!, d[d.length - 1]!));
  const i = bs.findIndex(b => b === one); if (i >= 0) bs.splice(i, 1); else as.push(one);
  const p = as.length, q = bs.length;
  if (p > q + 1) return undefined; void skip;
  const z = dummy('z', { positive: true });
  if (p === q + 1 && p === 2 && arg === one) { // Gauss
    const [x, y] = as as [Expr, Expr], c = bs[0]!, e = sub(c, add(x, y)); if (isPos(e)) return mul(t0, simplify(div(mul(gamma(c), gamma(e)), mul(gamma(sub(c, x)), gamma(sub(c, y))))));
    if (isNumeric(e) && !isPos(e)) return undefined;
  }
  if (p === q + 1 && isNumeric(arg)) { const m = compareNum(Abs(arg), one); if (m === undefined || m > 0) return undefined; }
  const F = pFq(as, bs, z); if (!F) return undefined;
  let v: Expr;
  if (isNeg(arg) || (!isNumeric(arg) && isNeg2(arg))) { const y = dummy('y', { positive: true }); v = subs(realNeg(subs(F, z, neg(pow(y, two)))), y, sqrt(neg(arg))); v = X(() => simplify(v)) ?? v; }
  else { v = subs(F, z, arg); if (v === nan || has(v, zoo) || isInfinite(v)) { v = limit(F, z, arg, '-'); if (has(v, 'Limit')) return undefined; } v = X(() => simplify(isNumeric(arg) ? v : toRoot(v))) ?? v; }
  const res = mul(t0, v);
  return p === q + 1 && !isNumeric(arg) ? func('Piecewise', tuple(res, Lt(Abs(arg), one)), tuple(new Func('Sum', [f0, tuple(k, a, oo)]), True)) : res;
}
const isNeg2 = (e: Expr) => isMul(e) && isRat(e.args[0]!) && e.args[0].p < 0n;
/** sqrt(x**2) with x a power-series variable may be replaced by x: all forms are even in it. */
const toRoot = (e: Expr): Expr => transform(e, p => (isPow(p) && isRat(p.exp) && p.exp.q === 2n && isPow(p.base) && isInt(p.base.exp) && !(p.base.exp.p & 1n) ? pow(p.base.base, mul(p.base.exp, p.exp)) : p));
const realNeg = (e: Expr): Expr => transform(e, p => p);

// ---- driver ---------------------------------------------------------------------------------------
function sum1(f: Expr, k: Sym, a: Expr, b: Expr): Maybe {
  if (f === zero) return zero;
  const len = cancel(sub(b, a));
  if (isInt(len) && len.p < 0n) return len.p === -1n ? zero : (r => r && neg(r))(sum1(f, k, add(b, one), sub(a, one))); // Karr's convention, as in SymPy
  if (isInt(len) && len.p <= 2000n) { const t: Expr[] = []; for (let i = 0n; i <= len.p; i++) t.push(subs(f, k, add(a, int(i)))); return add(...t); }
  if (freeOf(f, k)) return b === oo || a === noo ? infinite(f) ?? mul(f, oo) : mul(f, add(len, one));
  if (a === noo) { if (b === oo) { const l = sum1(subs(f, k, neg(k)), k, one, oo), r = sum1(f, k, zero, oo); return l && r && (x => (x === nan ? undefined : x))(add(l, r)); } return sum1(subs(f, k, neg(k)), k, neg(b), oo); }
  const bad = integerPoles(f, k, a, b);
  if (bad.length && (b === oo || isNumeric(b))) return zoo;
  const poleLater = !isNumeric(b) && b !== oo ? integerPoles(f, k, a, oo) : [];
  const v = body(f, k, a, b);
  if (v && poleLater.length) return func('Piecewise', tuple(v, Lt(b, int(poleLater[0]!))), tuple(zoo, True)); // the formula is wrong once a pole is reached
  return v;
}
function body(f: Expr, k: Sym, a: Expr, b: Expr): Maybe {
  const [c, g0] = split(f, k); if (c !== one) { const r = sum1(g0, k, a, b); return r && mul(c, r); }
  if (has(f, 'KroneckerDelta')) { const d = mulFactors(f).find(p => isFunc(p, 'KroneckerDelta')) as Func | undefined; if (d) { const l = polyIn(sub(d.args[0]!, d.args[1]!), k); if (l?.length === 2 && isRat(l[1]!) && babs(l[1].p) === 1n) { const p = cancel(neg(div(l[0]!, l[1]))), v = subs(div(f, d), k, p), c1 = And(func('Ge', p, a), b === oo ? True : Le(p, b)); return c1 === True ? v : func('Piecewise', tuple(v, c1), tuple(zero, True)); } } }
  const e = ex(f);
  if (isAdd(e)) {
    if (b !== oo) { const r = e.args.map(t => sum1(t, k, a, b)); if (r.every(t => t && !isInfinite(t))) return add(...(r as Expr[])); }
    else { const w = X(() => infiniteSum(f, k, a)); if (w && !isInfinite(w)) return w; const r = e.args.map(t => sum1(t, k, a, b)); if (r.every(t => t && !isInfinite(t))) return add(...(r as Expr[])); return w; }
  }
  if (b === oo) return X(() => infiniteSum(f, k, a));
  const bs = X(() => binomialSum(f, k, a, b)); if (bs) return bs;
  const isRatl = X(() => { const [, d] = asFrac(f); return polyIn(d, k) !== undefined && d !== one && polyIn(asFrac(f)[0], k) !== undefined; });
  if (isRatl) { const r = X(() => rational(f, k, a, b)); if (r) return r; }
  const g = geometric(f, k), T = X(() => antidifference(f, k));
  if (T) {
    const v = sub(at(T, k, add(b, one)), at(T, k, a)); if (v === nan || has(v, zoo)) return undefined;
    if (g && !isNumeric(g.z) && polyIn(g.rest, k)) return func('Piecewise', tuple(X(() => v)!, Ne(g.z, one)), tuple(sum1(g.rest, k, a, b)!, True));
    return X(() => tidySum(v)) ?? v;
  }
  if (['cos', 'sin'].some(n => has(f, n))) return undefined;
  return undefined;
}
const tidySum = (v: Expr): Expr => { const g = [v, X(() => powsimp(v)), X(() => ex(v)), X(() => gammasimp(v)), X(() => cancel(v))].filter(Boolean) as Expr[]; return g.reduce((a, b) => (countOps(b) < countOps(a) ? b : a)); };
/** sum_k binomial(n,k) x^k k^j over the full range. */
function binomialSum(f: Expr, k: Sym, a: Expr, b: Expr): Maybe {
  const bs = mulFactors(f).filter(p => isFunc(p, 'binomial')) as Func[];
  if (bs.length === 2 && a === zero && bs.every(p => same(p.args[1]!, k)) && mulFactors(f).length === 2 && bs.some(p => same(p.args[0]!, b))) return func('binomial', add(bs[0]!.args[0]!, bs[1]!.args[0]!), b); // Vandermonde
  const sq = mulFactors(f).find(p => isPow(p) && p.exp === two && isFunc(p.base, 'binomial') && same(p.base.args[1]!, k)) as any; if (sq && a === zero && same(sq.base.args[0], b) && mulFactors(f).length === 1) return func('binomial', mul(two, b), b);
  if (bs.length !== 1 || !same(bs[0]!.args[1]!, k)) return undefined;
  const n = bs[0]!.args[0]!, rest = div(f, bs[0]!), g = geometric(rest, k) ?? { z: one as Expr, rest }, p = polyIn(g.rest, k); if (!p || !same(n, b)) return undefined;
  if (isInt(a) && a.p > 0n && a.p < 20n) { let r = binomialSum(f, k, zero, b); if (!r) return undefined; for (let i = 0n; i < a.p; i++) r = sub(r, subs(f, k, int(i))); return r; }
  if (a !== zero) return undefined;
  const x = dummy('x', { positive: true }); let F = pow(add(one, x), n), out: Expr = zero; for (const c of p) { out = add(out, mul(c, subs(F, x, g.z))); F = mul(x, diff(F, x)); }
  return X(() => simplify(out)) ?? out;
}
function infiniteSum(f: Expr, k: Sym, a: Expr): Maybe {
  if (has(f, 'factorial') || has(f, 'gamma')) { const s = X(() => gammasimp(f)); if (s && !['factorial', 'gamma'].some(t => has(s, t)) && countOps(s) <= countOps(f) + 4) f = s; }
  const [n, d] = asFrac(f);
  if (polyIn(n, k) && polyIn(d, k)) return rational(f, k, a, oo);
  const g = geometric(f, k);
  if (g) {
    const [c, r] = split(g.rest, k), z = g.z, m = isNumeric(z) ? compareNum(Abs(z), one) : undefined;
    const wrap = (v: Expr) => { const w = mul(c, v); return isNumeric(z) ? w : func('Piecewise', tuple(w, Lt(Abs(z), one)), tuple(new Func('Sum', [f, tuple(k, a, oo)]), True)); };
    const p = polyIn(r, k);
    if (p) { if (m !== undefined && m >= 0) return isPos(z) ? infinite(mul(c, p[p.length - 1]!)) : undefined; const q = polyGeo(p, z)!, v = neg(mul(uExpr(q.map(t => t), a), pow(z, a))); return wrap(X(() => simplify(v)) ?? v); }
    const q = X(() => tuple(...asFrac(r)))?.args, qn = q && polyIn(q[0]!, k), qd = q && polyIn(q[1]!, k);
    if (qn && qd) {
      if (m !== undefined && m > 0) return isPos(z) ? infinite(c) : undefined;
      const [poly, ps] = partials(qn, qd, k), out: Expr[] = [];
      if (poly.length) { if (m === 0) return undefined; const t = polyGeo(poly, z)!; out.push(neg(mul(uExpr(t, a), pow(z, a)))); }
      for (const [num, fac, e] of ps) { if (fac.length !== 2) return undefined; const v = lerch(z, cancel(add(div(fac[0]!, fac[1]!), a)), e); if (!v) return undefined; out.push(mul(num[0]!, pow(fac[1]!, int(-e)), pow(z, a), v)); }
      const v = add(...out); return wrap(X(() => simplify(v)) ?? v);
    }
  }
  const h = X(() => hypergeometric(f, k, a)); if (h) return h;
  if (['cos', 'sin'].some(n => has(f, n))) {
    const e = expand(toExp(toSinCos(f)), { log: false }), ts = addTerms(e).map(t => sum1(powsimp(t), k, a, oo));
    if (ts.every(t => t && !isInfinite(t))) { const v = add(...(ts as Expr[])), [u] = hooks.ops.reIm!(v); return has(u, 're') ? undefined : X(() => simplify(u)) ?? u; }
    return undefined;
  }
  const T = X(() => gosper(f, k)); if (T) { const v = X(() => sub(at(T, k, oo), at(T, k, a))); if (v && v !== nan) return v; }
  // terms that do not vanish: a positive series diverges
  if (isInt(a) && a.p > 0n && a.p <= 20n) { // start at zero and subtract the leading terms
    const lead: Expr[] = []; for (let i = 0n; i < a.p; i++) lead.push(subs(f, k, int(i)));
    if (lead.every(t => isNumeric(t) || t.free.size) && !lead.some(t => has(t, zoo) || t === nan)) { const s = X(() => hypergeometric(f, k, zero)); if (s && !isInfinite(s) && !has(s, 'Piecewise')) return add(s, neg(add(...lead))); }
  }
  const l = X(() => limit(f, k, oo)); if (l && isPos(l)) return oo; if (l && isNeg(l)) return noo;
  return undefined;
}
/** sum_{k>=0} z^k/(k+c)^m */
function lerch(z: Expr, c: Expr, m: number): Maybe {
  if (isInt(c) && c.p > 0n) { const t: Expr[] = []; for (let j = 1n; j < c.p; j++) t.push(mul(pow(z, int(j)), pow(int(j), int(-m)))); return mul(pow(z, neg(c)), sub(polylog(int(m), z), add(...t))); }
  if (z === none) { // alternating: pairs of polygammas
    const h = div(c, two), g = add(h, half); return m === 1 ? div(sub(polygamma(zero, g), polygamma(zero, h)), two) : mul(pow(two, int(-m)), sub(zeta(int(m), h), zeta(int(m), g)));
  }
  if (isRat(c) && c.q === 2n && c.p > 0n && m === 1) { // sum z^k/(k+1/2) = 2 atanh(sqrt z)/sqrt z
    const s = isNeg(z) ? sqrt(neg(z)) : sqrt(z); let v = mul(two, isNeg(z) ? atan(s) : atanh(s), inv(s)); for (let j = 0n; 2n * j + 1n < c.p; j++) v = div(sub(v, inv(add(int(j), half))), z); return v;
  }
  return undefined;
}
/** Compare a closed form with the numerical sum when both are parameter free. */
function plausible(v: Expr, f: Expr, k: Sym, a: Expr, b: Expr): boolean {
  if (!isNumeric(v) || b !== oo || isInfinite(v) || !isInt(a)) return true;
  if (['factorial', 'binomial', 'gamma', 'harmonic'].some(n => has(f, n))) { // slowly convergent gamma quotients are too expensive to sum
    const t = (i: bigint) => { const z = evalfC(subs(f, k, int(a.p + i)), 30); return z ? B.cmag(z) : 0; }; if (t(20n) - t(40n) < 6) return true;
  }
  const n = evalfC(new Func('Sum', [f, tuple(k, a, b)]), 30), w = evalfC(v, 40); if (!n || !w) return true;
  return B.cmag(B.csub(n, w, 60)) < Math.max(B.cmag(w), 0) - 18;
}
type Lim = readonly [ExprLike, ExprLike, ExprLike] | Expr;
const lim3 = (l: Lim): [Sym, Expr, Expr] => { const [k, a, b] = (Array.isArray(l) ? l.map(S) : (l as Expr).args) as Expr[]; if (!k || !isSym(k) || !a || !b) throw new TypeError('expected limits [k, a, b]'); return [k, a, b]; };
export const Sum = (f: ExprLike, ...l: Lim[]): Expr => new Func('Sum', [S(f), ...l.map(x => tuple(...lim3(x)))]);
/** summation(f, [k, a, b], ...) - unevaluated Sum when no closed form is found. */
export function summation(f0: ExprLike, ...ls: Lim[]): Expr {
  let f = S(f0);
  for (const l of ls) {
    const [k0, a, b] = lim3(l), k = k0.assumptions.integer ? k0 : dummy(k0.name, { integer: true }), g = k === k0 ? f : subs(f, k0, k);
    if (isFunc(f, 'Sum')) { f = new Func('Sum', [...f.args, tuple(k0, a, b)]); continue; }
    const v = X(() => sum1(g, k, a, b));
    f = v && v !== nan && !has(v, nan) && plausible(v, g, k, a, b) ? (isNumeric(v) ? simplify(v) : v) : new Func('Sum', [f, tuple(k0, a, b)]);
    if (k !== k0) f = subs(f, k, k0);
  }
  return f;
}
export const Product = (f: ExprLike, l: Lim): Expr => new Func('Product', [S(f), tuple(...lim3(l))]);
export function product(f0: ExprLike, l: Lim): Expr {
  const f = S(f0), [k, a, b] = lim3(l), fallback = () => new Func('Product', [f, tuple(k, a, b)]);
  const len = cancel(sub(b, a));
  if (isInt(len)) { if (len.p < 0n) return len.p === -1n ? one : inv(product(f, [k, add(b, one), sub(a, one)])); if (len.p < 3000n) { let r: Expr = one; for (let i = 0n; i <= len.p; i++) r = mul(r, subs(f, k, add(a, int(i)))); return r; } }
  if (freeOf(f, k)) return b === oo ? pow(f, oo) : pow(f, add(len, one));
  const go = (g: Expr): Maybe => {
    if (freeOf(g, k)) return pow(g, add(len, one));
    if (isMul(g)) { const r = g.args.map(go); return r.every(Boolean) ? mul(...(r as Expr[])) : undefined; }
    if (isPow(g)) { if (freeOf(g.exp, k)) { const r = go(g.base); return r && pow(r, g.exp); } if (freeOf(g.base, k)) { const s = summation(g.exp, [k, a, b]); return has(s, 'Sum') ? undefined : pow(g.base, s); } }
    const p = polyIn(g, k); if (!p) return undefined;
    const [c, fs] = uFactor(p, k); let r: Expr = pow(c, add(len, one));
    for (const [q, m] of fs) { const z = polyRoots(q); if (!z.complete) return undefined; r = mul(r, pow(q[q.length - 1]!, mul(int(m), add(len, one)))); for (const [w, n] of z.roots) { const t = isInt(w) && isInt(a) && w.p >= a.p ? (isNumeric(b) || b === oo ? zero : undefined) : isInt(sub(a, w)) && a !== w ? div(factorial(cancel(sub(b, w))), factorial(cancel(sub(sub(a, w), one)))) : div(gamma(cancel(sub(add(b, one), w))), gamma(cancel(sub(a, w)))); if (!t) return func('Piecewise', tuple(zero, func('Ge', b, w)), tuple(new Func('Product', [g, tuple(k, a, b)]), True)); r = mul(r, pow(t, int(m * n))); } }
    return r;
  };
  if (b === oo) {
    const [n, d] = asFrac(f), p = polyIn(n, k), q = polyIn(d, k); if (!p || !q) return fallback();
    const rp = polyRoots(p), rq = polyRoots(q); if (!rp.complete || !rq.complete) return fallback();
    if (rp.roots.some(([z]) => isInt(z) && isInt(a) && z.p >= a.p)) return zero;
    const lr = p.length !== q.length ? undefined : cancel(div(p[p.length - 1]!, q[q.length - 1]!)); if (lr === undefined) return p.length > q.length ? oo : zero;
    if (lr !== one) return isPos(lr) ? (isPos(sub(lr, one)) ? oo : zero) : fallback();
    const all = (r: typeof rp) => r.roots.flatMap(([z, m]) => Array<Expr>(m).fill(z)), s = simplify(sub(add(...all(rp)), add(...all(rq))));
    if (s !== zero) return isNeg(s) ? oo : isPos(s) ? zero : fallback();
    const gm = (zs: Expr[]): Expr => { const g = zs.map(z => cancel(sub(a, z))), out: Expr[] = []; while (g.length) { const u = g.shift()!, j = isNumeric(u) && isRat(u) ? -1 : g.findIndex(v => isInt(simplify(add(u, v)))); if (j < 0) { out.push(gamma(u)); continue; } const v = g.splice(j, 1)[0]!, n2 = (simplify(add(u, v)) as Rat).p; let t: Expr = div(pi, sin(mul(pi, u))); for (let i = 1n; i < n2; i++) t = mul(t, sub(int(i), u)); for (let i = 0n; i >= n2; i--) t = div(t, sub(int(i), u)); out.push(t); } return mul(...out); };
    return simplify(div(gm(all(rq)), gm(all(rp))));
  }
  const r = X(() => go(X(() => factor(f)) ?? f)); return r ? X(() => (has(r, 'Piecewise') ? r : gammasimp(r))) ?? r : fallback();
}
hooks.ops.logSum = (e: Func) => new Func('Sum', [log(e.args[0]!), e.args[1]!]);
hooks.ops.summation = summation; hooks.ops.product = product;
/** Does the infinite series converge? undefined when undecided. */
export function isConvergent(f0: ExprLike, l: Lim): boolean | undefined {
  const f = S(f0), [k, a, b] = lim3(l); if (b !== oo) return true;
  const x = dummy('k', { integer: true, positive: true }), g = subs(f, k, x), t = X(() => limit(Abs(g), x, oo)); void a;
  if (t && t !== zero && !has(t, 'Limit')) return false;
  const q = ratio(g, x), r = q && X(() => limit(Abs(div(uExpr(q[0], x), uExpr(q[1], x))), x, oo)); if (r && isNumeric(r)) { const c = compareNum(r, one); if (c !== undefined && c !== 0) return c < 0; }
  if (r === oo) return false;
  const y = dummy('y', { positive: true }), h = X(() => limit(mul(x, sub(div(Abs(g), subs(Abs(g), x, add(x, one))), one)), x, oo)); void y; // Raabe
  if (h && (isNumeric(h) || h === oo)) { const c = compareNum(h, one); if (c !== undefined && c > 0) return true; if (c !== undefined && c < 0) { const [s] = geometric(g, x) ? [geometric(g, x)!.z] : [one]; return s === none ? true : false; } }
  const gz = geometric(g, x); if (gz?.z === none) return true;
  const p = polyIn(asFrac(g)[0], x), d = polyIn(asFrac(g)[1], x); if (p && d) return d.length - p.length >= 2;
  return undefined;
}
export { E, EulerGamma, I, cbrt, coeffMul, rsub, fact, besselj, asinh, Gt, isNonneg, is, atan };
