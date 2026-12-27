/** Symbolic integration. Every closed form is cross-checked before it is returned. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, type Sym, S, TimeLimitError, timeIsUp, withTimeLimit, E, Func, I, add, addTerms, bgcd, coeffMul, diff, div, dummy, exp, expand, func, freeOf, half, has, hooks, int, inv, is, isAdd, isFunc, isInfinite, isInt, isMul, isNeg, isNonneg, isNumeric, isPos, isPow, isRat, isReal, isSym, mapArgs, mul, mulFactors, nan, neg, none, noo, one, oo, pi, pow, preorder, rat, rcmp, same, sqrt, structural, sub, subs, transform, tuple, two, zero, zoo, compareNum, True, False, radd, rdiv, rmul,
} from './core.ts';
import { evalfC, isZeroExpr, truth, NotNumeric, numericallyZero } from './evalf.ts';
import { Abs, Eq, Ne, acosh, acos, asin, asinh, atan, cos, erf, erfc, erfi, floor, gamma, log, polylog, sin, tan, re, isRel, sinh, cosh, And, Gt, uppergamma, Lt, fact, polygamma, zeta } from './functions.ts';
import { type UP, NotPolynomial, asFrac, cancel, cnorm, degree, factor, partials, polyIn, ratIn, uAdd, uDiff, uDivmod, uExpr, uGcdex, uMul, uScale, uTrim, together } from './polys.ts';
import { anySqrt, polyRoots } from './roots.ts';
import { solveLinear } from './linalg.ts';
import { countOps, nsimplify, simplify, toSinCos, trigLinear, trigsimp, sqrtdenest, radsimp } from './simplify.ts';
import { LimitError, NoSeries, limit, residue } from './series.ts';
import { lambdify, quadB, quadSplit } from './numeric.ts';

type Anti = Expr | undefined;
const D = (e: Expr, x: Sym) => diff(e, x);
const X = (f: () => Anti): Anti => { try { return f(); } catch (e) { if (e instanceof NoSeries || e instanceof NotPolynomial || e instanceof RangeError || e instanceof NotNumeric || e instanceof LimitError) return undefined; throw e; } };
/** Coefficients [b, a] when e = a*x + b with a != 0. */
function linear(e: Expr, x: Sym): [Expr, Expr] | undefined { const p = e.free.has(x.key) ? polyIn(e, x) : undefined; return p?.length === 2 ? [p[0]!, p[1]!] : undefined; }
const ex = (e: Expr) => expand(e, { log: false, powerBase: false });

// ===========================================================================
// Rational functions
// ===========================================================================
function integrateRational(num: UP, den: UP, x: Sym): Expr {
  const [q, ps] = partials(num, den, x), out: Expr[] = q.map((c, i) => mul(c, rat(1, i + 1), pow(x, int(i + 1))));
  const simple: [UP, UP][] = [];
  for (let [n, f, k] of ps) {
    const df = uDiff(f);
    while (k > 1 && n.length) {
      if (f.length === 2) { out.push(div(n[0]!, mul(int(1 - k), f[1]!, pow(uExpr(f, x), int(k - 1))))); n = []; break; }
      const [t, s] = uGcdex(df, f, n); // t*f' + s*f = n
      out.push(neg(div(uExpr(t, x), mul(int(k - 1), pow(uExpr(f, x), int(k - 1))))));
      n = uAdd(s, uScale(uDiff(t), rat(1, k - 1))); k--;
      if (n.length >= f.length) n = uDivmod(n, f)[1];
    }
    if (n.length) { const h = simple.find(s => s[1] === f); if (h) h[0] = uAdd(h[0], n); else simple.push([n, f]); }
  }
  const rational = add(...out.slice(q.length)), head = add(...out.slice(0, q.length));
  return add(head, cancel(rational), ...simple.map(([n, f]) => logPart(n, f, x)));
}
/** Integral of n/f for irreducible f with deg n < deg f. */
function logPart(n: UP, f: UP, x: Sym): Expr {
  const d = f.length - 1, F = uExpr(f, x);
  if (d === 1) return mul(div(n[0]!, f[1]!), log(isRat(f[1]!) && f[1] !== one && f[0] !== zero ? add(x, cnorm(div(f[0]!, f[1]!))) : f[0] === zero ? x : F));
  if (d === 2) {
    const [c, b, a] = f as [Expr, Expr, Expr], [n0, n1] = [n[0]!, n[1] ?? zero];
    const u = cnorm(div(n1, mul(two, a))), r = cnorm(sub(n0, mul(u, b))), disc = cnorm(sub(mul(int(4), a, c), mul(b, b))), monic = isRat(a) ? ex(div(F, a)) : F;
    const out = [mul(u, log(monic))];
    if (r !== zero) {
      if (isNeg(disc)) { const s = root2(neg(disc)), p = nice(div(sub(neg(b), s), mul(two, a))), q = nice(div(add(neg(b), s), mul(two, a))); out.push(mul(nice(div(r, s)), sub(log(sub(x, q)), log(sub(x, p))))); }
      else { const s = root2(disc); out.push(mul(nice(div(mul(two, r), s)), atan(ex(nice(div(uDiff(f).length ? uExpr(uDiff(f), x) : zero, s)))))); }
    }
    return add(...out);
  }
  const df = uDiff(f), rs = f.every(isRat) ? polyRoots(f) : { roots: [], complete: false };
  if (rs.complete && rs.roots.length === d && rs.roots.every(([z]) => countOps(z) < 14)) {
    const out: Expr[] = [], at = (z: Expr): Expr => nice(ex(radsimp(cnorm(div(subsPoly(n, z), subsPoly(df, z))))));
    const val = rs.roots.map(([z]) => evalfC(z, 60)!);
    rs.roots.forEach(([z], i) => {
      if (B.isZero(val[i]!.im)) { out.push(mul(at(z), log(sub(x, z)))); return; }
      if (B.sgn(val[i]!.im) < 0) return; // handled with its conjugate
      const [p, q] = hooks.ops.reIm!(z).map(nice) as [Expr, Expr], [u, v] = hooks.ops.reIm!(at(z)).map((t: Expr) => nice(ex(t))) as [Expr, Expr];
      const m2 = nice(ex(add(mul(p, p), mul(q, q))));
      out.push(mul(u, log(add(pow(x, two), mul(int(-2), p, x), m2))), neg(mul(two, v, atan(ex(nice(div(sub(x, p), q)))))));
    });
    return add(...out);
  }
  const t = dummy('t');
  return func('RootSum', uExpr(f, t), t, mul(cancel(div(uExpr(n, t), uExpr(df, t))), log(sub(x, t))));
}
const subsPoly = (p: UP, z: Expr): Expr => ex(p.reduceRight((a: Expr, c) => ex(add(mul(a, z), c)), zero));
const nice = (e: Expr): Expr => (isNumeric(e) && !isRat(e) ? radsimp(sqrtdenest(e)) : e);
const root2 = (e: Expr): Expr => (isNumeric(e) ? nice(sqrt(e)) : anySqrt(e));

// ===========================================================================
// Table of elementary forms with linear inner argument
// ===========================================================================
function table(f: Expr, x: Sym): Anti {
  if (!f.free.has(x.key)) return mul(f, x);
  if (f === x) return div(pow(x, two), two);
  if (isPow(f)) {
    const { base: b, exp: n } = f;
    if (freeOf(n, x)) {
      const l = linear(b, x);
      if (l) {
        if (n === none) return div(log(b), l[1]);
        const m = add(n, one), p = div(pow(b, m), mul(m, l[1])), z = is(m, 'zero');
        return z === false || isNumeric(m) || isPos(n) ? p : func('Piecewise', tuple(p, Ne(n, none)), tuple(div(log(b), l[1]), True));
      }
    } else if (freeOf(b, x)) {
      const l = linear(n, x);
      if (l) { const k = mul(l[1], log(b)); return is(k, 'zero') === false || isPos(l[1]) || isNumeric(k) || is(l[1], 'zero') === false ? div(f, k) : func('Piecewise', tuple(div(f, k), Ne(l[1], zero)), tuple(x, True)); }
      if (b === E) {
        const q = polyIn(n, x);
        if (q?.length === 3) {
          const [c0, b0, a0] = q as [Expr, Expr, Expr], neg0 = isNeg(a0) || (!isPos(a0) && isMul(a0) && isRat(a0.args[0]!) && a0.args[0].p < 0n), s = anySqrt(neg0 ? neg(a0) : a0), sh = div(b0, mul(two, a0));
          return mul(div(sqrt(pi), mul(two, s)), exp(ex(sub(c0, div(mul(b0, b0), mul(int(4), a0))))), (neg0 ? erf : erfi)(ex(mul(s, add(x, sh)))));
        }
      }
    }
  }
  if (f.kind === 'func' && f.args.length === 1) {
    const u = f.args[0]!, l = linear(u, x);
    if (l) {
      const t: Record<string, () => Expr> = {
        sin: () => neg(cos(u)), cos: () => sin(u), tan: () => neg(log(cos(u))), cot: () => log(sin(u)), sec: () => div(sub(log(add(sin(u), one)), log(sub(sin(u), one))), two), csc: () => div(sub(log(sub(cos(u), one)), log(add(cos(u), one))), two),
        sinh: () => cosh(u), cosh: () => sinh(u), tanh: () => log(cosh(u)), coth: () => log(sinh(u)), sech: () => mul(two, atan(func('tanh', div(u, two)))), csch: () => log(func('tanh', div(u, two))),
        log: () => sub(mul(u, log(u)), u), asin: () => add(mul(u, f), sqrt(sub(one, pow(u, two)))), acos: () => sub(mul(u, f), sqrt(sub(one, pow(u, two)))), atan: () => sub(mul(u, f), div(log(add(pow(u, two), one)), two)), acot: () => add(mul(u, f), div(log(add(pow(u, two), one)), two)),
        asinh: () => sub(mul(u, f), sqrt(add(pow(u, two), one))), acosh: () => sub(mul(u, f), mul(sqrt(sub(u, one)), sqrt(add(u, one)))), atanh: () => add(mul(u, f), div(log(sub(one, pow(u, two))), two)),
        erf: () => add(mul(u, f), div(exp(neg(pow(u, two))), sqrt(pi))), erfc: () => sub(mul(u, f), div(exp(neg(pow(u, two))), sqrt(pi))), erfi: () => sub(mul(u, f), div(exp(pow(u, two)), sqrt(pi))),
        Si: () => add(mul(u, f), cos(u)), Ci: () => sub(mul(u, f), sin(u)), Ei: () => sub(mul(u, f), exp(u)), li: () => sub(mul(u, f), func('Ei', mul(two, log(u)))), Abs: () => div(mul(u, f), two), sign: () => Abs(u), Heaviside: () => mul(u, f), DiracDelta: () => func('Heaviside', u),
        fresnels: () => add(mul(u, f), div(cos(mul(half, pi, pow(u, two))), pi)), fresnelc: () => sub(mul(u, f), div(sin(mul(half, pi, pow(u, two))), pi)), polygamma: () => zero, LambertW: () => add(sub(mul(u, f), u), div(u, f)), loggamma: () => func('polygamma', int(-2), u),
      };
      if (Object.hasOwn(t, f.name) && f.name !== 'polygamma' && f.name !== 'loggamma') return div(t[f.name]!(), l[1]);
    }
    // sin(a x^2 + b x + c)
    if (f.name === 'sin' || f.name === 'cos') {
      const q = polyIn(u, x);
      if (q?.length === 3 && q.every(c => isReal(c) || !isNumeric(c))) {
        const a = isNeg(q[2]!) ? neg(q[2]!) : q[2]!;
        if (isNeg(q[2]!)) { const r = table(func(f.name, neg(u)), x); return r && (f.name === 'sin' ? neg(r) : r); }
        const c0 = ex(sub(q[0]!, div(pow(q[1]!, two), mul(int(4), a)))), z = mul(sqrt(div(mul(two, a), pi)), add(x, div(q[1]!, mul(two, a)))), k = sqrt(div(pi, mul(two, a)));
        const Sx = func('fresnels', ex(z)), Cx = func('fresnelc', ex(z));
        return ex(mul(k, f.name === 'sin' ? add(mul(cos(c0), Sx), mul(sin(c0), Cx)) : sub(mul(cos(c0), Cx), mul(sin(c0), Sx))));
      }
    }
  }
  if (isFunc(f, 'polygamma') && linear(f.args[1]!, x)) { const l = linear(f.args[1]!, x)!; return div(f.args[0] === zero ? func('loggamma', f.args[1]!) : func('polygamma', sub(f.args[0]!, one), f.args[1]!), l[1]); }
  if (isFunc(f, 'polylog') && isPow(f.args[1]!) && f.args[1].base === E) { const l = linear(f.args[1].exp, x); if (l) return div(polylog(add(f.args[0]!, one), f.args[1]), l[1]); }
  if (isFunc(f, 'log')) {
    // log(1 + c*exp(k x)) -> dilogarithm
    const ts = addTerms(f.args[0]!), k = ts.find(t => freeOf(t, x)), r = ts.find(t => !freeOf(t, x));
    if (ts.length === 2 && k && r) { const e = mulFactors(r).find(t => isPow(t) && t.base === E && !freeOf(t, x)) as any, l = e && linear(e.exp, x), c = e && div(r, e); if (l && freeOf(c, x)) return add(k === one ? zero : mul(x, log(k)), neg(div(polylog(two, neg(div(mul(c, e), k))), l[1]))); }
  }
  return undefined;
}

// ===========================================================================
// Undetermined coefficients (a light parallel Risch method)
// ===========================================================================
/** Solve d/dx sum(c_i b_i) = f for constants c_i. */
function matchDerivative(basis: Expr[], f: Expr, x: Sym): Anti {
  const rows = new Map<string, Map<number, Expr[]>>(), put = (e: Expr, col: number) => {
    for (const t of addTerms(ex(e))) {
      const c: Expr[] = [], k: Expr[] = [];
      for (const g of mulFactors(t)) (freeOf(g, x) ? c : k).push(g);
      const key = mul(...k).key; let r = rows.get(key); if (!r) rows.set(key, (r = new Map()));
      const h = r.get(col); if (h) h.push(mul(...c)); else r.set(col, [mul(...c)]);
    }
  };
  basis.forEach((b, i) => put(D(b, x), i)); put(f, -1);
  if (rows.size > 120) return undefined;
  const A: Expr[][] = [], rhs: Expr[] = [];
  for (const r of rows.values()) { A.push(basis.map((_, i) => add(...(r.get(i) ?? [])))); rhs.push(add(...(r.get(-1) ?? []))); }
  const s = solveLinear(A, rhs);
  return s && add(...s.map((c, i) => mul(c, basis[i]!)));
}
const nonConst = (t: Expr, x: Sym): Expr => mul(...mulFactors(t).filter(g => !freeOf(g, x)));
function ansatz(f: Expr, x: Sym): Anti {
  const g = ex(f), basis = new Map<string, Expr>(), queue: Expr[] = [], put = (t: Expr) => { const b = nonConst(t, x); if (!basis.has(b.key) && b !== one) { basis.set(b.key, b); queue.push(b); } };
  for (const p of preorder(g)) if (p.kind === 'func' && !['sin', 'cos', 'sinh', 'cosh', 'log', 'erf', 'erfi', 'erfc', 'atan', 'Si', 'Ci', 'Ei', 'gamma', 'besselj', 'besseli'].includes(p.name)) return undefined;
  for (const t of addTerms(g)) { put(t); for (const u of addTerms(ex(mul(x, t)))) put(u); }
  const lim = 40;
  while (queue.length && basis.size < lim) { const b = queue.shift()!, d = D(b, x); for (const t of addTerms(ex(d))) put(t); for (const t of addTerms(ex(mul(x, d)))) put(t); }
  if (basis.size >= lim && queue.length > 10) return undefined;
  // special functions generated by the kernels
  const extra = new Map<string, Expr>(), sp = (e: Expr) => extra.set(e.key, e);
  sp(log(x));
  for (const p of preorder(g)) {
    if (isPow(p) && p.base === E) { const l = linear(p.exp, x); if (l) { if (l[0] === zero) sp(func('Ei', p.exp)); } else { const t = table(p, x); if (t) for (const u of addTerms(t)) sp(nonConst(u, x)); } }
    if ((isFunc(p, 'sin') || isFunc(p, 'cos')) && !freeOf(p, x)) { const l = linear(p.args[0]!, x); if (l) { if (l[0] === zero) { sp(func('Si', p.args[0]!)); sp(func('Ci', p.args[0]!)); } } else { const t = table(p, x); if (t) for (const u of addTerms(t)) sp(nonConst(u, x)); const z = p.args[0]!; sp(func('Si', z)); sp(func('Ci', z)); } }
    if ((isFunc(p, 'sinh') || isFunc(p, 'cosh')) && linear(p.args[0]!, x)?.[0] === zero) { sp(func('Shi', p.args[0]!)); sp(func('Chi', p.args[0]!)); }
  }
  return matchDerivative([...basis.values(), ...extra.values()], g, x);
}

// ===========================================================================
// Trigonometric, exponential and algebraic integrands
// ===========================================================================
function ratSub(f: Expr, x: Sym, t: Sym, back: Expr): Anti { const r = ratIn(f, t); return r && subs(integrateRational(r[0], r[1], t), t, back); void x; }
function trig(f: Expr, x: Sym): Anti {
  let g = toSinCos(f), u: Expr | undefined, c: Rat | undefined, rest: Expr | undefined;
  const as: Expr[] = [];
  for (const p of preorder(g)) if ((isFunc(p, 'sin') || isFunc(p, 'cos')) && !freeOf(p, x)) as.push(p.args[0]!);
  if (!as.length || as.some(a => !linear(a, x))) return undefined;
  // common base angle
  for (const a of as) { const [b, k] = linear(a, x)!; if (!rest) { rest = k; u = a; c = one; if (b !== zero) { /* phase allowed when shared */ } continue; } const q = div(k, rest); if (!isRat(q)) return undefined; c = rat(bgcd(c!.p * q.q, q.p * c!.q), c!.q * q.q); }
  const base = mul(c!, u!);
  if (as.some(a => !isInt(ex(div(a, base))) && !same(a, base))) return undefined;
  const s = dummy('s'), co = dummy('c'), v = dummy('v');
  g = transform(subs(g, x, x), p => { if ((isFunc(p, 'sin') || isFunc(p, 'cos')) && !freeOf(p, x)) { const k = ex(div(p.args[0]!, base)); return subs(subs(expand(func(p.name, mul(k, v)), { trig: true }), sin(v), s), cos(v), co); } return p; });
  if (g.free.has(x.key) || g.free.has(v.key)) return undefined;
  const k = linear(base, x)![1], done = (r: Anti) => r && div(r, k);
  if (![...preorder(g)].every(p => !isPow(p) || (isInt(p.exp) || freeOf(p, s) && freeOf(p, co)))) return undefined;
  const [n, d] = asFrac(g);
  if (freeOf(d, s) && freeOf(d, co)) { // polynomial
    const h = trigLinear(subs(subs(div(n, d), s, sin(v)), co, cos(v))), parts = addTerms(h).map(t => { const [a, b] = split1(t, v); const r = table(b, v); return r && mul(a, r); });
    if (parts.every(Boolean)) return done(subs(add(...(parts as Expr[])), v, base));
  }
  const red = (e: Expr, keep: Sym, kill: Sym): Expr => { const p = polyIn(ex(e), kill); if (!p) throw new NotPolynomial('trig'); return ex(add(...p.map((a, i) => mul(a, pow(sub(one, pow(keep, two)), int(i >> 1)), i & 1 ? kill : one)))); };
  const reduce = (e: Expr, keep: Sym, kill: Sym): Expr => { const [a, b] = asFrac(e); return cancel(div(red(a, keep, kill), red(b, keep, kill))); };
  // Bioche's rules
  const flip = (a: Sym, b?: Sym) => { let r = subs(g, a, neg(a)); if (b) r = subs(r, b, neg(b)); return r; };
  if (isZeroExpr(add(flip(s), g))) { const h = X(() => reduce(div(g, s), co, s)); if (h && freeOf(h, s)) return done(X(() => ratSub(neg(h), x, co, cos(base)))); }
  if (isZeroExpr(add(flip(co), g))) { const h = X(() => reduce(div(g, co), s, co)); if (h && freeOf(h, co)) return done(X(() => ratSub(h, x, s, sin(base)))); }
  const t = dummy('t');
  if (isZeroExpr(sub(flip(s, co), g))) {
    // even: t = tan(u); s = t c and c^2 = 1/(1+t^2)
    const h = cancel(subs(g, s, mul(t, co))), [a, b] = asFrac(h), ev = (e: Expr) => { const p = polyIn(e, co); return p && p.every((z, i) => i % 2 === 0 || z === zero) ? add(...p.map((z, i) => mul(z, pow(add(one, pow(t, two)), int(-i / 2))))) : undefined; };
    const p = ev(a), q = ev(b);
    if (p && q) { const r = X(() => ratSub(cancel(div(p, mul(q, add(one, pow(t, two))))), x, t, tan(base))); if (r) return done(r); }
  }
  const w = add(one, pow(t, two)), h = cancel(mul(subs(subs(g, s, div(mul(two, t), w)), co, div(sub(one, pow(t, two)), w)), div(two, w)));
  return done(X(() => ratSub(h, x, t, tan(div(base, two)))));
}
const split1 = (t: Expr, x: Sym): [Expr, Expr] => { const c: Expr[] = [], k: Expr[] = []; for (const g of mulFactors(t)) (freeOf(g, x) ? c : k).push(g); return [mul(...c), mul(...k)]; };
/** Rational functions of exp(k x) (and hyperbolic functions). */
function exponential(f: Expr, x: Sym): Anti {
  let g = transform(f, p => { if (p.kind !== 'func' || p.args.length !== 1 || freeOf(p, x)) return p; const a = p.args[0]!, e = exp(a), i = exp(neg(a)); switch (p.name) { case 'sinh': return div(sub(e, i), two); case 'cosh': return div(add(e, i), two); case 'tanh': return div(sub(e, i), add(e, i)); case 'coth': return div(add(e, i), sub(e, i)); case 'sech': return div(two, add(e, i)); case 'csch': return div(two, sub(e, i)); } return p; });
  g = expand(g, { mul: false, multinomial: false, log: false, powerBase: false });
  let k: Expr | undefined, c: Rat = one;
  for (const p of preorder(g)) if (isPow(p) && !freeOf(p.exp, x)) { const l = linear(p.exp, x); if (!l || !freeOf(p.base, x)) return undefined; const m = mul(l[1], log(p.base)); if (!k) { k = m; continue; } const q = cancel(div(m, k)); if (!isRat(q)) return undefined; c = rat(bgcd(c.p * q.q, q.p * c.q), c.q * q.q); }
  if (!k) return undefined;
  const base = mul(c, k), t = dummy('t', { positive: true });
  g = transform(g, p => { if (isPow(p) && !freeOf(p.exp, x)) { const [b, a] = linear(p.exp, x)!; return mul(pow(p.base, b), pow(t, cancel(div(mul(a, log(p.base)), base)))); } return p; });
  if (g.free.has(x.key)) return undefined;
  const r = anti(cancel(div(g, mul(base, t))), t, 3), bk = (r2: Expr) => subs(subs(r2, log(t), mul(base, x)), t, exp(mul(base, x)));
  return r && bk(r);
}
/** Integrands containing roots of linear, linear-fractional or quadratic polynomials. */
function radical(f: Expr, x: Sym, depth: number): Anti {
  const rs = [...preorder(f)].filter(p => isPow(p) && isRat(p.exp) && !isInt(p.exp) && !freeOf(p.base, x)) as any[];
  if (!rs.length) return undefined;
  const b = rs[0].base as Expr;
  if (rs.every(r => linear(r.base, x) && isRat(cancel(div(r.base, b)))) || rs.every(r => same(r.base, b))) {
    const l = linear(b, x), q = rs.reduce((m, r) => (m / bgcd(m, r.exp.q)) * r.exp.q, 1n) as bigint, t = dummy('t', { positive: true });
    const inside = (xt: Expr, dx: Expr): Anti => { const g = subs(transform(f, p => (isPow(p) && isRat(p.exp) && !isInt(p.exp) && !freeOf(p.base, x) ? mul(pow(cancel(div(p.base, b)), p.exp), pow(t, rmul(p.exp, int(q)))) : p)), x, xt); const h = mul(g, dx); const r = anti(isRationalIn(h, t) ? cancel(h) : h, t, depth + 1); return r && subs(r, t, pow(b, rat(1n, q))); };
    if (l) return inside(div(sub(pow(t, int(q)), l[0]), l[1]), div(mul(int(q), pow(t, int(q - 1n))), l[1]));
    const fr = ratIn(b, x);
    if (fr && fr[0].length <= 2 && fr[1].length === 2) { const [p0, p1 = zero] = fr[0], [q0, q1] = fr[1] as [Expr, Expr], T = pow(t, int(q)), xt = cancel(div(sub(mul(q0, T), p0!), sub(p1, mul(q1, T)))); return inside(xt, cancel(D(xt, t))); }
  }
  // sqrt of a quadratic
  const B0 = rs.find(r => polyIn(r.base, x)?.length === 3)?.base as Expr | undefined;
  if (!B0 || rs.some(r => !same(r.base, B0) || r.exp.q !== 2n)) return undefined;
  const y = dummy('y'), q = polyIn(B0, x)!, Q = uExpr(q, x);
  let g = transform(f, p => (isPow(p) && isRat(p.exp) && !isInt(p.exp) && same(p.base, B0) ? mul(pow(Q, int((p.exp.p - 1n) / 2n)), y) : p));
  const [n, d] = asFrac(g), rd = (e: Expr): [Expr, Expr] => { const p = polyIn(e, y)!; let a: Expr = zero, c: Expr = zero; p.forEach((z, i) => { const m = mul(z, pow(Q, int(i >> 1))); if (i & 1) c = add(c, m); else a = add(a, m); }); return [a, c]; };
  const [n0, n1] = rd(n), [d0, d1] = rd(d), den = ex(sub(mul(d0, d0), mul(d1, d1, Q)));
  const A = cancel(div(ex(sub(mul(n0, d0), mul(n1, d1, Q))), den)), C = cancel(div(ex(mul(sub(mul(n1, d0), mul(n0, d1)), Q)), den));
  const ra = A === zero ? zero : anti(A, x, depth + 1);
  if (!ra) return undefined;
  const cr = ratIn(C, x);
  if (!cr) return undefined;
  const [poly, ps] = partials(cr[0], cr[1], x), Y = sqrt(B0), out: Expr[] = [ra];
  if (poly.length) { const m = poly.length, basis = Array.from({ length: Math.max(m - 1, 0) }, (_, i) => pow(x, int(i)));
    // P/Y = (R*Y)' + lam/Y  <=>  P = R' Q + R Q'/2 + lam
    const cols = basis.map(b1 => polyIn(ex(add(mul(D(b1, x), Q), div(mul(b1, D(Q, x)), two))), x) ?? []), N = Math.max(m, ...cols.map(c => c.length)), M = Array.from({ length: N }, (_, i) => [...cols.map(c => c[i] ?? zero), i === 0 ? one : zero]), s = solveLinear(M, Array.from({ length: N }, (_, i) => poly[i] ?? zero));
    if (!s) return undefined;
    out.push(mul(add(...basis.map((b1, i) => mul(s[i]!, b1))), Y), mul(s[s.length - 1]!, invSqrtQuad(q, x))); }
  for (const [num, fac, k] of ps) {
    if (fac.length !== 2) { const eu = euler(mul(uExpr(num, x), pow(uExpr(fac, x), int(-k)), inv(Y)), q, B0, x, depth); if (!eu) return undefined; out.push(eu); continue; }
    // x = r + 1/t
    const r = cnorm(neg(div(fac[0]!, fac[1]!))), t = dummy('t'), q0 = cnorm(ex(subs(Q, x, r))), q1 = cnorm(ex(subs(D(Q, x), x, r))), c = div(num[0]!, pow(fac[1]!, int(k)));
    if (q0 === zero) { const eu = q1 === zero ? undefined : mul(c, matchDerivativeQ(r, k, Q, Y, q1, q[2]!, x) ?? nan); if (!eu || has(eu, nan)) return undefined; out.push(eu); continue; }
    // dx/( (x-r)^k Y ) = -t^(k-1) dt / sqrt(q0 t^2 + q1 t + q2) for t > 0
    const inner = radical(mul(neg(pow(t, int(k - 1))), pow(uExpr([q[2]!, q1, q0], t), rat(-1, 2))), t, depth + 1) ?? (k === 1 ? neg(invSqrtQuad([q[2]!, q1, q0], t)) : undefined);
    if (!inner) return undefined;
    // rewrite sqrt(q(t)) = Y*|t| so that the result is valid on both sides of the pole
    const qt = uExpr([q[2]!, q1, q0], t), it = inv(sub(x, r)), sg = func('sign', sub(x, r)), rep = transform(inner, p => (isPow(p) && same(p.base, qt) && isRat(p.exp) ? pow(mul(Y, it, sg), rmul(p.exp, two)) : p));
    out.push(mul(c, sg, subs(rep, t, it)));
  }
  return transform(add(...out), p => (isPow(p) && isFunc(p.base, 'sign') && isInt(p.exp) ? (p.exp.p & 1n ? p.base : one) : p));
}
/** Integral of 1/((x-r)^k sqrt(Q)) when Q(r) = 0. */
function matchDerivativeQ(r: Expr, k: number, Q: Expr, Y: Expr, q1: Expr, q2: Expr, x: Sym): Anti {
  // ansatz: sum a_j Y/(x-r)^j, j = 1..k
  const u = dummy('u'), q = ex(add(mul(q1, u), mul(q2, pow(u, two)))), cols: UP[] = [];
  // d/du(Y u^-j) = u^(-j-1) (q' u/2 - j q)/Y ; multiply by u^(k+1)
  for (let j = 1; j <= k; j++) cols.push(polyIn(ex(mul(pow(u, int(k - j - 1 + 1)), sub(div(mul(diff(q, u), u), two), mul(int(j), q)))), u) ?? []);
  const N = Math.max(...cols.map(c => c.length)), rhs = Array.from({ length: Math.max(N, 2) }, (_, i) => (i === 1 ? one : zero));
  const s = solveLinear(rhs.map((_, i) => cols.map(c => c[i] ?? zero)), rhs);
  void Q;
  return s && add(...s.map((a, i) => mul(a, Y, pow(sub(x, r), int(-i - 1)))));
}
/** Integral of 1/sqrt(a x^2 + b x + c). */
function invSqrtQuad(q: UP, x: Sym): Expr {
  const [c, b, a] = q as [Expr, Expr, Expr], disc = cnorm(sub(mul(b, b), mul(int(4), a, c))), u = uExpr(uDiff(q), x);
  if (isNeg(a) || (!isPos(a) && isMul(a) && isRat(a.args[0]!) && a.args[0].p < 0n)) return neg(div(asin(ex(nice(div(u, root2(disc))))), root2(neg(a))));
  const s = root2(a);
  if (isNeg(disc)) return div(asinh(ex(nice(div(u, root2(neg(disc)))))), s);
  if (disc === zero) return div(mul(div(u, two), log(div(u, two))), mul(s, sqrt(uExpr(q, x))));
  return div(log(add(u, mul(two, s, sqrt(uExpr(q, x))))), s);
}
/** Euler substitution for the remaining rational cases. */
function euler(f: Expr, q: UP, B0: Expr, x: Sym, depth: number): Anti {
  const [c, b, a] = q as [Expr, Expr, Expr], t = dummy('t'); let xt: Expr, y: Expr, back: Expr;
  if (isPos(a)) { const s = root2(a); xt = div(sub(pow(t, two), c), sub(b, mul(int(-2), s, t))); y = sub(t, mul(s, xt)); back = add(sqrt(B0), mul(s, x)); }
  else if (isPos(c)) { const s = root2(c); xt = div(sub(mul(two, s, t), b), sub(a, pow(t, two))); y = add(mul(xt, t), s); back = div(sub(sqrt(B0), s), x); }
  else return undefined;
  const g = cancel(mul(subs(transform(f, p => (isPow(p) && same(p.base, B0) ? pow(y, mul(two, p.exp)) : p)), x, xt), D(xt, t)));
  if (!isRationalIn(g, t) || countOps(g) > 200) return undefined;
  const r = anti(g, t, depth + 1);
  return r && subs(r, t, back);
}
const isRationalIn = (e: Expr, t: Sym): boolean => [...preorder(e)].every(p => freeOf(p, t) || isSym(p) || isAdd(p) || isMul(p) || (isPow(p) && isInt(p.exp)));

// ===========================================================================
// Substitution and integration by parts
// ===========================================================================
function substitution(f: Expr, x: Sym, depth: number): Anti {
  const cand = new Map<string, Expr>();
  for (const p of preorder(f)) {
    if (freeOf(p, x) || p === x || same(p, f) && p.kind !== 'func') { if (!same(p, f)) continue; }
    if (isPow(p)) { if (!freeOf(p.base, x) && p.base !== x) cand.set(p.base.key, p.base); if (!freeOf(p.exp, x) && !isSym(p.exp)) cand.set(p.exp.key, p.exp); if (p.base === x && !isInt(p.exp) || p.base === E) cand.set(p.key, p); if (p.base === x && isInt(p.exp) && p.exp.p > 1n) cand.set(p.key, p); if (freeOf(p.base, x)) cand.set(p.key, p); }
    if (p.kind === 'func' && !structural.has(p.name)) { cand.set(p.key, p); for (const a of p.args) if (!freeOf(a, x) && a !== x) cand.set(a.key, a); }
  }
  const list = [...cand.values()].filter(g => !same(g, f) && !isRat(D(g, x))).sort((a, b) => countOps(b) - countOps(a)).slice(0, 12);
  for (const g of list) {
    const d = D(g, x), u = dummy('u', isPow(g) && isPos(g) ? { positive: true } : {});
    if (d === zero || has(d, 'Derivative') || has(d, 'Subs')) continue;
    for (const q of [div(f, d), X(() => cancel(div(f, d))), hasTrig(f) ? X(() => trigsimp(div(f, d))) : undefined]) {
      if (!q) continue;
      let h = subs(q, g, u);
      if (h.free.has(x.key) && isFunc(g) && (g.name === 'sin' || g.name === 'cos')) h = X(() => cancel(transform(h, p => (isPow(p) && isInt(p.exp) && !(p.exp.p & 1n) && isFunc(p.base, g.name === 'sin' ? 'cos' : 'sin') && same(p.base.args[0]!, g.args[0]!) ? pow(sub(one, pow(u, two)), div(p.exp, two)) : p)))) ?? h;
      if (h.free.has(x.key)) continue;
      if (same(subs(h, u, x), f)) continue;
      const r = anti(h, u, depth + 1);
      if (r) return subs(r, u, g);
      break;
    }
  }
  return undefined;
}
const hasTrig = (f: Expr) => ['sin', 'cos', 'tan', 'cot', 'sec', 'csc'].some(n => has(f, n));
const inverseLike = new Set(['log', 'atan', 'asin', 'acos', 'acot', 'asinh', 'acosh', 'atanh', 'acoth', 'asec', 'acsc', 'erf', 'erfc', 'erfi', 'Si', 'Ci', 'Ei', 'li', 'polylog', 'loggamma', 'LambertW', 'fresnels', 'fresnelc']);
function byParts(f: Expr, x: Sym, depth: number): Anti {
  const fs = mulFactors(f), base = (g: Expr) => (isPow(g) && isInt(g.exp) && g.exp.p > 0n ? g.base : g);
  const h = fs.find(g => { const b = base(g); return b.kind === 'func' && inverseLike.has(b.name) && !freeOf(b, x); });
  const tryIt = (u: Expr): Anti => {
    const G = anti(mul(...fs.filter(g => g !== u)), x, depth + 1);
    if (!G || has(G, 'RootSum') || has(G, 'Piecewise')) return undefined;
    const rest = mul(G, D(u, x)), rr = X(() => (isAdd(G) ? ex(rest) : cancel(rest))) ?? rest;
    const R = anti(rr, x, depth + 2);
    return R && sub(mul(u, G), R);
  };
  if (h) return tryIt(h);
  const p = fs.find(g => g === x || (isPow(g) && g.base === x && isInt(g.exp) && g.exp.p > 0n));
  if (p && fs.length > 1 && (hasTrig(f) || has(f, E) || has(f, 'sinh') || has(f, 'cosh') || has(f, 'tanh') || has(f, 'sech'))) return tryIt(p);
  return undefined;
}
/** Forms leading to polylogarithms and incomplete gamma functions. */
function specials(f: Expr, x: Sym): Anti {
  const fs = mulFactors(f), l = fs.find(g => isFunc(g, 'log')) as Func | undefined;
  if (l) {
    const a = linear(l.args[0]!, x), r = ratIn(div(f, l), x);
    if (a && r && r[1].length === 2 && r[0].length === 1) {
      const [d, c] = r[1] as [Expr, Expr], m = div(a[1], c), e = cnorm(sub(a[0], mul(m, d))), t = uExpr(r[1], x), k = div(r[0][0]!, c);
      if (e !== zero) { const nn = isNeg(e); return mul(k, nn ? sub(mul(log(l.args[0]!), log(neg(ex(div(mul(m, t), e))))), neg(polylog(two, ex(add(one, div(mul(m, t), e)))))) : sub(mul(log(e), log(t)), polylog(two, neg(ex(div(mul(m, t), e)))))); }
    }
  }
  const e = fs.find(g => isPow(g) && g.base === E && !freeOf(g, x)) as any, p = fs.find(g => (g === x || (isPow(g) && g.base === x)) && freeOf(isPow(g) ? g.exp : one, x));
  if (e && p && fs.every(g => g === e || g === p || freeOf(g, x))) {
    const n = isPow(p) ? p.exp : one, q = polyIn(e.exp, x), c = div(f, mul(e, p)), k = q ? q.length - 1 : 0;
    if (q && k >= 1 && q.slice(1, k).every(z => z === zero)) { const a = neg(q[k]!), s = div(add(n, one), int(k)); return neg(mul(c, exp(q[0]!), rat(1, k), pow(a, neg(s)), uppergamma(s, mul(a, pow(x, int(k)))), isInt(s) || k === 1 ? one : one)); }
  }
  return undefined;
}

// ===========================================================================
// Driver for antiderivatives
// ===========================================================================
let budget = 500;
/** Wall-clock limit in milliseconds for one symbolic integration attempt. */
export const integrationSettings = { timeout: 4000 };
const memo = new Map<string, Anti>();
/** Antiderivative or undefined. Results of the heuristic branches are verified. */
export function anti(f: Expr, x: Sym, depth = 0): Anti {
  if (depth > 9 || --budget < 0) return undefined;
  if (timeIsUp()) throw new TimeLimitError('time limit exceeded');
  if (!f.free.has(x.key)) return mul(f, x);
  const key = `${f.key}|${x.key}`;
  if (memo.has(key)) return memo.get(key);
  memo.set(key, undefined); // guards against cycles
  const [c, g] = split1(f, x);
  const r = c === one ? antiCore(f, x, depth) : anti(g, x, depth);
  const out = r && (c === one ? r : isAdd(r) && isAdd(c) ? mul(c, r) : mul(c, r));
  if (out) memo.set(key, out); else if (depth > 0) memo.delete(key);
  return out;
}
/** Reject wrong antiderivatives numerically. */
function verified(F: Anti, f: Expr, x: Sym): Anti {
  if (!F || has(F, nan) || has(F, zoo)) return undefined;
  F = transform(F, p => (isFunc(p, 'log') && isPow(p.args[0]!) && p.args[0].base === E ? p.args[0].exp : p));
  if (has(F, 'Piecewise') || has(F, 'RootSum')) return F;
  const z = isZeroExpr(sub(D(F, x), f), true);
  return z === false ? undefined : F;
}
function antiCore(f: Expr, x: Sym, depth: number): Anti {
  const t = table(f, x);
  if (t) return t;
  if (has(f, 'Derivative') || has(f, 'Subs')) { if (isFunc(f, 'Derivative')) { const v = f.args.findIndex((a, i) => i > 0 && same(a.args[0]!, x)); if (v > 0) { const l = f.args[v]!, n = (l.args[1] as Rat).p; return n > 1n ? new Func('Derivative', f.args.map((a, i) => (i === v ? tuple(x, int(n - 1n)) : a))) : f.args.length === 2 ? f.args[0] : new Func('Derivative', f.args.filter((_, i) => i !== v)); } } return undefined; }
  if (isRationalIn(f, x)) { const r = X(() => { const q = ratIn(f, x); return q && integrateRational(q[0], q[1], x); }); if (r) return r; }
  if (isAdd(f)) {
    const parts = f.args.map(a => anti(a, x, depth + 1));
    if (parts.every(Boolean)) return add(...(parts as Expr[]));
  }
  if (isFunc(f, 'Piecewise')) { const ps = f.args.map(p => anti(p.args[0]!, x, depth + 1)); if (ps.some(p => !p)) return undefined; return stitch(ps as Expr[], f, x); }
  for (const p of preorder(f)) if (p.kind === 'func' && ['floor', 'ceiling', 'Mod', 'frac'].includes(p.name) && !freeOf(p, x)) return undefined;
  if (depth === 0 && ['Abs', 'sign', 'Max', 'Min', 'Heaviside'].some(n => has(f, n))) { const r = X(() => nonsmooth(f, x)); if (r) return r; }
  const methods: (() => Anti)[] = [
    () => (hasTrig(f) ? trig(f, x) : undefined),
    () => ansatz(f, x),
    () => substitution(f, x, depth),
    () => radical(f, x, depth),
    () => exponential(f, x),
    () => specials(f, x),
    () => byParts(f, x, depth),
    () => { const g = ex(f); return isAdd(g) && !same(g, f) ? anti(g, x, depth + 1) : undefined; },
    () => { const g = X(() => (hasTrig(f) ? trigsimp(f) : simplify(f))); return g && !same(g, f) ? anti(g, x, depth + 2) : undefined; },
    () => { if (!hasTrig(f)) return undefined; const g = X(() => trigLinear(f)); return g && !same(g, f) ? anti(g, x, depth + 2) : undefined; },
  ];
  for (const m of methods) { if (timeIsUp()) return undefined; const r = verified(X(m), f, x); if (r) return r; if (budget < 0) return undefined; }
  return undefined;
}
/** Make an antiderivative of a piecewise function continuous across its breakpoints. */
function stitch(parts: Expr[], f: Func, x: Sym): Expr {
  const pw = () => func('Piecewise', ...parts.map((p, i) => tuple(p, f.args[i]!.args[1]!)));
  // chain of conditions x < a1, x < a2, ..., True
  const cuts: Expr[] = [];
  for (const p of f.args.slice(0, -1)) { const c = p.args[1]!; if (!isRel(c) || !['Lt', 'Le'].includes(c.name) || c.args[0] !== x || !freeOf(c.args[1]!, x)) { if (f.args.length === 2 && isRel(c) && ['Gt', 'Ge'].includes(c.name) && c.args[0] === x) { cuts.push(c.args[1]!); continue; } return pw(); } cuts.push(c.args[1]!); }
  let k: Expr = zero;
  for (let i = 0; i + 1 < parts.length; i++) { k = add(k, limit(parts[i]!, x, cuts[i]!, '-'), neg(limit(parts[i + 1]!, x, cuts[i]!, '+'))); parts[i + 1] = add(parts[i + 1]!, k); k = sub(k, zero); if (i + 2 < parts.length) k = zero; }
  return pw();
}
/** Real antiderivative of functions with kinks at finitely many points, continuous everywhere. */
function nonsmooth(f: Expr, x: Sym): Anti {
  const ks = kinks(f, x);
  if (!ks || !ks.length || ks.some(k => !isNumeric(k)) && ks.length > 1) return undefined;
  const pts = ks.map(k => (isNumeric(k) ? k.toNumber() : 0)), mids = [pts[0]! - 1, ...pts.slice(1).map((p, i) => (p + pts[i]!) / 2), pts[pts.length - 1]! + 1];
  if (ks.length === 1 && !isNumeric(ks[0]!)) return undefined;
  const fs = mids.map(m => anti(resolveAt(f, x, m), x, 1));
  if (fs.some(p => !p)) return undefined;
  const out = fs as Expr[];
  for (let i = 1; i < out.length; i++) out[i] = add(out[i]!, sub(limit(out[i - 1]!, x, ks[i - 1]!, '-'), limit(out[i]!, x, ks[i - 1]!, '+')));
  return func('Piecewise', ...out.map((p, i) => tuple(p, i < ks.length ? Lt(x, ks[i]!) : True)));
}

// ===========================================================================
// Points where an integrand is not smooth
// ===========================================================================
/** sqrt(g^2) -> |g| and similar identities valid for a real variable. */
function realify(f: Expr, x: Sym): Expr {
  const sq = (b: Expr): Expr | undefined => {
    // 1 +- cos(u), 1 +- sin(u) as squares
    if (isAdd(b) && b.args.length === 2) {
      const [c, t] = freeOf(b.args[0]!, x) ? b.args as [Expr, Expr] : [b.args[1]!, b.args[0]!], [k, s] = coeffMul(t);
      if ((isFunc(s, 'cos') || isFunc(s, 'sin')) && isPos(c)) { const r = div(k, c), u = s.args[0]!; if (r === one || r === none) return mul(two, c, pow(s.name === 'cos' ? (r === one ? cos : sin)(div(u, two)) : cos(sub(div(u, two), mul(r, rat(1, 4), pi))), two)); }
    }
    const h = hasTrig(b) ? trigsimp(b) : b, g = X(() => factor(h)); return g;
  };
  return transform(f, p => {
    // sawtooth identities: atan(tan(u)) = u - pi*floor(u/pi + 1/2), acos(cos(u)) = |u - 2 pi floor(...)|
    if (p.kind === 'func' && !freeOf(p, x)) {
      const w = p.args[0]!, tri = (u: Expr) => Abs(sub(u, mul(two, pi, floor(add(div(u, mul(two, pi)), half)))));
      if (p.name === 'atan' && isFunc(w, 'tan')) return sub(w.args[0]!, mul(pi, floor(add(div(w.args[0]!, pi), half))));
      if (p.name === 'acos' && isFunc(w, 'cos')) return tri(w.args[0]!);
      if (p.name === 'asin' && isFunc(w, 'sin')) return sub(div(pi, two), tri(sub(div(pi, two), w.args[0]!)));
    }
    if (!isPow(p) || !isRat(p.exp) || isInt(p.exp) || freeOf(p.base, x) || p.exp.q % 2n) return p;
    const g = sq(p.base); if (!g) return p;
    const out: Expr[] = [], keep: Expr[] = [];
    for (const t of mulFactors(g)) if (isPow(t) && isInt(t.exp) && !(t.exp.p & 1n)) out.push(pow(Abs(t.base), mul(t.exp, p.exp))); else keep.push(t);
    return out.length ? mul(...out, pow(ex(mul(...keep)), p.exp)) : p;
  });
}
function switching(f: Expr, x: Sym): Expr[] {
  const out: Expr[] = [], rel = (c: Expr) => { if (isRel(c)) { if (!freeOf(c, x)) out.push(sub(c.args[0]!, c.args[1]!)); } else c.args.forEach(rel); };
  for (const p of preorder(f)) {
    if (p.kind !== 'func' || freeOf(p, x)) continue;
    if (['Abs', 'sign', 'Heaviside', 'arg', 'DiracDelta'].includes(p.name)) out.push(p.args[0]!);
    if (p.name === 'Max' || p.name === 'Min') for (let i = 0; i < p.args.length; i++) for (let j = 0; j < i; j++) out.push(sub(p.args[i]!, p.args[j]!));
    if (p.name === 'Piecewise') p.args.forEach(a => rel(a.args[1]!));
  }
  return out;
}
/** Exact kinks when they are finitely many roots of polynomials or lie in a finite range. */
export function kinks(f: Expr, x: Sym, a?: Expr, b?: Expr): Expr[] | undefined {
  const m = new Map<string, Expr>(), steps = ['floor', 'ceiling', 'frac', 'Mod'];
  if (a && b && switching(f, x).some(g => steps.some(n => has(g, n)))) {
    // staircase functions inside |.|: first cut at the steps, then look for sign changes on each tread
    const inner = [...preorder(f)].filter(p => p.kind === 'func' && steps.includes(p.name) && !freeOf(p, x)), cuts = kinks(add(...inner.map((p, i) => mul(dummy(`k${i}`), p))), x, a, b);
    if (!cuts) return undefined;
    const e = uniq([a, ...cuts, b]), out = [...cuts];
    for (let i = 0; i + 1 < e.length; i++) { const z = kinks(resolveAt(f, x, (e[i]!.toNumber() + e[i + 1]!.toNumber()) / 2, true), x, e[i], e[i + 1]); if (!z) return undefined; out.push(...z); }
    return uniq(out);
  }
  for (const g of switching(f, x)) { const z = zerosIn(g, x, a, b); if (!z) return undefined; for (const r of z) m.set(r.key, r); }
  if (a && b) for (const p of preorder(f)) if (p.kind === 'func' && ['floor', 'ceiling', 'frac', 'Mod'].includes(p.name) && !freeOf(p, x)) {
    const u = p.name === 'Mod' ? div(p.args[0]!, p.args[1]!) : p.args[0]!, l = lambdify(x, u), lo = a.toNumber(), hi = b.toNumber();
    if (!Number.isFinite(lo) || !Number.isFinite(hi)) return undefined;
    const vals = Array.from({ length: 401 }, (_, i) => l(lo + ((hi - lo) * i) / 400)).filter(Number.isFinite), mn = Math.ceil(Math.min(...vals) - 1e-9), mx = Math.floor(Math.max(...vals) + 1e-9);
    if (mx - mn > 300) return undefined;
    for (let k = mn; k <= mx; k++) { const z = zerosIn(sub(u, int(k)), x, a, b); if (!z) return undefined; for (const r of z) m.set(r.key, r); }
  }
  const r = [...m.values()];
  return r.every(isNumeric) ? uniq(r) : r;
}
const uniq = (r: Expr[]): Expr[] => r.map(e => [e, e.toNumber()] as const).sort((p, q) => p[1] - q[1]).filter((p, i, l) => i === 0 || p[1] - l[i - 1]![1] > 1e-12).map(p => p[0]);
hooks.ops.kinks = (f: Expr, x: Sym) => { try { return kinks(realify(f, x), x)?.filter(isNumeric); } catch { return undefined; } };
/** Real zeros of g, exactly, inside [a, b] (all of them when no range is given). */
export function zerosIn(g: Expr, x: Sym, a?: Expr, b?: Expr): Expr[] | undefined {
  if (!g.free.has(x.key)) return [];
  const lo = a ? a.toNumber() : -Infinity, hi = b ? b.toNumber() : Infinity, inside = (r: Expr) => { if (!isNumeric(r)) return true; const v = r.toNumber(); return v >= lo - 1e-13 * (1 + Math.abs(lo)) && v <= hi + 1e-13 * (1 + Math.abs(hi)); };
  const [n] = X(() => { const q = asFrac(g); return tuple(...q); })?.args ?? [g], p = X(() => { const q = polyIn(n!, x); return q && tuple(...q); });
  if (p) { const c = [...p.args]; const r = polyRoots(c, { implicit: true, x }); if (!r.complete) return undefined; return r.roots.map(t => t[0]).filter(z => !isNumeric(z) || B.isZero(evalfC(z, 60)?.im ?? B.ZERO)).filter(inside); }
  const f1 = (hooks.ops.solveFamilies?.(g, x) as { base: Expr; period?: Expr }[] | undefined);
  if (f1) {
    const out: Expr[] = [];
    for (const { base, period } of f1) {
      if (!isNumeric(base)) return undefined;
      const v = evalfC(base, 60); if (!v || !B.isZero(v.im)) continue;
      if (!period) { if (inside(base)) out.push(base); continue; }
      if (!Number.isFinite(lo) || !Number.isFinite(hi)) return undefined;
      const P = Math.abs(period.toNumber()), b0 = base.toNumber(); if ((hi - lo) / P > 2000) return undefined;
      for (let k = Math.ceil((lo - b0) / P - 1e-9); k <= Math.floor((hi - b0) / P + 1e-9); k++) out.push(add(base, mul(int(period.toNumber() > 0 ? k : -k), period)));
    }
    return uniq(out);
  }
  return undefined;
}
/** Replace switching functions by the branch active at the numeric point m. */
function resolveAt(f: Expr, x: Sym, m: number, stepsOnly = false): Expr {
  const env = new Map([[x.key, B.C(B.fromNumber(m))]]), v = (e: Expr): number => { const r = lambdify(x, e)(m); if (Number.isNaN(r)) throw new NotNumeric('branch'); return r; };
  const go = (p: Expr): Expr => {
    if (!p.free.has(x.key)) return p;
    if (stepsOnly && !(p.kind === 'func' && ['floor', 'ceiling', 'frac', 'Mod'].includes(p.name))) return mapArgs(p, go);
    if (isFunc(p, 'Piecewise')) { for (const q of p.args) if (q.args[1] === True || truth(q.args[1]!, 80, env)) return go(q.args[0]!); throw new NotNumeric('branch'); }
    if (p.kind === 'func') switch (p.name) {
      case 'Abs': return v(p.args[0]!) >= 0 ? go(p.args[0]!) : neg(go(p.args[0]!));
      case 'sign': return int(Math.sign(v(p.args[0]!)));
      case 'Heaviside': return v(p.args[0]!) > 0 ? one : zero;
      case 'DiracDelta': return zero;
      case 'Max': case 'Min': { const s = p.name === 'Max' ? 1 : -1; return go(p.args.reduce((a, b) => ((v(a) - v(b)) * s >= 0 ? a : b))); }
      case 'floor': return int(Math.floor(v(p.args[0]!))); case 'ceiling': return int(Math.ceil(v(p.args[0]!)));
      case 'frac': return sub(go(p.args[0]!), int(Math.floor(v(p.args[0]!))));
      case 'Mod': return sub(go(p.args[0]!), mul(p.args[1]!, int(Math.floor(v(div(p.args[0]!, p.args[1]!))))));
    }
    return mapArgs(p, go);
  };
  return go(f);
}

// ===========================================================================
// Definite integrals
// ===========================================================================
class Diverges extends Error { readonly value: Expr; constructor(v: Expr) { super('divergent'); this.value = v; } }
function definite(f0: Expr, x: Sym, a: Expr, b: Expr): Anti {
  if (same(a, b)) return zero;
  if (!f0.free.has(x.key)) return f0 === zero ? zero : mul(f0, sub(b, a));
  const cmp = compareNum(a, b);
  if (cmp !== undefined && cmp > 0) { const r = definite(f0, x, b, a); return r && neg(r); }
  if (a === noo && b === oo || same(a, neg(b))) { const g = subs(f0, x, neg(x)); if (isZeroExpr(add(f0, g), true) && oddOnGrid(f0, x)) { if (a !== noo && !singular(f0, x, a, b).length && converges(f0, x, a, b) || a === noo && absConv(f0, x)) return zero; } }
  let f = realify(f0, x);
  // delta functions
  if (has(f, 'DiracDelta')) return delta(f, x, a, b);
  const numericEnds = isNumeric(a) || isInfinite(a) ? isNumeric(b) || isInfinite(b) : false;
  let pieces: [Expr, Expr, Expr][] = [[f, a, b]];
  if (switching(f, x).length || ['floor', 'ceiling', 'frac', 'Mod'].some(n => has(f, n))) {
    if (!numericEnds) { const p = periodicOrSymbolic(f, x, a, b); if (p) return p; return undefined; }
    let ks = kinks(f, x, a, b)?.filter(k => (compareNum(k, a) ?? 0) > 0 && (compareNum(k, b) ?? 0) < 0);
    if (!ks) { const r = infiniteSteps(f, x, a, b); if (r) return r; return undefined; }
    const e = [a, ...ks, b];
    pieces = e.slice(1).map((r, i) => { const l = e[i]!, m = l === noo && r === oo ? 0 : l === noo ? r.toNumber() - 1 : r === oo ? l.toNumber() + 1 : (l.toNumber() + r.toNumber()) / 2; return [resolveAt(f, x, m), l, r]; });
  }
  const vals: Expr[] = [];
  for (const [g, l, r] of pieces) { const v = X(() => smooth(g, x, l, r)); if (!v) return undefined; vals.push(v); }
  return add(...vals);
}
/** Guard against piecewise functions that are odd only for some sample points. */
const oddOnGrid = (f: Expr, x: Sym): boolean => { if (f.free.size > 1) return !switching(f, x).length; const h = lambdify(x, f); for (let t = 0.013; t < 40; t *= 1.21) { const s = h(t) + h(-t); if (Math.abs(s) > 1e-9 * (1 + Math.abs(h(t)))) return false; } return true; };
const converges = (f: Expr, x: Sym, a: Expr, b: Expr): boolean => { if (!isNumeric(a) || f.free.size > 1) return ![...preorder(f)].some(p => isPow(p) && isNeg(p.exp) && !freeOf(p.base, x)); const h = lambdify(x, f), hi = b.toNumber(), [, e] = quadSplit(t => Math.abs(h(t)), 0, hi); return e < 1e-6; };
const absConv = (f: Expr, x: Sym): boolean => { if (f.free.size > 1) return false; const h = lambdify(x, f), [v, e] = quadSplit(t => Math.abs(h(t)), 0, Infinity); return Number.isFinite(v) && e < 1e-6 * (1 + v); };
function delta(f: Expr, x: Sym, a: Expr, b: Expr): Anti {
  const g = ex(f), out: Expr[] = [];
  for (const t of addTerms(g)) {
    const d = mulFactors(t).find(p => isFunc(p, 'DiracDelta')) as Func | undefined;
    if (!d) { const r = definite(t, x, a, b); if (!r) return undefined; out.push(r); continue; }
    const l = linear(d.args[0]!, x), rest = div(t, d); if (!l) return undefined;
    const p = cancel(neg(div(l[0], l[1]))), k = d.args[1] && isInt(d.args[1]) ? Number(d.args[1].p) : 0; let h = rest; for (let i = 0; i < k; i++) h = neg(div(D(h, x), l[1]));
    const v = mul(subs(h, x, p), inv(Abs(l[1]))), lo = compareNum(p, a), hi = compareNum(p, b);
    if (lo !== undefined && hi !== undefined) out.push(lo > 0 && hi < 0 ? v : lo === 0 || hi === 0 ? div(v, two) : zero);
    else if (a === noo && b === oo) out.push(v); else out.push(mul(v, sub(func('Heaviside', sub(p, a)), func('Heaviside', sub(p, b)))));
  }
  return add(...out);
}
/** One symbolic kink of a linear switching function. */
function periodicOrSymbolic(f: Expr, x: Sym, a: Expr, b: Expr): Anti { const F = anti(f, x, 0); if (!F || has(F, 'floor')) return undefined; return X(() => sub(limit(F, x, b, '-'), limit(F, x, a, '+'))); }
function infiniteSteps(_f: Expr, _x: Sym, _a: Expr, _b: Expr): Anti { return undefined; }

const F64 = (e: Expr): number => (e === oo ? Infinity : e === noo ? -Infinity : e.toNumber());
/** Numerical reference value of a parameter-free integral, if it can be trusted. */
function reference(f: Expr, x: Sym, a: Expr, b: Expr, cuts: number[] = []): number | undefined {
  if (f.free.size > 1 || !(isNumeric(a) || isInfinite(a)) || !(isNumeric(b) || isInfinite(b))) return undefined;
  const h = lambdify(x, f), lo = F64(a), hi = F64(b);
  if (!cuts.length) cuts = singular(f, x, a, b).filter(isNumeric).map(p => p.toNumber());
  // reject non-integrable singularities: (x - s) f(x) must tend to zero
  for (const s of new Set([...cuts, lo, hi].filter(Number.isFinite))) for (const sg of [1, -1]) {
    if ((sg > 0 && s >= hi) || (sg < 0 && s <= lo)) continue;
    const g = (d: number) => Math.abs(d * h(s + sg * d)), u = g(1e-4 * (1 + Math.abs(s))), w = g(1e-9 * (1 + Math.abs(s)));
    if (w > 1e-12 && w > 0.5 * u) return undefined;
  }
  const [v, e] = quadSplit(h, lo, hi, cuts);
  if (Number.isFinite(v) && e < 1e-7 * (1 + Math.abs(v))) return v;
  return undefined;
}
function smooth(f: Expr, x: Sym, a: Expr, b: Expr): Anti {
  if (f === zero) return zero;
  if (!f.free.has(x.key)) return mul(f, sub(b, a));
  const inf = isInfinite(a) || isInfinite(b), t0 = X(() => definiteTable(f, x, a, b)), okRef = () => reference(f, x, a, b);
  let ref: number | undefined | null = null; const getRef = () => (ref === null ? (ref = okRef()) : ref);
  const check = (v: Anti): Anti => {
    if (!v || v === nan) return undefined;
    const r = getRef();
    if (r === undefined) return v;
    if (isInfinite(v)) return undefined;
    const z = evalfC(v, 60); if (!z) return v;
    return Math.abs(B.toNumber(z.re) - r) <= 1e-6 * (1 + Math.abs(r)) && Math.abs(B.toNumber(z.im)) <= 1e-6 * (1 + Math.abs(r)) ? v : undefined;
  };
  if (t0) { const v = check(t0); if (v) return v; }
  budget = 300; const F = anti(f, x, 0);
  if (F && !has(F, 'Piecewise') || F && has(F, 'Piecewise')) {
    const v = X(() => newtonLeibniz(f, F!, x, a, b, getRef));
    if (v === nan || (v && isInfinite(v))) { if (getRef() === undefined) return v; }
    else { const w = check(v); if (w) return w; }
  }
  void inf;
  // f(x) + f(a+b-x) is sometimes much simpler
  if (!inf) { const g = X(() => simplify(add(f, subs(f, x, sub(add(a, b), x))))); if (g && countOps(g) < countOps(f)) { const r = g.free.has(x.key) ? (countOps(g) * 2 < countOps(f) * 1.5 ? X(() => definite(g, x, a, b)) : undefined) : mul(g, sub(b, a)); const v = check(r && div(r, two)); if (v) return v; } }
  return check(X(() => residues(f, x, a, b)));
}
/** F(b) - F(a) with one-sided limits, singularities of f and jumps of F accounted for. */
function newtonLeibniz(f: Expr, F: Expr, x: Sym, a: Expr, b: Expr, getRef: () => number | undefined): Anti {
  const lim = (p: Expr, d: string): Expr => {
    if (!isInfinite(p)) { const v = X(() => subs(F, x, p)); if (v && isNumeric(v) && isContinuousAt(F, x, p) && evalfC(v, 53)) return v; if (v && !isNumeric(p) && !has(v, zoo) && !has(v, nan) && !has(v, oo) && !has(v, noo)) return v; }
    const l = limit(F, x, p, d); if (has(l, 'Limit')) throw new NoSeries('limit'); if (has(l, 'AccumBounds')) throw new Diverges(l); return l;
  };
  let total: Expr;
  try {
    total = sub(lim(b, '-'), lim(a, '+'));
    // integrand singularities strictly inside
    const inside = (p: Expr) => (compareNum(p, a) ?? 0) > 0 && (compareNum(p, b) ?? 0) < 0, done = new Set<string>();
    if (f.free.size === 1) for (const p of singular(f, x, a, b).filter(inside)) {
      // a pole of order >= 1 inside the interval: the integral diverges
      const h = lambdify(x, f), s0 = p.toNumber(), at = (d: number) => d * h(s0 + d), [l, r2] = [at(-1e-7), at(1e-7)], [l0, r0] = [at(-1e-4), at(1e-4)];
      if (isNumeric(p) && Math.abs(r2) > 0.5 * Math.abs(r0) && Math.abs(l) > 0.5 * Math.abs(l0) && Math.abs(r2) > 1e-9) return l < 0 === r2 > 0 ? (r2 > 0 ? oo : noo) : nan;
      done.add(p.key); total = add(total, lim(p, '-'), neg(lim(p, '+'))); if (total === nan) return nan; }
    const r = getRef();
    if (r !== undefined && !isInfinite(total)) {
      const z = evalfC(total, 53);
      if (z && Math.abs(B.toNumber(z.re) - r) > 1e-6 * (1 + Math.abs(r))) for (const p of singular(F, x, a, b).filter(inside)) if (!done.has(p.key)) { const j = sub(lim(p, '-'), lim(p, '+')); if (!numericallyZero(j)) total = add(total, j); }
    } else if (f.free.size > 1) for (const p of X(() => tuple(...singular(F, x, a, b).filter(p => isNumeric(p) && inside(p))))?.args ?? []) total = add(total, sub(lim(p, '-'), lim(p, '+')));
  } catch (e) { if (e instanceof Diverges) return undefined; throw e; }
  return total;
}
function isContinuousAt(F: Expr, x: Sym, p: Expr): boolean { const v = p.toNumber(), h = lambdify(x, F); if (!Number.isFinite(v)) return false; const c = evalfC(subs(F, x, p), 53); if (!c) return false; const d = 1e-7 * (1 + Math.abs(v)); const w = (t: number) => { try { return evalfC(subs(F, x, add(p, S(t))), 53); } catch { return undefined; } }; void h; const l = w(-d), r = w(d); return [l, r].every(z => z !== undefined && Math.abs(B.toNumber(z.re) - B.toNumber(c.re)) < 1e-3 * (1 + Math.abs(B.toNumber(c.re))) && Math.abs(B.toNumber(z.im) - B.toNumber(c.im)) < 1e-3); }
/** Points where the expression may be singular or jump: poles, branch points, tan poles. */
function singular(f: Expr, x: Sym, a: Expr, b: Expr): Expr[] {
  const gs = new Map<string, Expr>(), put = (g: Expr) => { if (!freeOf(g, x)) gs.set(g.key, g); };
  for (const p of preorder(f)) {
    if (freeOf(p, x)) continue;
    if (isPow(p) && !freeOf(p.base, x)) { const [c] = coeffMul(p.exp); if (isRat(c) && c.p < 0n) put(p.base); if (isRat(p.exp) && !isInt(p.exp)) put(p.base); }
    if (p.kind === 'func') {
      const u = p.args[0]!;
      if (p.name === 'tan' || p.name === 'sec') put(cos(u));
      if (p.name === 'cot' || p.name === 'csc') put(sin(u));
      if (['log', 'Ei', 'Ci', 'loggamma', 'coth', 'csch', 'sign', 'acot'].includes(p.name)) put(u);
      if (p.name === 'log' && !freeOf(u, x)) { const [, i] = hooks.ops.reIm!(u); if (i !== zero && !has(i, 'im')) put(i); }
      if (['asin', 'acos', 'atanh', 'acosh'].includes(p.name)) { put(sub(u, one)); put(add(u, one)); }
      if (['atan', 'acot', 'polylog'].includes(p.name)) { const [, d] = X(() => tuple(...asFrac(toSinCos(u))))?.args ?? []; if (d) put(d); }
    }
  }
  const m = new Map<string, Expr>();
  for (const g of gs.values()) { const z = X(() => { const r = zerosIn(g, x, a, b); return r && tuple(...r); }); if (z) for (const r of z.args) m.set(r.key, r); }
  const r = [...m.values()];
  return r.every(isNumeric) ? uniq(r) : r;
}
/** Known improper integrals with symbolic parameters. */
function definiteTable(f: Expr, x: Sym, a: Expr, b: Expr): Anti {
  if (a === noo && b === zero) return definiteTable(subs(f, x, neg(x)), x, zero, oo);
  if (a === noo && b === oo) {
    const [c, g] = split1(f, x), es = mulFactors(g).filter(p => isPow(p) && p.base === E), q = es.length === 1 ? polyIn((es[0] as any).exp, x) : undefined;
    if (q?.length === 3) {
      const p = neg(q[2]!), rest = div(g, es[0]!), pr = polyIn(rest, x), trigF = mulFactors(rest).find(t => isFunc(t, 'cos') || isFunc(t, 'sin')) as Func | undefined;
      const wrap = (v: Expr) => cond(mul(c, v), p, f, x, a, b), mean = div(q[1]!, mul(two, p));
      if (isNeg(p)) return pr ? oo : undefined;
      const base = mul(sqrt(pi), pow(p, rat(-1, 2)), exp(add(q[0]!, div(pow(q[1]!, two), mul(int(4), p)))));
      if (pr) { // moments of a Gaussian
        const sft = polyIn(ex(subs(rest, x, add(x, mean))), x)!; let s: Expr = zero, m: Expr = one;
        for (let k = 0; k < sft.length; k += 2) { s = add(s, mul(sft[k]!, m)); m = mul(m, div(int(k + 1), mul(two, p))); }
        return wrap(mul(base, s));
      }
      if (trigF && same(trigF, rest) && q[1] === zero) { const l = linear(trigF.args[0]!, x); if (l) return wrap(mul(base, exp(neg(div(pow(l[1], two), mul(int(4), p)))), func(trigF.name, l[0]))); }
    }
    return undefined;
  }
  if (a === zero && b === one) { // Beta integrals
    const [c, g] = split1(f, x); let s: Expr = one, t: Expr = one, lg = 0;
    for (const p of mulFactors(g)) { const [bb, n] = isPow(p) ? [p.base, p.exp] : [p, one]; if (!freeOf(n, x)) return undefined; if (bb === x) s = add(s, n); else if (same(bb, sub(one, x))) t = add(t, n); else if (isFunc(bb, 'log') && bb.args[0] === x && isInt(n) && n.p > 0n) lg = Number(n.p); else return undefined; }
    if (isRat(s) && isRat(t) && isInt(s) && isInt(t) && !lg && s.p > 0n && t.p > 0n) return undefined;
    if (s === one && t === one && !lg) return undefined;
    if (lg > 3 || (isPos(s) === false || isPos(t) === false)) return lg > 3 ? undefined : isNumeric(s) && isNumeric(t) ? undefined : t === one && !lg ? func('Piecewise', tuple(div(c, s), Gt(re(s), zero)), tuple(oo, True)) : undefined;
    const z = dummy('z', { positive: true }); let v: Expr = t === one ? inv(z) : div(mul(gamma(z), gamma(t)), gamma(add(z, t))); for (let i = 0; i < lg; i++) v = D(v, z);
    return mul(c, subs(v, z, s));
  }
  if (a !== zero || b !== oo) return undefined;
  const [c, g] = split1(f, x); let s: Expr = one, lg = 0, e: Expr | undefined, den: [Expr, Expr] | undefined, tg: Func | undefined;
  for (const p of mulFactors(g)) {
    const [bb, n] = isPow(p) ? [p.base, p.exp] : [p, one];
    if (bb === E) { if (e) e = add(e, n); else e = n; continue; }
    if (!freeOf(n, x)) return undefined;
    if (bb === x) s = add(s, n);
    else if (isFunc(bb, 'log') && bb.args[0] === x && isInt(n) && n.p > 0n && n.p < 4n) lg = Number(n.p);
    else if ((isFunc(bb, 'sin') || isFunc(bb, 'cos')) && n === one && !tg) tg = bb;
    else if (isAdd(bb) && !den) den = [bb, neg(n)];
    else return undefined;
  }
  const z = dummy('z', { positive: true }), dlog = (v: Expr): Expr => { for (let i = 0; i < lg; i++) v = D(v, z); return subs(v, z, s); };
  if (e && !den) {
    const q = polyIn(e, x); if (!q) return undefined;
    const k = q.length - 1;
    if (k >= 1 && q.slice(1, k).every(t => t === zero)) {
      const p = neg(q[k]!);
      if (!tg) { if (isNeg(p)) return undefined; const v = dlog(mul(rat(1, k), pow(p, neg(div(z, int(k)))), gamma(div(z, int(k))))), okS = isPos(s) || (is(s, 'real') === undefined && !isNumeric(s)); if (!okS) return undefined; const r = mul(c, exp(q[0]!), v); return isPos(s) ? cond(r, p, f, x, a, b) : cond(r, p, f, x, a, b, Gt(re(s), zero)); }
      if (k === 1 && !lg && isPos(p) && isPos(s)) { const l = linear(tg.args[0]!, x); if (!l || l[0] !== zero || !isReal(l[1]) && isNumeric(l[1])) return undefined; const w = l[1], r2 = add(pow(p, two), pow(w, two)); if (isInt(s)) { const m = pow(add(p, neg(mul(I, w))), neg(s)), [u, v] = hooks.ops.reIm!(m); if (!has(u, 're')) return mul(c, exp(q[0]!), gamma(s), together(tg.name === 'cos' ? u : v)); } return mul(c, exp(q[0]!), gamma(s), pow(r2, neg(div(s, two))), func(tg.name, mul(s, atan(div(w, p))))); }
    }
    return undefined;
  }
  if (tg && !e && !den && !lg) { const l = linear(tg.args[0]!, x); if (!l || l[0] !== zero || !isPos(l[1])) return undefined; const w = l[1], lo = tg.name === 'sin' ? none : zero; if (!isRat(s) || rcmp(s, lo) <= 0 || rcmp(s, one) >= 0) return undefined; if (s === zero) return mul(c, div(pi, two)); return mul(c, gamma(s), pow(w, neg(s)), func(tg.name, div(mul(pi, s), two))); }
  if (den && !e && !tg) { // x^(s-1) / (u + v x^n)^m
    const q = X(() => { const p = polyIn(den![0], x); return p && tuple(...p); })?.args, m = den[1];
    if (q && q.length >= 2 && q.slice(1, -1).every(t => t === zero) && isPos(q[0]!) && isPos(q[q.length - 1]!) && isPos(m)) {
      const n = q.length - 1, u = q[0]!, v = q[n]!, t = div(s, int(n)); if (!isPos(s) || !isPos(sub(m, t))) return undefined;
      const zt = div(z, int(n)), r = m === one ? div(pi, sin(mul(pi, zt))) : div(mul(gamma(zt), gamma(sub(m, zt))), gamma(m));
      return mul(c, dlog(mul(rat(1, n), pow(u, sub(zt, m)), pow(v, neg(zt)), r)));
    }
  }
  if (den && e && !tg) { // x^(s-1) e^{..}/(e^{p x} -+ 1): Bose/Fermi integrals
    return undefined;
  }
  if (den && !tg && isPos(s) && !lg && !e) { // x^(s-1)/(exp(p x) +- 1)
    const ts = addTerms(den[0]), k = ts.find(t => freeOf(t, x)), g1 = ts.find(t => !freeOf(t, x)), l = g1 && isPow(g1) && g1.base === E ? linear(g1.exp, x) : undefined;
    if (ts.length === 2 && den[1] === one && l && l[0] === zero && isPos(l[1])) { if (k === none && isPos(sub(s, one))) return mul(c, gamma(s), zeta(s), pow(l[1], neg(s))); if (k === one) return mul(c, s === one ? log(two) : mul(sub(one, pow(two, sub(one, s))), gamma(s), zeta(s)), pow(l[1], neg(s))); }
  }
  return undefined;
}
/** Attach the convergence condition re(p) > 0 when it is not implied by assumptions. */
const cond = (v: Expr, p: Expr, f: Expr, x: Sym, a: Expr, b: Expr, more: Expr = True): Expr => { const c = And(isPos(p) ? True : Gt(re(p), zero), more); return c === True ? v : func('Piecewise', tuple(v, c), tuple(new Func('Integral', [f, tuple(x, a, b)]), True)); };
/** Residue calculus for R(x), R(x)cos(p x), R(x)sin(p x) over the real line. */
function residues(f: Expr, x: Sym, a: Expr, b: Expr): Anti {
  let k: Expr = one;
  if (a === zero && b === oo) { if (!isZeroExpr(sub(f, subs(f, x, neg(x))), true)) return undefined; k = half; } else if (a !== noo || b !== oo) return undefined;
  const t = mulFactors(f).find(p => isFunc(p, 'cos') || isFunc(p, 'sin')) as Func | undefined, R = t ? div(f, t) : f, l = t ? linear(t.args[0]!, x) : ([zero, zero] as [Expr, Expr]);
  if (!l || !isRationalIn(R, x) || (t && !isPos(l[1]) )) return undefined;
  const q = ratIn(R, x); if (!q || q[0].length - q[1].length > (t ? -1 : -2) + 0) return undefined;
  const rs = polyRoots(q[1]); if (!rs.complete) return undefined;
  const g = mul(R, exp(mul(I, t ? t.args[0]! : zero))); let s: Expr = zero;
  for (const [z, m] of rs.roots) {
    const v = hooks.ops.reIm!(z)[1] as Expr;
    if (v === zero) return undefined; // pole on the axis
    if (!isPos(v)) { if (isNeg(v)) continue; return undefined; }
    if (m === 1) { const dq = uDiff(q[1]); s = add(s, div(mul(subsPoly(q[0], z), exp(mul(I, t ? subs(t.args[0]!, x, z) : zero))), subsPoly(dq, z))); } else s = add(s, residue(g, x, z));
  }
  const [u, v] = hooks.ops.reIm!(ex(mul(two, pi, I, s))) as [Expr, Expr];
  return mul(k, simplify(t && t.name === 'sin' ? v : u));
}

// ===========================================================================
// Public interface
// ===========================================================================
export type Limits = ExprLike | readonly [ExprLike] | readonly [ExprLike, ExprLike] | readonly [ExprLike, ExprLike, ExprLike];
const parseLim = (l: any): Expr => { if (Array.isArray(l)) return tuple(...l.map(S)); const e = S(l); return isFunc(e, 'Tuple') ? e : tuple(e); };
export const Integral = (f: ExprLike, ...l: Limits[]): Expr => new Func('Integral', [S(f), ...l.map(parseLim)]);
function tidy(e: Expr): Expr { const s = isNumeric(e) ? simplify(e) : e; return countOps(s) <= countOps(e) ? s : e; }
/** Combine terms sharing a transcendental factor: x*exp(x) - exp(x) -> (x - 1)*exp(x). */
function present(F: Expr, x: Sym): Expr {
  if (!isAdd(F)) return F;
  const m = new Map<string, [Expr, Expr[]]>();
  for (const t of F.args) { const k = mul(...mulFactors(t).filter(g => !freeOf(g, x) && isPow(g) && g.base === E)), h = m.get(k.key); if (h) h[1].push(div(t, k)); else m.set(k.key, [k, [div(t, k)]]); }
  return add(...[...m.values()].map(([k, r]) => { if (k === one || r.length === 1) return mul(add(...r), k); const c = X(() => factor(add(...r))) ?? add(...r); return mul(c, k); }));
}
/**
 * integrate(f, x), integrate(f, [x, a, b]), integrate(f, x, y), ...
 * Returns an unevaluated Integral when no verified closed form is found.
 */
export function integrate(f0: ExprLike, ...lims: Limits[]): Expr {
  const f = S(f0);
  try { return withTimeLimit(integrationSettings.timeout, () => integrateCore(f, lims)); } catch (e) {
    if (!(e instanceof TimeLimitError)) throw e;
    return Integral(f, ...(lims.length ? lims : [f.freeSymbols[0]!]));
  }
}
function integrateCore(f0: Expr, lims: Limits[]): Expr {
  let f = S(f0);
  if (!lims.length) { const v = f.freeSymbols; if (v.length !== 1) throw new TypeError('specify the integration variable'); lims = [v[0]!]; }
  for (const l0 of lims) {
    const l = parseLim(l0), v = l.args[0]!;
    if (!isSym(v)) throw new TypeError(`${v} is not a valid integration variable`);
    if (isFunc(f, 'Integral')) { f = new Func('Integral', [f.args[0]!, ...f.args.slice(1), l]); continue; }
    if (l.args.length === 1) { memo.clear(); budget = 500; const r = X(() => anti(f, v, 0)); f = r ? present(ex2(r), v) : partial(f, v, l); }
    else {
      const [, a, b] = l.args.length === 3 ? l.args as [Expr, Expr, Expr] : [v, zero, l.args[1]!];
      memo.clear(); budget = 500;
      const g = X(() => definite(f, v, a!, b!)) ?? X(() => { const t = addTerms(ex(f)); if (t.length < 2) return undefined; const r = t.map(u => definite(u, v, a!, b!)); return r.every(Boolean) ? add(...(r as Expr[])) : undefined; });
      f = g && !(g === nan && false) ? tidy(g) : new Func('Integral', [f, tuple(v, a!, b!)]);
    }
  }
  return f;
}
const ex2 = (e: Expr) => (isMul(e) && isAdd(e.args[e.args.length - 1]!) && e.args.every(a => isRat(a) || isAdd(a)) ? ex(e) : e);
/** Integrate the terms that can be done, keep the rest as an Integral. */
function partial(f: Expr, v: Sym, l: Expr): Expr {
  const [c, g] = split1(f, v), ts = addTerms(ex(g));
  if (ts.length > 1) { const rs = ts.map(t => anti(t, v, 0)); if (rs.some(Boolean)) return mul(c, add(...rs.filter(Boolean) as Expr[], new Func('Integral', [add(...ts.filter((_, i) => !rs[i])), l]))); }
  return mul(c, new Func('Integral', [g, l]));
}
hooks.ops.integrate = integrate;
export { False, Eq, acosh, acos, erfc, floor, log as ln, radd, rdiv, half as _half, isNonneg, degree, uMul, uTrim, fact, polygamma, quadB };
