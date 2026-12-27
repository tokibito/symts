/** Simplification: simplify, trigsimp, powsimp, logcombine, gammasimp, radsimp, sqrtdenest, nsimplify. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Num, type Rat, S, Func, E, I, Mul, Pow, add, addTerms, babs, baseExp, coeffMul, div, exp, expand, func, half, hooks, iPiCoeff, int, inv, isAdd, isFunc, isInt, isMul, isNonneg, isNum, isNumeric, isPos, isPow, isRat, isReal, mapArgs, mul, mulFactors, neg, none, nsgn, one, pi, pow, radd, rat, rcmp, rdiv, rfloor, rmul, rneg, same, sqrt, structural, sub, transform, two, zero, has, couldExtractMinus, dummy, subs, cbrt, zoo, nan, oo, noo, E as Euler, preorder, defs, expandLog,
} from './core.ts';
import { evalfC, isZeroExpr, numericallyZero } from './evalf.ts';
import { Eq, cos, sin, gamma, factorial, isRel, sinh, cosh, tan, tanh, log, Abs, floor } from './functions.ts';
import { asFrac, cancel, factor, fromMP, gcdTerms, mpDiv, mpGcd, reduceFrac, toPolys, together, NotPolynomial } from './polys.ts';
import { compareExpr } from './printer.ts';

/** Rough expression size, close to SymPy's count_ops. */
export function countOps(e: Expr): number {
  switch (e.kind) {
    case 'rat': return (e.q !== 1n ? 1 : 0) + (e.p < 0n ? 1 : 0);
    case 'add': return e.args.reduce((s, a) => s + countOps(a), 0) + e.args.length - 1 - e.args.filter(a => couldNegTerm(a)).length;
    case 'mul': {
      let n = 0, cnt = 0;
      for (const a of e.args) { if (a === none) { n += 1; continue; } if (isPow(a) && isInt(a.exp) && a.exp.p < 0n) { n += countOps(inv(a)); cnt++; continue; } if (isRat(a) && babs(a.p) === 1n) { n += a.p < 0n ? 1 : 0; cnt++; continue; } n += countOps(a); cnt++; }
      return n + Math.max(0, cnt - 1);
    }
    case 'pow': return e.base === E ? (e.exp === one ? 0 : 1 + countOps(e.exp)) : e.exp === half ? 1 + countOps(e.base) : 1 + countOps(e.base) + countOps(e.exp);
    case 'func': return (e.name === 'Tuple' ? 0 : 1) + e.args.reduce((s, a) => s + countOps(a), 0);
    default: return 0;
  }
}
const couldNegTerm = (a: Expr) => { const [c] = coeffMul(a); return nsgn(c) < 0; };
/** Tie-breaking measure: operations, then printed length. */
const cost = (e: Expr): number => countOps(e) + e.toString().length / 1000;
const best = (...xs: (Expr | undefined)[]): Expr => { let b: Expr | undefined, c = Infinity; for (const x of xs) if (x) { const k = cost(x); if (k < c) { b = x; c = k; } } return b!; };
const attempt = (f: () => Expr): Expr | undefined => { try { return f(); } catch (e) { if (e instanceof RangeError || e instanceof NotPolynomial) return undefined; throw e; } };

// ---- powers and logarithms ----------------------------------------------------------
export function powsimp(e: ExprLike, o: { force?: boolean; deep?: boolean } = {}): Expr {
  return transform(S(e), x => {
    if (!isMul(x)) return x;
    const by = new Map<string, [Expr, Expr[]]>();
    for (const f of x.args) { const [b, p] = isRat(f) ? [f, one] : baseExp(f); const h = by.get(b.key); if (h) h[1].push(p); else by.set(b.key, [b, [p]]); }
    let ch = false;
    const ps: [Expr, Expr][] = [];
    // merge a rational coefficient that is a power of an existing integer base
    for (const [b, es] of by.values()) {
      if (isRat(b) && es.length === 1 && es[0] === one) {
        const t = [...by.values()].find(([b2, e2]) => isInt(b2) && b2.p > 1n && !same(b2, b) && !e2.every(isRat));
        if (t && isInt(t[0])) { let c = b, k = 0; const p = t[0].p; while (c.p % p === 0n && c.p) { c = rat(c.p / p, c.q); k++; } while (c.q % p === 0n) { c = rat(c.p, c.q / p); k--; } if (k) { t[1].push(int(k)); if (c !== one) ps.push([c, one]); ch = true; continue; } }
      }
      ps.push([b, es as any]);
    }
    const m: [Expr, Expr][] = ps.map(([b, es]) => (Array.isArray(es) ? (es.length > 1 && (ch = true), [b, add(...(es as Expr[]))]) : [b, es]));
    // common symbolic exponents: x**a*y**a -> (x*y)**a for nonnegative bases
    const ex = new Map<string, [Expr, Expr[], Expr[]]>();
    for (const [b, p] of m) { const ok = b !== E && !isRat(p) && (o.force || isNonneg(b)); const h = ex.get(p.key) ?? [p, [], []]; h[ok ? 1 : 2].push(b); ex.set(p.key, h); }
    const out: Expr[] = [];
    for (const [p, good, rest] of ex.values()) { if (good.length > 1) ch = true; if (good.length) out.push(good.length > 1 ? new Pow(mul(...good), p) : pow(good[0]!, p)); for (const b of rest) out.push(pow(b, p)); }
    return ch ? mul(...out) : x;
  });
}
export function expandLogs(e: ExprLike, force = false): Expr { return transform(S(e), x => (isFunc(x, 'log') ? expandLog(x.args[0]!, force) : x)); }
export function logcombine(e: ExprLike, force = false): Expr {
  const ok = (x: Expr) => force || isPos(x);
  return transform(S(e), x => {
    if (isAdd(x)) {
      const logs: Expr[] = [], rest: Expr[] = [], groups = new Map<string, [Expr, Expr[]]>();
      for (const t of x.args) {
        const fs = mulFactors(t), ls = fs.filter(f => isFunc(f, 'log') && ok(f.args[0]!));
        if (ls.length !== 1) { rest.push(t); continue; }
        const c = div(t, ls[0]!), a = ls[0]!.args[0]!;
        if (isRat(c) || (force && isReal(c))) logs.push(pow(a, c));
        else { const [k, r] = coeffMul(c), h = groups.get(r.key); if (h) h[1].push(pow(a, k)); else groups.set(r.key, [r, [pow(a, k)]]); }
      }
      return add(...rest, logs.length ? log(mul(...logs)) : zero, ...[...groups.values()].map(([r, l]) => mul(r, log(mul(...l)))));
    }
    if (isMul(x)) { const [c, r] = coeffMul(x); if (isFunc(r, 'log') && isRat(c) && ok(r.args[0]!)) return log(pow(r.args[0]!, c)); }
    return x;
  });
}

// ---- radicals ------------------------------------------------------------------------------
/** Denest square roots of the form sqrt(a + b*sqrt(c)). */
export function sqrtdenest(e: ExprLike): Expr {
  return transform(S(e), x => {
    if (!isPow(x) || !isRat(x.exp) || x.exp.q !== 2n || !isAdd(x.base) || !isNumeric(x.base)) return x;
    const b = expand(x.base);
    const [r, s] = split2(b);
    if (!s) return x;
    const d2 = expand(sub(pow(r, two), pow(s, two))), d = sqrt(d2);
    if (d2.kind !== 'rat' || d2.p < 0n || (!isRat(d) && !isRat(div(d, pow2rad(r) ?? one)))) return x;
    const u = sqrt(div(add(r, d), two)), v = sqrt(div(sub(r, d), two)), c = add(u, isPos(s) ? v : neg(v));
    if (countOps(c) > countOps(sqrt(b)) + 3 || !isPos(r)) return x;
    const res = isPos(c) ? c : neg(c);
    return numericallyZero(sub(res, sqrt(b))) ? pow(res, int(x.exp.p)) : x;
  });
}
const pow2rad = (r: Expr): Expr | undefined => (isRat(r) ? one : isPow(coeffMul(r)[1]) ? coeffMul(r)[1] : undefined);
/** Split r + s with r rational (or the first radical) and s = b*sqrt(c). */
function split2(b: Expr): [Expr, Expr | undefined] {
  const ts = addTerms(b);
  if (ts.length !== 2) return [b, undefined];
  const [p, q] = ts as [Expr, Expr];
  const radical = (t: Expr) => { const [c, r] = coeffMul(t); return isRat(c) && isPow(r) && isRat(r.base) && isRat(r.exp) && r.exp.q === 2n; };
  if (isRat(p) && radical(q)) return [p, q];
  if (isRat(q) && radical(p)) return [q, p];
  return [b, undefined];
}
/** Rationalise denominators containing square roots. */
export function radsimp(e: ExprLike): Expr {
  const x = S(e);
  const go = (x: Expr): Expr => {
    if (isMul(x) || isPow(x)) {
      const den = mulFactors(x).filter(f => isPow(f) && isInt(f.exp) && f.exp.p < 0n && isAdd(f.base) && [...preorder(f.base)].some(t => isPow(t) && isRat(t.exp) && t.exp.q === 2n));
      if (!den.length) return x;
      const num = div(x, mul(...den)), [n, d] = conj(expand(num), expand(inv(mul(...den))));
      return isAdd(n) && isRat(d) ? expand(mul(n, inv(d))) : mul(n, inv(d));
    }
    return x;
  };
  return transform(x, go);
}
function conj(n: Expr, d: Expr): [Expr, Expr] {
  for (let g = 0; g < 6; g++) {
    if (!isAdd(d)) { return reduceSimple(n, d); }
    const r = [...preorder(d)].find(t => isPow(t) && isRat(t.exp) && t.exp.q === 2n && addTerms(d).some(u => mulFactors(u).includes(t)));
    if (!r) break;
    const a: Expr[] = [], b: Expr[] = [];
    const rb = (r as Pow).base;
    for (const t of addTerms(d)) if (mulFactors(t).some(f => isPow(f) && same(f.base, rb) && isRat(f.exp) && f.exp.q === 2n)) b.push(t); else a.push(t);
    const cj = sub(add(...a), add(...b));
    n = expand(mul(n, cj)); d = expand(mul(d, cj));
  }
  return reduceSimple(n, d);
}
const reduceSimple = (n: Expr, d: Expr): [Expr, Expr] => { const x = gcdTerms(n), [c, r] = coeffMul(x), [k, s] = coeffMul(gcdTerms(d)); if (!isRat(c) || !isRat(k)) return [n, d]; const q = rdiv(c, k); return [mul(int(q.p), r), mul(int(q.q), s)]; };
hooks.ops.radsimp = radsimp;
/** Normal form for numeric coefficients in polynomial arithmetic. */
hooks.ops.numNormal = (e: Expr): Expr => {
  if (isRat(e)) return e;
  const n = numericallyZero(e);
  if (n) return zero;
  const [a, b] = asFrac(e);
  const r = mul(a, inv(b));
  return countOps(r) <= countOps(e) + 4 ? r : e;
};

// ---- gamma functions ---------------------------------------------------------------------------
const toGamma = (e: Expr): Expr => transform(e, x => {
  if (x.kind !== 'func') return x;
  const [a, b] = x.args as [Expr, Expr];
  switch (x.name) {
    case 'factorial': return gamma(add(a, one));
    case 'binomial': return isInt(b) ? x : div(gamma(add(a, one)), mul(gamma(add(b, one)), gamma(add(a, neg(b), one))));
    case 'beta': return div(mul(gamma(a), gamma(b)), gamma(add(a, b)));
    case 'RisingFactorial': return div(gamma(add(a, b)), gamma(a));
    case 'FallingFactorial': return div(gamma(add(a, one)), gamma(add(a, neg(b), one)));
  }
  return x;
});
export function gammasimp(e: ExprLike): Expr {
  const x = S(e), hadFact = has(x, 'factorial') || has(x, 'binomial') || has(x, 'RisingFactorial') || has(x, 'FallingFactorial');
  let g = toGamma(x);
  const args = new Map<string, Expr>();
  for (const t of preorder(g)) if (isFunc(t, 'gamma')) args.set(t.args[0]!.key, t.args[0]!);
  const classes: Expr[][] = [];
  for (const a of args.values()) { const c = classes.find(c => isInt(expand(sub(a, c[0]!)))); if (c) c.push(a); else classes.push([a]); }
  const map = new Map<string, Expr>();
  for (const c of classes) {
    const base = c.reduce((a, b) => ((expand(sub(b, a)) as Rat).p < 0n ? b : a));
    for (const a of c) { const n = (expand(sub(a, base)) as Rat).p; if (n > 60n) return x; let r = gamma(base); for (let i = 0n; i < n; i++) r = mul(r, add(base, int(i))); map.set(a.key, r); }
  }
  g = transform(g, t => (isFunc(t, 'gamma') ? map.get(t.args[0]!.key) ?? t : t));
  // Gamma(z)Gamma(1-z) reflection and duplication are left alone; combine rationally
  let r = powsimp(factorSafe(g));
  // absorb neighbours: z*gamma(z) -> gamma(z+1)
  for (let guard = 0; guard < 40; guard++) {
    let ch = false;
    r = transform(r, t => {
      if (!isMul(t)) return t;
      for (const f of t.args) { const [b, k] = baseExp(f); if (!isFunc(b, 'gamma') || !isInt(k)) continue; const z = b.args[0]!; for (const h of t.args) { const [hb, hk] = baseExp(h); if (!isInt(hk) || isRat(hb)) continue; if (same(expand(hb), z) && hk.p === k.p) { ch = true; return mul(div(div(t, f), h), pow(gamma(add(z, one)), k)); } if (same(expand(add(hb, one)), z) && hk.p === -k.p) { ch = true; return mul(div(div(t, f), h), pow(gamma(sub(z, one)), k)); } } }
      return t;
    });
    if (!ch) break;
  }
  if (hadFact) r = transform(r, t => (isFunc(t, 'gamma') ? factorial(expand(sub(t.args[0]!, one))) : t));
  return r;
}
const factorSafe = (e: Expr): Expr => attempt(() => factor(e)) ?? e;

// ---- trigonometric simplification ------------------------------------------------------------------
const circ = new Set(['sin', 'cos', 'tan', 'cot', 'sec', 'csc']), hyper = new Set(['sinh', 'cosh', 'tanh', 'coth', 'sech', 'csch']);
const hasTrig = (e: Expr) => [...preorder(e)].some(t => t.kind === 'func' && t.args.length === 1 && circ.has(t.name));
const hasHyp = (e: Expr) => [...preorder(e)].some(t => t.kind === 'func' && t.args.length === 1 && hyper.has(t.name));
export const toSinCos = (e: Expr): Expr => transform(e, x => {
  if (x.kind !== 'func' || x.args.length !== 1) return x;
  const a = x.args[0]!;
  switch (x.name) {
    case 'tan': return div(sin(a), cos(a));
    case 'cot': return div(cos(a), sin(a));
    case 'sec': return inv(cos(a));
    case 'csc': return inv(sin(a));
    case 'tanh': return div(sinh(a), cosh(a));
    case 'coth': return div(cosh(a), sinh(a));
    case 'sech': return inv(cosh(a));
    case 'csch': return inv(sinh(a));
  }
  return x;
});
/** Rewrite circular and hyperbolic functions through exponentials. */
export const toExp = (e: Expr): Expr => transform(toSinCos(e), x => {
  if (x.kind !== 'func' || x.args.length !== 1) return x;
  const a = x.args[0]!;
  switch (x.name) {
    case 'sin': return div(sub(exp(mul(I, a)), exp(neg(mul(I, a)))), mul(two, I));
    case 'cos': return div(add(exp(mul(I, a)), exp(neg(mul(I, a)))), two);
    case 'sinh': return div(sub(exp(a), exp(neg(a))), two);
    case 'cosh': return div(add(exp(a), exp(neg(a))), two);
  }
  return x;
});
/** Exponential polynomial: [coefficient, exponent] terms, exponents merged into one power of E. */
function expTerms(e: Expr): [Expr, Expr][] {
  const m = new Map<string, [Expr, Expr[]]>();
  for (const t of addTerms(expand(e, { log: false, powerBase: false }))) {
    const c: Expr[] = [], x: Expr[] = [];
    for (const f of mulFactors(t)) if (isPow(f) && f.base === E) x.push(f.exp); else c.push(f);
    const ex = expand(add(...x)), h = m.get(ex.key);
    if (h) h[1].push(mul(...c)); else m.set(ex.key, [ex, [mul(...c)]]);
  }
  return [...m.values()].map(([x, c]) => [add(...c), x] as [Expr, Expr]).filter(([c]) => c !== zero);
}
/** Turn c1*E^a + c2*E^-a pairs back into cos/sin or cosh/sinh. */
function pairUp(ts: [Expr, Expr][], hyp: boolean): Expr {
  const out: Expr[] = [], used = new Set<number>(), idx = new Map(ts.map(([, x], i) => [x.key, i]));
  ts.forEach(([c, x], i) => {
    if (used.has(i)) return;
    used.add(i);
    if (x === zero) { out.push(c); return; }
    const [re, im] = splitI(x);
    const j = idx.get(expand(neg(x)).key), d = j === undefined || used.has(j) ? zero : ts[j]![0];
    if (j !== undefined) used.add(j);
    if (re === zero) { out.push(mul(expand(add(c, d)), cos(im)), mul(expand(mul(I, sub(c, d))), sin(im))); return; }
    if (hyp && im === zero && d !== zero) { out.push(mul(expand(add(c, d)), cosh(re)), mul(expand(sub(c, d)), sinh(re))); return; }
    out.push(mul(c, exp(re), im === zero ? one : add(cos(im), mul(I, sin(im)))), d === zero ? zero : mul(d, exp(neg(re)), im === zero ? one : sub(cos(im), mul(I, sin(im)))));
  });
  return add(...out);
}
const splitI = (x: Expr): [Expr, Expr] => { const re: Expr[] = [], im: Expr[] = []; for (const t of addTerms(x)) if (mulFactors(t).includes(I)) im.push(div(t, I)); else re.push(t); return [add(...re), add(...im)]; };
/** Linear combination of sines and cosines of multiple angles (as numerator / denominator). */
export function trigLinear(e: Expr): Expr {
  const hyp = hasHyp(e), [n, d] = asFrac(expand(toExp(e), { log: false, powerBase: false }));
  const nt = expTerms(n), dt = expTerms(d);
  if (!nt.length) return zero;
  // centre the denominator so that conjugate pairs line up
  let shift: Expr = zero;
  if (dt.length === 1) shift = dt[0]![1];
  else { const xs = dt.map(t => t[1]), s = xs.find(a => xs.some(b => !same(a, b))); if (s) { let bestV: Expr = zero, bestN = -1; for (const a of xs) for (const b of xs) { const m = expand(div(add(a, b), two)), k = xs.filter(z => xs.some(w => same(expand(sub(add(z, w), mul(two, m))), zero))).length; if (k > bestN) { bestN = k; bestV = m; } } shift = bestV; } }
  const mv = (ts: [Expr, Expr][]) => ts.map(([c, x]) => [c, expand(sub(x, shift))] as [Expr, Expr]);
  const N = pairUp(mv(nt), hyp), D = pairUp(mv(dt), hyp);
  const [a, b] = reduceFrac(expand(N), expand(D));
  return mul(a, inv(b));
}
/** Rewrite with cos^2 -> 1 - sin^2 (or the reverse) and factor. */
function pythagoras(e: Expr, keep: 'sin' | 'cos'): Expr {
  const flip = (x: Expr) => transform(x, t => {
    if (!isPow(t) || !isInt(t.exp) || t.base.kind !== 'func' || (t.exp.p < 2n)) return t;
    const a = t.base.args[0]!, h = t.exp.p / 2n, r = t.exp.p % 2n;
    if (t.base.name === (keep === 'sin' ? 'cos' : 'sin')) return mul(pow(sub(one, pow(func(keep, a), two)), int(h)), r ? t.base : one);
    if (t.base.name === (keep === 'sin' ? 'cosh' : 'sinh')) return mul(pow(keep === 'sin' ? add(one, pow(sinh(a), two)) : sub(pow(cosh(a), two), one), int(h)), r ? t.base : one);
    return t;
  });
  const [n, d] = asFrac(toSinCos(e)), fl = (x: Expr) => expand(flip(x), { log: false, powerBase: false, powerExp: false });
  const [a, b] = reduceFrac(fl(n), fl(d));
  return mergeTan(factorSafe(mul(a, inv(b))));
}
/** (1-sin)(1+sin) -> cos^2, sin/cos -> tan. */
function mergeTan(e: Expr): Expr {
  return transform(e, x => {
    if (!isMul(x)) return x;
    let fs = x.args.slice() as Expr[];
    for (const f of fs) {
      const [b, k] = baseExp(f);
      if (!isAdd(b) || b.args.length !== 2) continue;
      const s = b.args.find(a => ['sin', 'cos', 'cosh'].includes((coeffMul(a)[1] as any).name)), u = b.args.find(a => isRat(a));
      if (!s || !u || (u !== one && u !== none)) continue;
      const [c, t] = coeffMul(s), nm = (t as Func).name;
      if (!isRat(c) || babs(c.p) !== 1n || c.q !== 1n) continue;
      const other = add(neg(u), s), g = fs.find(h => { const [hb, hk] = baseExp(h); return same(hk, k) && (same(hb, other) || same(hb, neg(other))); });
      if (!g) continue;
      const a = t.args[0]!, sgn = same(baseExp(g)[0], other) ? one : none; // (u+s)(s-u) = s^2-1
      const rep = nm === 'sin' ? neg(pow(cos(a), two)) : nm === 'cos' ? neg(pow(sin(a), two)) : pow(sinh(a), two);
      return mergeTan(mul(...fs.filter(h => h !== f && h !== g), pow(mul(sgn, rep), k)));
    }
    for (const [sn, cn, tn] of [['sin', 'cos', 'tan'], ['sinh', 'cosh', 'tanh']] as const)
      for (const f of fs) {
        const [b, k] = baseExp(f);
        if (!isFunc(b, sn) || !isInt(k)) continue;
        const g = fs.find(h => { const [hb, hk] = baseExp(h); return isFunc(hb, cn) && same(hb.args[0]!, b.args[0]!) && isInt(hk) && hk.p === -k.p; });
        if (g) { fs = fs.filter(h => h !== f && h !== g); fs.push(k.p > 0n || cn === 'cosh' ? pow(func(tn, b.args[0]!), k) : pow(tan(b.args[0]!), k)); }
      }
    return mul(...fs);
  });
}
/** a*cos(t) + b*sin(t) with recognised amplitude, e.g. sin(x) + cos(x) = sqrt(2) sin(x + pi/4). */
function harmonicAddition(e: Expr): Expr {
  if (!isAdd(e) || e.args.length !== 2) return e;
  const f = (t: Expr) => { const s = mulFactors(t).find(u => isFunc(u, 'sin') || isFunc(u, 'cos')) as Func | undefined; return s && { s, c: div(t, s) }; };
  let a = f(e.args[0]!), b = f(e.args[1]!);
  if (!a || !b || !same(a.s.args[0]!, b.s.args[0]!) || a.s.name === b.s.name) return e;
  if (a.s.name === 'cos') [a, b] = [b, a];
  const q = div(b.c, a.c); // sin t + q cos t
  if (!isNumeric(q) || !isReal(q)) return e;
  const phi = func('atan', q);
  if (has(phi, 'atan')) return e;
  return mul(a.c, sqrt(add(one, pow(q, two))), sin(add(a.s.args[0]!, phi)));
}
export function trigsimp(e: ExprLike): Expr {
  const x = S(e);
  if (!hasTrig(x) && !hasHyp(x)) return x;
  if (x.kind === 'func') return mapArgs(x, trigsimp);
  const y = mapArgsDeep(x);
  const lin = attempt(() => trigLinear(y));
  const cands = [y, attempt(() => cancel(y)), lin, lin && factorSafe(lin), lin && mergeTan(together(lin)), attempt(() => pythagoras(y, 'sin')), attempt(() => pythagoras(y, 'cos')), attempt(() => mergeTan(toSinCos(y))), lin && harmonicAddition(lin)];
  return best(...cands);
}
/** Simplify inside non-trigonometric function arguments first. */
const mapArgsDeep = (e: Expr): Expr => mapArgs(e, a => (a.kind === 'func' ? mapArgs(a, b => (hasTrig(b) || hasHyp(b) ? trigsimp(b) : b)) : mapArgsDeep(a)));

// ---- simplify ------------------------------------------------------------------------------------
const boolHeads = new Set(['And', 'Or', 'Not', 'Xor', 'Implies']);
export function simplify(e: ExprLike): Expr {
  const x = S(e);
  if (!x.args.length) return x;
  if (isRel(x)) return simplifyRel(x);
  if (x.kind === 'func' && boolHeads.has(x.name)) return hooks.ops.simplifyLogic ? hooks.ops.simplifyLogic(mapArgs(x, simplify)) : mapArgs(x, simplify);
  if (x.kind === 'func' && (structural.has(x.name))) return x.name === 'Integral' || x.name === 'Sum' || x.name === 'Derivative' ? mapArgs(x, a => (isFunc(a, 'Tuple') ? a : simplify(a))) : mapArgs(x, simplify);
  if (hasInexact(x)) return best(x, attempt(() => powsimp(x)));
  if (!x.free.size && isNumeric(x)) return simplifyNumeric(x);
  const y = mapArgs(x, a => (a.kind === 'func' || isPow(a) || isAdd(a) || isMul(a) ? simplifyInner(a) : a));
  if (y.kind !== 'add' && y.kind !== 'mul' && y.kind !== 'pow') return y.kind === 'func' && y.name !== (x as any).name ? simplify(y) : best(y, x);
  if (isZeroExpr(y)) return zero;
  const cands: (Expr | undefined)[] = [x, y];
  const push = (f: () => Expr) => { const r = attempt(f); if (r) cands.push(r); return r; };
  const c = push(() => cancel(y)) ?? y;
  push(() => powsimp(y));
  const t = push(() => together(y));
  if (t) push(() => cancel(t));
  if (size(c) < 400) push(() => mergeSign(factor(c)));
  push(() => powsimp(c));
  push(() => gcdTerms(c, true));
  if (has(y, 'gamma') || has(y, 'factorial') || has(y, 'binomial') || has(y, 'beta') || has(y, 'RisingFactorial')) { const g = push(() => gammasimp(y)); if (g) push(() => expand(g)); }
  if (has(y, 'log')) { const l = push(() => logcombine(y)); if (l) push(() => cancel(l)); push(() => cancel(expandLogs(y))); }
  if (hasTrig(y) || hasHyp(y)) { const s = trigsimp(best(...cands)); cands.push(s, trigsimp(y)); push(() => cancel(s)); push(() => powsimp(s)); }
  if ([...preorder(y)].some(p => isPow(p) && p.base === E)) { const s = push(() => expToHyp(c)); if (s) push(() => trigsimp(s)); push(() => powsimp(expand(y))); push(() => expToHyp(expand(y))); const [n, d] = asFrac(y); if (d !== one) push(() => { const a = expToHyp(powsimp(expand(n))), b = expToHyp(powsimp(expand(d))); return div(a, b); }); }
  if ([...preorder(y)].some(p => isPow(p) && isRat(p.exp) && !isInt(p.exp))) { push(() => radsimp(sqrtdenest(y))); push(() => radsimp(c)); push(() => gcdTerms(expand(y))); }
  const r = best(...cands);
  return r;
}
const size = (e: Expr): number => 1 + e.args.reduce((s, a) => s + size(a), 0);
const hasInexact = (e: Expr): boolean => e.kind === 'float' || e.args.some(hasInexact);
const simplifyInner = (e: Expr): Expr => (e.kind === 'func' ? (structural.has(e.name) ? simplify(e) : mapArgs(e, simplify)) : isPow(e) ? mapArgs(e, simplify) : simplify(e));
const mergeSign = (e: Expr) => e;
/** (E^a + E^-a) -> 2 cosh(a) when it shortens the expression. */
function expToHyp(e: Expr): Expr {
  return transform(e, x => {
    if (!isAdd(x)) return x;
    const ts = expTerms(x), im = ts.some(([, p]) => splitI(p)[1] !== zero);
    return best(x, pairUp(ts, !im), im ? pairUp(ts, true) : undefined);
  });
}
function simplifyNumeric(x: Expr): Expr {
  const v = evalfC(x, 60);
  if (!v) return mapArgs(x, simplify);
  if (B.cisZero(v)) return zero;
  if (B.isZero(v.im)) { const n = B.nint(v.re); if (B.cisZero(evalfC(sub(x, int(n)), 200) ?? B.C1)) return int(n); }
  const y = mapArgs(x, a => (a.args.length ? simplifyNumericArg(a) : a));
  const e = attempt(() => expand(y)) ?? y, d = attempt(() => sqrtdenest(radsimp(y))) ?? y;
  const c = [x, y, e, d, attempt(() => expand(d)), attempt(() => radsimp(expand(sqrtdenest(y)))), attempt(() => cancel(y)), attempt(() => gcdTerms(e, true)), attempt(() => logcombine(y)), attempt(() => powsimp(y)), attempt(() => factorSafe(e))];
  if ([...preorder(y)].some(p => isPow(p) && p.base === E && iPiCoeff(p.exp))) c.push(attempt(() => expand(transform(y, p => (isPow(p) && p.base === E && iPiCoeff(p.exp) ? add(cos(div(p.exp, I)), mul(I, sin(div(p.exp, I)))) : p)))));
  if (has(y, 'gamma')) c.push(attempt(() => gammasimp(y)));
  const r = best(...c), q = identifyQuadratic(x, v);
  return q ? best(r, q) : r;
}
const simplifyNumericArg = (a: Expr): Expr => (isNumeric(a) ? simplifyNumeric(a) : simplify(a));
/** Recognise sums of nested radicals that are secretly quadratic, e.g. Cardano results. */
function identifyQuadratic(x: Expr, v: B.BC): Expr | undefined {
  if (![...preorder(x)].some(t => isPow(t) && isRat(t.exp) && !isInt(t.exp) && isAdd(t.base))) return undefined;
  if (!B.isZero(v.im)) return undefined;
  const w = evalfC(x, 260);
  if (!w || !B.isZero(w.im)) return undefined;
  const c = lllRelation([B.ONE, w.re, B.mul(w.re, w.re, 260)], 220, 1n << 40n);
  if (!c) return undefined;
  const [a0, a1, a2] = c as [bigint, bigint, bigint];
  if (!a2) return a1 ? rat(-a0, a1) : undefined;
  const D = sqrt(int(a1 * a1 - 4n * a0 * a2));
  for (const s of [D, neg(D)]) { const r = expand(div(add(int(-a1), s), int(2n * a2))); if (numericallyZero(sub(r, x))) return r; }
  return undefined;
}
function simplifyRel(x: Func): Expr {
  const [a, b] = x.args.map(simplify) as [Expr, Expr], r = func(x.name, a, b);
  if (!isRel(r)) return r;
  if (x.name === 'Eq' || x.name === 'Ne') { const d = isZeroExpr(sub(a, b)); if (d) return func(x.name, zero, zero); }
  return r;
}
hooks.ops.simplify = simplify;

// ---- nsimplify ---------------------------------------------------------------------------------------
/** Small integer relation between real numbers through LLL reduction. */
export function lllRelation(v: B.BF[], bits: number, maxC: bigint): bigint[] | undefined {
  const n = v.length, W = bits, b: bigint[][] = v.map((x, i) => [...Array.from({ length: n }, (_, j) => (i === j ? 1n : 0n)), B.nint(B.ldexp(x, W))]);
  const dot = (x: bigint[], y: bigint[]) => x.reduce((s, a, i) => s + a * y[i]!, 0n);
  // exact integral LLL (de Weger)
  const d: bigint[] = [1n], lam: bigint[][] = Array.from({ length: n }, () => Array(n).fill(0n));
  for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) { let u = dot(b[i]!, b[j]!); for (let k = 0; k < j; k++) u = (d[k + 1]! * u - lam[i]![k]! * lam[j]![k]!) / d[k]!; if (j < i) lam[i]![j] = u; else d[i + 1] = u; }
  const near = (a: bigint, q: bigint) => { const t = 2n * a + q, m = 2n * q; return t >= 0n ? t / m : -((-t + m - 1n) / m); };
  const red = (k: number, l: number) => { const q = near(lam[k]![l]!, d[l + 1]!); if (!q) return; for (let i = 0; i <= n; i++) b[k]![i]! -= q * b[l]![i]!; lam[k]![l]! -= q * d[l + 1]!; for (let i = 0; i < l; i++) lam[k]![i]! -= q * lam[l]![i]!; };
  for (let k = 1, it = 0; k < n && it < 20000; it++) {
    red(k, k - 1);
    if (4n * d[k + 1]! * d[k - 1]! < 3n * d[k]! * d[k]! - 4n * lam[k]![k - 1]! ** 2n) {
      [b[k], b[k - 1]] = [b[k - 1]!, b[k]!];
      for (let j = 0; j < k - 1; j++) [lam[k]![j], lam[k - 1]![j]] = [lam[k - 1]![j]!, lam[k]![j]!];
      const l = lam[k]![k - 1]!, B1 = (d[k - 1]! * d[k + 1]! + l * l) / d[k]!;
      for (let i = k + 1; i < n; i++) { const t = lam[i]![k]!; lam[i]![k] = (d[k + 1]! * lam[i]![k - 1]! - l * t) / d[k]!; lam[i]![k - 1] = (B1 * t + l * lam[i]![k]!) / d[k + 1]!; }
      d[k] = B1; k = Math.max(1, k - 1);
    } else { for (let l = k - 2; l >= 0; l--) red(k, l); k++; }
  }
  const r = b.reduce((p, q) => (dot(q, q) < dot(p, p) ? q : p)), c = r.slice(0, n);
  return c.every(x => babs(x) <= maxC) && babs(r[n]!) <= maxC * BigInt(4 * n) ? c : undefined;
}
/** Find a simple exact form for a number. */
export function nsimplify(e: ExprLike, consts: ExprLike[] = [], digits?: number): Expr {
  const x = S(e);
  if (x.free.size || !isNumeric(x)) return mapArgs(x, a => nsimplify(a, consts, digits));
  const flt = x.kind === 'float' ? x.digits : 30, dg = digits ?? Math.min(flt, 15), bits = Math.floor(dg * 3.32) - 3, v = evalfC(x, Math.max(bits + 20, 60));
  if (!v) return x;
  const one1 = (r: B.BF): Expr => {
    if (B.isZero(r)) return zero;
    const close = (c: Expr) => { const w = evalfC(c, bits + 20); return !!w && B.isZero(w.im) && B.mag(B.sub(w.re, r, bits + 20)) <= B.mag(r) - bits + 2; };
    const q = bestRational(r, bits), ok = (c: Rat, lim = 1n << BigInt(Math.floor(bits / 2.6))) => babs(c.p) < lim && c.q < lim;
    if (q && ok(q)) return q;
    const cs = consts.map(S);
    if (cs.length) {
      const vals = [r, B.ONE, ...cs.map(c => evalfC(c, bits + 20)!.re)], rel = lllRelation(vals, bits, 1n << BigInt(Math.floor((bits * 0.8) / vals.length)));
      if (rel && rel[0]) { const c = div(add(int(rel[1]!), ...cs.map((k, i) => mul(int(rel[i + 2]!), k))), int(-rel[0]!)); if (close(c)) return c; }
    }
    for (const c of [pi, E, sqrt(pi), div(one, pi), log(two), cbrt(two)] as Expr[]) { const w = evalfC(c, bits + 20)!.re, t = bestRational(B.div(r, w, bits + 20), bits); if (t && ok(t, 1n << BigInt(Math.floor(bits / 3.2)))) return mul(t, c); }
    const rel = lllRelation([B.ONE, r, B.mul(r, r, bits + 20)], bits, 1n << BigInt(Math.floor(bits / 4)));
    if (rel && rel[2]) { const [a, b, c] = rel as [bigint, bigint, bigint], D = sqrt(int(b * b - 4n * a * c)); for (const s of [D, neg(D)]) { const t = expand(div(add(int(-b), s), int(2n * c))); if (close(t)) return t; } }
    return q ?? x;
  };
  return add(one1(v.re), mul(I, B.isZero(v.im) ? zero : one1(v.im)));
}
function bestRational(r: B.BF, bits: number): Rat | undefined {
  let [p0, q0, p1, q1] = [0n, 1n, 1n, 0n], x = r;
  for (let i = 0; i < 200; i++) {
    const a = B.floor(x);
    [p0, q0, p1, q1] = [p1, q1, a * p1 + p0, a * q1 + q0];
    const c = B.fromRat(p1, q1, bits + 30), d = B.sub(c, r, bits + 30);
    if (B.isZero(d) || B.mag(d) <= B.mag(r) - bits) return rat(p1, q1);
    const f = B.sub(x, B.fromInt(a), bits + 60);
    if (B.isZero(f)) return rat(p1, q1);
    x = B.div(B.ONE, f, bits + 60);
  }
  return undefined;
}

// ---- rewriting ----------------------------------------------------------------------------------------
/** `rewrite(e, 'exp')`, also 'sin', 'cos', 'sincos', 'tan', 'gamma', 'log', 'Piecewise'. */
export function rewrite(e: ExprLike, target: string): Expr {
  const x = S(e);
  const t2 = (a: Expr) => tan(div(a, two));
  switch (target) {
    case 'exp': return toExp(x);
    case 'sincos': return toSinCos(x);
    case 'gamma': return toGamma(x);
    case 'factorial': return transform(toGamma(x), t => (isFunc(t, 'gamma') ? factorial(sub(t.args[0]!, one)) : t));
    case 'tan': return transform(toSinCos(x), t => (isFunc(t, 'sin') ? div(mul(two, t2(t.args[0]!)), add(one, pow(t2(t.args[0]!), two))) : isFunc(t, 'cos') ? div(sub(one, pow(t2(t.args[0]!), two)), add(one, pow(t2(t.args[0]!), two))) : t));
    case 'sin': return transform(toSinCos(x), t => (isFunc(t, 'cos') ? sin(add(t.args[0]!, div(pi, two))) : t));
    case 'cos': return transform(toSinCos(x), t => (isFunc(t, 'sin') ? cos(sub(t.args[0]!, div(pi, two))) : t));
    case 'log': return transform(x, t => {
      const a = t.args[0]!;
      if (isFunc(t, 'asinh')) return log(add(a, sqrt(add(pow(a, two), one))));
      if (isFunc(t, 'acosh')) return log(add(a, mul(sqrt(sub(a, one)), sqrt(add(a, one)))));
      if (isFunc(t, 'atanh')) return div(sub(log(add(one, a)), log(sub(one, a))), two);
      if (isFunc(t, 'atan')) return mul(div(I, two), sub(log(sub(one, mul(I, a))), log(add(one, mul(I, a)))));
      if (isFunc(t, 'asin')) return neg(mul(I, log(add(mul(I, a), sqrt(sub(one, pow(a, two)))))));
      if (isFunc(t, 'acos')) return add(div(pi, two), mul(I, log(add(mul(I, a), sqrt(sub(one, pow(a, two)))))));
      return t;
    });
    case 'Piecewise': return toPiecewise(x);
    case 'floor': return transform(x, t => (isFunc(t, 'Mod') ? sub(t.args[0]!, mul(t.args[1]!, floor(div(t.args[0]!, t.args[1]!)))) : isFunc(t, 'ceiling') ? neg(floor(neg(t.args[0]!))) : isFunc(t, 'frac') ? sub(t.args[0]!, floor(t.args[0]!)) : t));
  }
  throw new TypeError(`unknown rewrite target ${target}`);
}
export function toPiecewise(x: Expr): Expr {
  const pw = (...p: [Expr, Expr][]) => func('Piecewise', ...p.map(([a, c]) => new Func('Tuple', [a, c]))), T = Eq(zero, zero);
  return transform(x, t => {
    const a = t.args[0]!;
    if (isFunc(t, 'Abs')) return pw([a, func('Ge', a, zero)], [neg(a), T]);
    if (isFunc(t, 'sign')) return pw([one, func('Gt', a, zero)], [none, func('Lt', a, zero)], [zero, T]);
    if (isFunc(t, 'Heaviside')) return pw([zero, func('Lt', a, zero)], [t.args[1] ?? half, func('Le', a, zero)], [one, T]);
    if (isFunc(t, 'Max') || isFunc(t, 'Min')) return t.args.slice(1).reduce((p, q) => pw([p, func(t.name === 'Max' ? 'Ge' : 'Le', p, q)], [q, T]), a);
    return t;
  });
}
export { fromMP, mpDiv, mpGcd, toPolys, compareExpr, Euler, Mul, rcmp, rfloor, rmul, rneg, radd, dummy, subs, zoo, nan, oo, noo, tanh, Abs, defs, couldExtractMinus, type Num };
hooks.ops.rewrite = rewrite; hooks.ops.countOps = countOps;
