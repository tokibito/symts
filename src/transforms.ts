/** Laplace transforms, Fourier series and Taylor based helpers. */
import { type Expr, type ExprLike, type Sym, S, E, Func, I, add, addTerms, diff, div, dummy, exp, expand, freeOf, func, has, hooks, int, inv, isFunc, isInt, isNeg, isNumeric, isPow, isRat, isSym, mul, mulFactors, neg, one, pow, subs, two, zero, pi, is, isAdd, tuple, sub } from './core.ts';
import { Heaviside, cos, gamma, sin, factorial } from './functions.ts';
import { cancel, factor, partials, polyIn, ratIn, uExpr } from './polys.ts';
import { integrate } from './integrate.ts';
import { anySqrt, polyRoots } from './roots.ts';
import { simplify, countOps } from './simplify.ts';

const lin = (e: Expr, x: Sym): [Expr, Expr] | undefined => { const p = polyIn(e, x); return p && p.length === 2 ? [p[0]!, p[1]!] : undefined; };
/** One-sided Laplace transform (valid for Re(s) large enough); unevaluated when unknown. */
export function laplaceTransform(f0: ExprLike, t0: ExprLike, s0: ExprLike): Expr {
  const f = expand(S(f0), { log: false }), t = S(t0) as Sym, s = S(s0); if (!isSym(t)) throw new TypeError('expected a symbol');
  const one1 = (g: Expr): Expr => {
    const c: Expr[] = [], fs: Expr[] = []; for (const h of mulFactors(g)) (freeOf(h, t) ? c : fs).push(h);
    return mul(...c, core(fs));
  };
  const core = (fs: Expr[]): Expr => {
    if (!fs.length) return inv(s);
    const take = (h: Expr) => fs.filter(x => x !== h);
    const e = fs.find(h => isPow(h) && h.base === E && lin(h.exp, t)) as any;
    if (e) { const [b, a] = lin(e.exp, t)!; return mul(exp(b), subs(core(take(e)), s, sub(s, a))); }
    const d = fs.find(h => isFunc(h, 'DiracDelta')) as Func | undefined;
    if (d) { const l = lin(d.args[0]!, t); if (l) { const p = neg(div(l[0], l[1])); return isNeg(p) ? zero : mul(exp(neg(mul(s, p))), subs(mul(...take(d)), t, p), inv(func('Abs', l[1]))); } }
    const H = fs.find(h => isFunc(h, 'Heaviside')) as Func | undefined;
    if (H) { const l = lin(H.args[0]!, t); if (l && l[1] === one) { const p = neg(l[0]); return isNeg(p) || p === zero ? core(take(H)) : mul(exp(neg(mul(p, s))), laplaceTransform(subs(mul(...take(H)), t, add(t, p)), t, s)); } }
    const p = fs.find(h => h === t || (isPow(h) && h.base === t)) as any;
    if (p) { const n: Expr = p === t ? one : p.exp, r = take(p); if (!r.length) return is(add(n, one), 'positive') || !isNumeric(n) ? div(isInt(n) ? factorial(n) : gamma(add(n, one)), pow(s, add(n, one))) : un(fs); if (isInt(n) && n.p > 0n) { let F = core(r); for (let i = 0n; i < n.p; i++) F = neg(diff(F, s)); return simplify(F); } }
    if (fs.length === 1 && fs[0]!.kind === 'func' && fs[0]!.args.length === 1) {
      const l = lin(fs[0]!.args[0]!, t); if (l) { const [b, a] = l, q = add(pow(s, two), pow(a, two)), h = sub(pow(s, two), pow(a, two)); switch ((fs[0] as Func).name) { case 'sin': return div(add(mul(a, cos(b)), mul(s, sin(b))), q); case 'cos': return div(sub(mul(s, cos(b)), mul(a, sin(b))), q); case 'sinh': if (b === zero) return div(a, h); break; case 'cosh': if (b === zero) return div(s, h); } }
    }
    if (fs.length === 1 && isFunc(fs[0]!, 'Derivative')) { const y = fs[0].args[0]!, l = fs[0].args[1]!, n = Number((l.args[1] as any).p); if (same0(l.args[0]!, t) && fs[0].args.length === 2) { let r = mul(pow(s, int(n)), un([y])); for (let i = 0; i < n; i++) r = sub(r, mul(pow(s, int(n - 1 - i)), i ? new Func('Subs', [new Func('Derivative', [y, tuple(t, int(i))]), t, zero]) : subs(y, t, zero))); return r; } }
    const u = dummy('s', { positive: true }), v = integrate(mul(...fs, exp(neg(mul(u, t)))), [t, zero, hooks.parse('oo')]); if (!has(v, 'Integral') && !has(v, 'Piecewise')) return subs(v, u, s);
    const g = expand(mul(...fs), { trig: true }); if (isAdd(g)) return add(...addTerms(g).map(one1));
    return un(fs);
  };
  const un = (fs: Expr[]) => new Func('LaplaceTransform', [mul(...fs), t, s]);
  const r = add(...addTerms(f).map(one1)), c = has(r, 'LaplaceTransform') ? r : simplify(r); return countOps(c) <= countOps(r) ? c : r;
}
const same0 = (a: Expr, b: Expr) => a.key === b.key;
/** Inverse Laplace transform of rational functions with optional exp(-a s) delays, for t > 0. */
export function inverseLaplaceTransform(F0: ExprLike, s0: ExprLike, t0: ExprLike): Expr {
  const s = S(s0) as Sym, t = S(t0), F = S(F0), out: Expr[] = [];
  for (const term of addTerms(expand(F, { mul: true, log: false, multinomial: false }))) {
    const e = mulFactors(term).find(h => isPow(h) && h.base === E && !freeOf(h, s)) as any; let delay: Expr = zero, G = term, k: Expr = one;
    if (e) { const l = lin(e.exp, s); if (!l) return new Func('InverseLaplaceTransform', [F, s, t]); delay = neg(l[1]); k = exp(l[0]); G = div(term, e); }
    const u = dummy('t', { positive: true }), g = invRat(G, s, u); if (!g) return new Func('InverseLaplaceTransform', [F, s, t]);
    out.push(delay === zero ? mul(k, subs(g, u, t)) : mul(k, subs(g, u, sub(t, delay)), Heaviside(sub(t, delay))));
  }
  const r = add(...out), c = simplify(r); return countOps(c) <= countOps(r) ? c : r;
}
function invRat(G: Expr, s: Sym, t: Sym): Expr | undefined {
  const pw = mulFactors(G).find(h => isPow(h) && h.base === s && isRat(h.exp) && !isInt(h.exp)) as any;
  if (pw) { const c = div(G, pw); return freeOf(c, s) && isNeg(pw.exp) ? mul(c, div(pow(t, sub(neg(pw.exp), one)), gamma(neg(pw.exp)))) : undefined; }
  const r = ratIn(G, s); if (!r) return undefined; const [q, ps] = partials(r[0], r[1], s), out: Expr[] = [];
  q.forEach((c, i) => out.push(mul(c, i ? func('DiracDelta', t, int(i)) : func('DiracDelta', t))));
  for (const [n, f, k] of ps) {
    if (f.length === 2) { const a = neg(div(f[0]!, f[1]!)); out.push(mul(div(n[0]!, pow(f[1]!, int(k))), pow(t, int(k - 1)), inv(factorial(k - 1)), exp(mul(a, t)))); continue; }
    if (f.length === 3 && k === 1) { const a = f[2]!, h = div(f[1]!, mul(two, a)), w2 = cancel(sub(div(f[0]!, a), pow(h, two))), [n0, n1] = [div(n[0]!, a), div(n[1] ?? zero, a)], ng = isNeg(w2), w = ng ? hooks.ops.sqrtE!(neg(w2)) : anySqrt(w2), C = func(ng ? 'cosh' : 'cos', mul(w, t)), Z = func(ng ? 'sinh' : 'sin', mul(w, t)); out.push(mul(exp(neg(mul(h, t))), add(mul(n1, C), mul(div(sub(n0, mul(n1, h)), w), Z)))); continue; }
    // residues at the roots
    const rs = polyRoots(f); if (!rs.complete) return undefined; const N = uExpr(n, s), z = dummy('z'); let sum: Expr = zero;
    for (const [p] of rs.roots) { let g = cancel(div(mul(N, pow(sub(s, p), int(k))), pow(uExpr(f, s), int(k)))); g = mul(g, exp(mul(s, z))); for (let i = 1; i < k; i++) g = diff(g, s); sum = add(sum, div(subs(subs(g, s, p), z, t), factorial(k - 1))); }
    out.push(simplify(hooks.ops.reIm!(expand(sum))[0]));
  }
  return add(...out);
}
hooks.ops.sqrtE = (e: Expr) => pow(e, div(one, two));
/** Partial sum of the Fourier series of f on [a, b] with n harmonics. */
export function fourierSeries(f0: ExprLike, [x0, a0, b0]: [ExprLike, ExprLike, ExprLike], n = 3): Expr {
  const f = S(f0), x = S(x0), a = S(a0), b = S(b0), L = sub(b, a), out: Expr[] = [div(integrate(f, [x, a, b]), L)];
  for (let k = 1; k <= n; k++) { const w = div(mul(int(2 * k), pi, x), L); for (const T of [cos(w), sin(w)]) out.push(mul(div(mul(two, integrate(mul(f, T), [x, a, b])), L), T)); }
  return add(...out);
}
export { I, factor };
