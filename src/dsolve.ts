/** Ordinary differential equations. */
import {
  type Expr, type ExprLike, type Rat, type Sym, S, E, Func, I, add, addTerms, derivative, diff, div, dummy, exp, expand, freeOf, func, has, hooks, int, inv, isAdd, isFunc, isInt, isMul, isPow, isSym, mul, mulFactors, neg, one, pow, preorder, same, sqrt, sub, subs, symbol, transform, tuple, two, zero, isNumeric, isRat, isPos,
} from './core.ts';
import { Eq, cos, log, sin } from './functions.ts';
import { cancel, polyIn, factor, uExpr } from './polys.ts';
import { polyRoots } from './roots.ts';
import { integrate } from './integrate.ts';
import { SolveError, solve, solveSystem } from './solve.ts';
import { countOps, powsimp, simplify, trigsimp } from './simplify.ts';
import { solveLinear } from './linalg.ts';
import { isZeroExpr } from './evalf.ts';

export class OdeError extends Error {}
const ex = (e: Expr) => expand(e, { log: false, powerBase: false });
const C = (i: number) => symbol(`C${i}`);
const integ = (f: Expr, x: Sym): Expr => { const r = integrate(f, x); if (has(r, 'Integral')) throw new OdeError(`cannot integrate ${f}`); return r; };
/** exp of an integral, valid up to a constant factor: log|u| may be replaced by log u. */
const expInt = (f: Expr, x: Sym): Expr => simplify(exp(expand(integ(f, x), { log: false })));
export interface OdeOptions { /** Initial conditions: [[x0, y0], ...] for y, y', ... at x0. */ ics?: { x: ExprLike; values: ExprLike[] } }
/**
 * Solve an ODE for y(x). Returns Eq(y(x), solution) (several for nonlinear equations,
 * or an implicit equation when y cannot be isolated).
 */
export function dsolve(eq0: ExprLike, y0?: ExprLike, o: OdeOptions = {}): Expr | Expr[] {
  const e0 = S(eq0), eq = isFunc(e0, 'Eq') ? sub(e0.args[0]!, e0.args[1]!) : e0;
  const y = y0 === undefined ? ([...preorder(eq)].find(p => isFunc(p, 'Derivative'))?.args[0] as Expr | undefined) : S(y0);
  if (!y || y.kind !== 'func' || y.args.length !== 1 || !isSym(y.args[0]!)) throw new TypeError('dsolve needs a function y(x)');
  const x = y.args[0] as Sym, Y: Sym[] = [dummy('y')], g0 = ex(eq); let n = 0;
  for (const p of preorder(g0)) if (isFunc(p, 'Derivative') && same(p.args[0]!, y)) n = Math.max(n, Number((p.args[1]!.args[1] as Rat).p));
  if (!n) throw new OdeError('the equation contains no derivative');
  for (let i = 1; i <= n; i++) Y.push(dummy(`y${i}`));
  const go = (e: Expr): Expr => (same(e, y) ? Y[0]! : isFunc(e, 'Derivative') && same(e.args[0]!, y) ? Y[Number((e.args[1]!.args[1] as Rat).p)]! : e.args.length ? e.args.map(go).some((a, i) => a !== e.args[i]) ? rebuildLike(e, e.args.map(go)) : e : e);
  const F = go(g0), sols = core(F, Y, n, x);
  let out: Expr[] = sols.map(s => (isFunc(s, 'Eq') ? subs(s, Y[0]!, y) : Eq(y, tidy(s))));
  if (o.ics) out = applyIcs(out, y, x, o.ics);
  return out.length === 1 ? out[0]! : out;
}
const rebuildLike = (e: Expr, a: Expr[]): Expr => hooks.ops.rebuild!(e, a);
const tidy = (s: Expr): Expr => { const c = [s, simplify(s), powsimp(s)]; return c.reduce((a, b) => (countOps(b) < countOps(a) ? b : a)); };
function applyIcs(eqs: Expr[], y: Expr, x: Sym, ics: NonNullable<OdeOptions['ics']>): Expr[] {
  const out: Expr[] = [], x0 = S(ics.x);
  for (const e of eqs) {
    if (!isFunc(e, 'Eq') || !same(e.args[0]!, y)) { const c = solve(subs(subs(sub(e.args[0]!, e.args[1]!), y, S(ics.values[0]!)), x, x0), C(1)); for (const v of c) out.push(subs(e, C(1), v)); continue; }
    let r = e.args[1]!; const cs = r.freeSymbols.filter(s => /^C\d+$/.test(s.name)), conds: Expr[] = []; let d = r;
    for (const v of ics.values) { conds.push(sub(simplify(subs(d, x, x0)), S(v))); d = diff(d, x); }
    let sols: Record<string, Expr>[]; try { sols = solveSystem(conds, cs); } catch (err) { if (err instanceof SolveError) continue; throw err; }
    for (const s of sols) { let q = r; for (const c of cs) if (s[c.name]) q = subs(q, c, s[c.name]!); const t = Eq(y, tidy(q)); if (!out.some(z => same(z, t))) out.push(t); }
  }
  if (!out.length) throw new OdeError('the initial conditions cannot be satisfied');
  return out;
}
/** Solutions as expressions in x (or implicit Eq in x and y). */
function core(F: Expr, Y: Sym[], n: number, x: Sym): Expr[] {
  const lin = linearCoeffs(F, Y); // F = sum a_i(x) y^(i) + g(x)
  if (lin) {
    const { a, g } = lin;
    if (n === 1) return [firstLinear(cancel(div(a[0]!, a[1]!)), cancel(neg(div(g, a[1]!))), x)];
    const q = a.map(c => cancel(div(c, a[n]!)));
    if (q.every(c => freeOf(c, x))) return [constCoeff(q, cancelT(neg(div(g, a[n]!))), x)];
    if (a[0] === zero) { const Z = Y.slice(1), G = subs(F, Y[0]!, zero), s = core(G, Z, n - 1, x); return s.map(u => { const v = shiftC(u); return add(C(1), integ(v, x)); }); }
    // Cauchy-Euler: a_i = c_i x^i
    const e = q.map((c, i) => cancel(mul(c, pow(x, int(n - i))))); if (e.every(c => freeOf(c, x))) return [cauchyEuler(e, cancelT(neg(div(g, a[n]!))), x, n)];
    if (n === 2) { const r = reduction(q, neg(div(g, a[2]!)), x); if (r) return [r]; }
    throw new OdeError('no method for this linear equation');
  }
  if (n === 1) return firstOrder(F, Y[0]!, Y[1]!, x);
  if (n === 2) {
    if (freeOf(F, Y[0]!)) { const s = core(F, Y.slice(1), 1, x); return s.map(u => { if (isFunc(u, 'Eq')) throw new OdeError('implicit intermediate solution'); return add(C(2), integ(u, x)); }); }
    if (freeOf(F, x)) { // y'' = p dp/dy
      const p = dummy('p'), dp = dummy('dp'), G = subs(subs(F, Y[2]!, mul(p, dp)), Y[1]!, p), s = core(G, [p, dp], 1, Y[0]!), out: Expr[] = [];
      for (const u of s) for (const v of isFunc(u, 'Eq') ? solve(sub(u.args[0]!, u.args[1]!), p) : [u]) { if (v === zero) continue; const w = integ(simplify(inv(v)), Y[0]!); const im = Eq(w, add(x, C(2))); out.push(...explicit(im, Y[0]!)); }
      if (out.length) return out;
    }
  }
  throw new OdeError('no method is implemented for this equation');
}
const cancelT = (e: Expr): Expr => { const c = cancel(e); return countOps(c) < countOps(e) ? c : ex(e); };
/** Rename C1.. to C2.. */
const shiftC = (e: Expr): Expr => { for (let i = 9; i >= 1; i--) e = subs(e, C(i), C(i + 1)); return e; };
function linearCoeffs(F: Expr, Y: Sym[]): { a: Expr[]; g: Expr } | undefined {
  const a: Expr[] = Y.map(() => zero), g: Expr[] = [];
  for (const t of addTerms(ex(F))) { const fs = mulFactors(t), i = fs.map(f => Y.findIndex(v => same(v, f))).filter(k => k >= 0); if (!i.length) { if (Y.some(v => !freeOf(t, v))) return undefined; g.push(t); continue; } if (i.length > 1) return undefined; const c = div(t, Y[i[0]!]!); if (Y.some(v => !freeOf(c, v))) return undefined; a[i[0]!] = add(a[i[0]!]!, c); }
  return a[a.length - 1] === zero ? undefined : { a, g: add(...g) };
}
/** y' + p y = q */
function firstLinear(p: Expr, q: Expr, x: Sym): Expr { const m = expInt(p, x); if (q === zero) return mul(C(1), inv(m)); return div(add(C(1), integ(simplify(mul(m, q)), x)), m); }
/** Real fundamental system of a constant coefficient equation. */
function fundamental(c: Expr[], x: Sym): Expr[] {
  const r = polyRoots(c, { implicit: true, x: dummy('r') }); if (!r.complete) throw new OdeError('characteristic equation not solvable');
  const out: Expr[] = [], seen = new Set<string>();
  for (const [z, m] of r.roots) {
    if (seen.has(z.key)) continue;
    const [u, v] = hooks.ops.reIm!(z) as [Expr, Expr], real = v === zero || has(v, 'im') || !isNumeric(z) && !mulFactors(z).includes(I) && !has(z, I);
    for (let k = 0; k < m; k++) {
      const xk = pow(x, int(k));
      if (real) { out.push(mul(xk, exp(mul(z, x)))); continue; }
      const w = isNumeric(v) && !isPos(v) ? neg(v) : v; out.push(mul(xk, exp(mul(u, x)), sin(mul(w, x))), mul(xk, exp(mul(u, x)), cos(mul(w, x))));
    }
    if (!real) for (const [t] of r.roots) if (isNumeric(t) ? isZeroExpr(sub(t, sub(u, mul(I, v)))) : same(t, simplify(sub(u, mul(I, v))))) seen.add(t.key);
  }
  return out;
}
const homog = (b: Expr[]): Expr => { // group by exponential for readability
  return add(...b.map((f, i) => mul(C(i + 1), f))); };
function constCoeff(c: Expr[], g: Expr, x: Sym): Expr {
  const b = fundamental(c, x); if (g === zero) return homog(b);
  const p = undetermined(c, g, x) ?? variation(b, g, x);
  return add(homog(b), p);
}
/** Particular solution with polynomial, exponential and trigonometric forcing. */
function undetermined(c: Expr[], g: Expr, x: Sym): Expr | undefined {
  const h = expand(g, { log: false }), basis = new Map<string, Expr>(), q: Expr[] = [], put = (t: Expr) => { const b = mul(...mulFactors(t).filter(f => !freeOf(f, x))); if (!basis.has(b.key)) { basis.set(b.key, b); q.push(b); } };
  addTerms(h).forEach(put);
  while (q.length) { if (basis.size > 30) return undefined; addTerms(ex(diff(q.shift()!, x))).filter(t => t !== zero).forEach(put); }
  const n = c.length - 1;
  for (let s = 0; s <= n; s++) {
    const b = [...basis.values()].map(f => mul(pow(x, int(s)), f)), cand = s ? [...b, ...[...basis.values()]].filter((f, i, l) => l.findIndex(z => same(z, f)) === i) : b;
    const L = (f: Expr): Expr => { let r: Expr = zero, d = f; for (let i = 0; i <= n; i++) { r = add(r, mul(c[i]!, d)); d = diff(d, x); } return ex(r); };
    const rows = new Map<string, Expr[]>(), rhs = new Map<string, Expr>(), key = (t: Expr): [string, Expr] => { const k = mul(...mulFactors(t).filter(f => !freeOf(f, x))); return [k.key, div(t, k)]; };
    cand.forEach((f, i) => { for (const t of addTerms(L(f))) { if (t === zero) continue; const [k, v] = key(t), r = rows.get(k) ?? cand.map(() => zero as Expr); r[i] = add(r[i]!, v); rows.set(k, r); } });
    for (const t of addTerms(h)) { const [k, v] = key(t); rhs.set(k, add(rhs.get(k) ?? zero, v)); if (!rows.has(k)) rows.set(k, cand.map(() => zero)); }
    const ks = [...rows.keys()], sol = solveLinear(ks.map(k => rows.get(k)!), ks.map(k => rhs.get(k) ?? zero)); if (sol) return add(...sol.map((v, i) => mul(v, cand[i]!)));
  }
  return undefined;
}
function variation(b: Expr[], g: Expr, x: Sym): Expr {
  const n = b.length, D = b.map(f => { const r = [f]; for (let i = 1; i < n; i++) r.push(diff(r[i - 1]!, x)); return r; });
  const det = (m: Expr[][]): Expr => (m.length === 1 ? m[0]![0]! : add(...m.map((r, i) => mul(int(i % 2 ? -1 : 1), r[0]!, det(m.filter((_, j) => j !== i).map(q => q.slice(1)))))));
  const W = simplify(det(D)), out = b.map((f, i) => { const m = D.filter((_, j) => j !== i).map(r => r.slice(0, n - 1)), wi = n === 1 ? one : simplify(det(m)); return mul(f, integ(trigsimp(simplify(div(mul(int((n - 1 + i) % 2 ? -1 : 1), wi, g), W))), x)); });
  return simplify(add(...out));
}
function cauchyEuler(c: Expr[], g: Expr, x: Sym, n: number): Expr {
  // x = exp(t): the operator becomes one with constant coefficients
  const r = dummy('r'); let ch: Expr = zero, ff: Expr = one; for (let i = 0; i <= n; i++) { ch = add(ch, mul(c[i]!, ff)); ff = mul(ff, sub(r, int(i))); }
  const t = dummy('t', { real: true }), b = fundamental(polyIn(ex(ch), r)!, t).map(f => simplify(subs(expand(f, { mul: false }), t, log(x))));
  return g === zero ? homog(b) : add(homog(b), variation(b, g, x));
}
/** Second order linear with one easily guessed solution (x^k or exp(k x)). */
function reduction(q: Expr[], g: Expr, x: Sym): Expr | undefined {
  const [c, b] = q as [Expr, Expr];
  for (const y1 of [x, exp(x), exp(neg(x)), pow(x, two), inv(x), exp(pow(x, two)), exp(div(pow(x, two), two)), exp(div(pow(x, two), int(-2)))] as Expr[]) {
    if (isZeroExpr(add(diff(diff(y1, x), x), mul(b, diff(y1, x)), mul(c, y1)))) { try { const y2 = mul(y1, integ(simplify(div(expInt(neg(b), x), pow(y1, two))), x)), B = [y1, simplify(y2)]; return g === zero ? homog(B) : add(homog(B), variation(B, g, x)); } catch (e) { if (!(e instanceof OdeError)) throw e; } }
  }
  return undefined;
}
const explicit = (im: Expr, y: Sym): Expr[] => { try { const s = solve(sub(im.args[0]!, im.args[1]!), y); if (s.length && s.every(v => countOps(v) < 60)) return s; } catch (e) { if (!(e instanceof SolveError)) throw e; } return [im]; };
function firstOrder(F: Expr, y: Sym, y1: Sym, x: Sym): Expr[] {
  let fs: Expr[]; const p = polyIn(F, y1);
  // Clairaut: y = x p + f(p)
  const cl = solveFor(F, y); if (cl && p && p.length > 2) { const f = simplify(sub(cl, mul(x, y1))); if (freeOf(f, x)) return [subs(cl, y1, C(1))]; }
  try { fs = p?.length === 2 ? [cancelT(neg(div(p[0]!, p[1]!)))] : solve(F, y1); } catch (e) { if (e instanceof SolveError) throw new OdeError('cannot isolate the derivative'); throw e; }
  const out: Expr[] = []; for (const f of fs) out.push(...explicitFirst(f, y, x)); if (!out.length) throw new OdeError('no solution found'); return out;
}
const solveFor = (F: Expr, y: Sym): Expr | undefined => { const p = polyIn(F, y); return p?.length === 2 ? neg(div(p[0]!, p[1]!)) : undefined; };
/** y' = f(x, y) */
function explicitFirst(f: Expr, y: Sym, x: Sym): Expr[] {
  const sep = separate(f, x, y);
  if (sep) { const [a, b] = sep, c = C(1); return explicit(Eq(integ(simplify(inv(b)), y), add(integ(a, x), c)), y).map(s => (isFunc(s, 'Eq') ? s : absorb(s))); }
  const p = polyIn(f, y);
  if (p?.length === 2) return [firstLinear(neg(p[1]!), p[0]!, x)];
  // Bernoulli: y' = a y + b y^n
  const ts = addTerms(ex(f)); if (ts.length === 2) { const pw = ts.map(t => { const h = mulFactors(t).filter(g => !freeOf(g, y)); return h.length !== 1 ? undefined : h[0] === y ? one : isPow(h[0]!) && h[0].base === y && freeOf(h[0].exp, x) && freeOf(h[0].exp, y) ? h[0].exp : undefined; }); const i = pw.indexOf(one); if (i >= 0 && pw[1 - i]) { const n = pw[1 - i]!, a = div(ts[i]!, y), b = div(ts[1 - i]!, pow(y, n)), m = sub(one, n), u = firstLinear(neg(mul(m, a)), mul(m, b), x), r = pow(simplify(u), inv(m)); return isRat(inv(m)) && !(isInt(m) && ((m.p % 2n) + 2n) % 2n === 0n) ? [r] : [neg(r), r]; } }
  { // exact equation M + N y' = 0
    const [n0, d0] = hooks.ops.asFrac!(f) as [Expr, Expr]; if (isZeroExpr(add(diff(n0, y), diff(d0, x)))) { const P = integ(neg(n0), x), Q = integ(simplify(sub(d0, diff(P, y))), y); return explicit(Eq(add(P, Q), C(1)), y); }
  }
  // homogeneous: f(x, y) = g(y/x)
  const v = dummy('v'), h = simplify(subs(f, y, mul(v, x)));
  if (freeOf(h, x)) { const d = simplify(sub(h, v)); if (d === zero) return [mul(C(1), x)]; return explicit(Eq(integ(simplify(inv(d)), v), add(log(x), C(1))), v).map(s => (isFunc(s, 'Eq') ? subs(s, v, div(y, x)) : simplify(mul(x, s)))); }
  // f(a x + b y + c)
  { const a = cancel(div(diff(f, x), diff(f, y))); if (freeOf(a, x) && freeOf(a, y)) { const u = dummy('u'), g = simplify(subs(f, y, sub(u, mul(a, x)))); if (freeOf(g, x)) return explicit(Eq(integ(simplify(inv(add(g, a))), u), add(x, C(1))), u).map(s => (isFunc(s, 'Eq') ? subs(s, u, add(y, mul(a, x))) : sub(s, mul(a, x)))); } }
  // exact, possibly with an integrating factor: M + N y' = 0
  const [num, den] = hooks.ops.asFrac!(f) as [Expr, Expr]; let M = neg(num), N = den;
  const dM = diff(M, y), dN = diff(N, x), r = simplify(sub(dM, dN));
  if (r !== zero) { const m1 = simplify(div(r, N)), m2 = simplify(neg(div(r, M))); if (freeOf(m1, y)) { const u = expInt(m1, x); M = ex(mul(M, u)); N = ex(mul(N, u)); } else if (freeOf(m2, x)) { const u = expInt(m2, y); M = ex(mul(M, u)); N = ex(mul(N, u)); } else throw new OdeError('no method for this first order equation'); }
  const P = integ(M, x), Q = integ(simplify(sub(N, diff(P, y))), y); return explicit(Eq(add(P, Q), C(1)), y);
}
/** Factor f(x, y) = a(x) b(y). */
function separate(f: Expr, x: Sym, y: Sym): [Expr, Expr] | undefined { for (const g of [f, factor(f), expand(f), simplify(f)]) { const a: Expr[] = [], b: Expr[] = []; let ok = true; for (const t of mulFactors(g)) { if (freeOf(t, y)) a.push(t); else if (freeOf(t, x)) b.push(t); else if (isPow(t) && t.base === E && isAdd(t.exp)) { for (const u of t.exp.args) if (freeOf(u, y)) a.push(exp(u)); else if (freeOf(u, x)) b.push(exp(u)); else ok = false; } else { ok = false; break; } } if (ok) return [mul(...a), mul(...b)]; } return undefined; }
/** exp(C1 + g) -> C1*exp(g) when C1 occurs only there. */
function absorb(s: Expr): Expr {
  const c = C(1), z = expand(s, { mul: false, multinomial: false, log: false, powerBase: false }), hits = [...preorder(z)].filter(p => isPow(p) && p.base === E && !freeOf(p.exp, c)); if (!hits.length) return s;
  const u = new Set(hits.map(h => h.key)); if (u.size !== 1) return s; const h = hits[0]!, k = dummy('k'), r = transform(z, p => (same(p, h) ? k : p)); return freeOf(r, c) ? subs(r, k, c) : s;
}
/** Residual of a candidate solution; zero when it satisfies the equation. */
export function checkodesol(eq0: ExprLike, sol: Expr): boolean { const e0 = S(eq0), eq = isFunc(e0, 'Eq') ? sub(e0.args[0]!, e0.args[1]!) : e0; if (!isFunc(sol, 'Eq')) return false; const y = sol.args[0]!, x = y.args[0] as Sym, s = sol.args[1]!; const go = (e: Expr): Expr => { if (same(e, y)) return s; if (isFunc(e, 'Derivative') && same(e.args[0]!, y)) { let d = s; for (let i = 0n; i < (e.args[1]!.args[1] as Rat).p; i++) d = diff(d, x); return d; } return e.args.length ? rebuildLike(e, e.args.map(go)) : e; }; return isZeroExpr(go(eq), true) === true; }
/** Linear system X' = A X + b(t) with constant matrix A. */
export function dsolveSystem(A: import('./matrices.ts').Matrix, t0: ExprLike, b?: import('./matrices.ts').Matrix): import('./matrices.ts').Matrix { const t = S(t0), P = A.mul(t).exp(), c = A.col(0).map((_, i) => C(i + 1)); let r = P.mul(c); if (b) r = r.add(P.mul(A.mul(neg(t)).exp().mul(b).map(e => integ(simplify(e), t as Sym)))); return r.map(simplify); }
export { Func, derivative, div, func, isMul, sqrt, tuple, uExpr };
