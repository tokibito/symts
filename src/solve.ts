/** Equation, system and inequality solving. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, type Sym, S, E, EmptySet, False, Func, I, Integers, Reals, Complexes, True, add, addTerms, bgcd, bool, coeffMul, compareNum, div, dummy, exp, expand, func, freeOf, has, hooks, int, inv, is, isAdd, isFunc, isInt, isInfinite, isMul, isNeg, isNonneg, isNumeric, isPos, isPow, isRat, isReal, isSym, mul, mulFactors, nan, neg, none, noo, one, oo, pi, pow, preorder, rat, rmul, same, sqrt, sub, subs, subsAll, transform, tuple, two, zero, zoo, diff, mapArgs, symbol,
} from './core.ts';
import { evalfC, isZeroExpr, numericallyZero, raw, truth, NotNumeric } from './evalf.ts';
import { And, Eq, LambertW, Or, acos, acosh, asin, asinh, atan, atanh, cos, isRel, log, sin, tan, reIm } from './functions.ts';
import { type UP, NotPolynomial, asFrac, cancel, cnorm, factor, factorList, fromMP, groebnerMP, polyIn, toPolys, uResultant, together } from './polys.ts';
import { polyRoots, numericRoots } from './roots.ts';
import { countOps, logcombine, nsimplify, simplify, toSinCos } from './simplify.ts';
import { rref, solveLinear } from './linalg.ts';
import { Complement, FiniteSet, Intersection, Interval, Union, asRelational } from './sets.ts';
import { kinks, zerosIn } from './integrate.ts';
import { lambdify } from './numeric.ts';

export class SolveError extends Error {}
/** All solutions base + k*period (k integer); no period for isolated solutions. */
export interface Family { base: Expr; period?: Expr }
const fams = (...b: Expr[]): Family[] => b.map(base => ({ base }));
const X = <T>(f: () => T): T | undefined => { try { return f(); } catch (e) { if (e instanceof NotPolynomial || e instanceof RangeError || e instanceof SolveError || e instanceof NotNumeric) return undefined; throw e; } };
const toZero = (e: Expr): Expr => (isFunc(e, 'Eq') ? sub(e.args[0]!, e.args[1]!) : e);
const TWO_PI = mul(two, pi);

/** Tidy an angle such as 2*atan(sqrt(2) - 1) -> pi/4. */
function angle(e: Expr): Expr {
  if (!isNumeric(e) || isRat(e)) return e;
  const v = evalfC(div(e, pi), 120);
  if (!v || !B.isZero(v.im)) return e;
  const r = nsimplify(new (hooks.ops.mkFloat!(v.re, 25).constructor as any)(v.re, 25));
  return isRat(r) && r.q < 1000n && numericallyZero(sub(e, mul(r, pi))) ? mul(r, pi) : e;
}
/** Solve u(x) = r by inverting the outermost operation. */
function invert(u: Expr, r: Expr, x: Sym, real: boolean, d: number): Family[] {
  if (u === x) return [{ base: r }];
  if (isPow(u)) {
    const { base: b, exp: n } = u;
    if (freeOf(b, x)) { // b**n = r
      if (r === zero || is(r, 'zero')) return [];
      const l = log(b), v = b === E ? log(r) : isRat(b) && isRat(r) && b.p > 0n && r.p > 0n ? ratLog(r, b) : div(log(r), l);
      if (real && isReal(v) === false) return [];
      return over(families(sub(n, v), x, real, d), real ? undefined : undefined);
    }
    if (freeOf(n, x)) {
      if (isRat(n) && !isInt(n)) { // principal branch: verify afterwards
        return families(sub(b, pow(r, inv(n))), x, real, d);
      }
      if (isInt(n)) { const y = dummy('y'), p = polyIn(sub(n.p > 0n ? pow(y, n) : one, n.p > 0n ? r : mul(r, pow(y, neg(n)))), y)!; return polyRoots(p).roots.flatMap(([z]) => families(sub(b, z), x, real, d)); }
      return families(sub(b, pow(r, inv(n))), x, real, d);
    }
  }
  if (u.kind === 'func') {
    const a = u.args[0]!, per = (bs: Expr[], p: Expr): Family[] => bs.flatMap(z => families(sub(a, z), x, real, d).map(f => { const l = polyIn(a, x); if (l?.length === 2) return { base: f.base, period: cancel(div(p, l[1]!)) }; throw new SolveError('nonlinear periodic argument'); }));
    const on = (z: Expr) => { if (!real || !isNumeric(z)) return true; const v = evalfC(z, 60); return !!v && B.isZero(v.im); };
    switch (u.name) {
      case 'log': return families(sub(a, exp(r)), x, real, d);
      case 'sin': { const s = angle(asin(r)); if (!on(s)) return []; if (s === zero) return real ? per([zero], pi) : per([zero, pi], TWO_PI); const t = sub(pi, s); return same(s, t) ? per([s], TWO_PI) : per([s, t], TWO_PI); }
      case 'cos': { const s = angle(acos(r)); if (!on(s)) return []; if (r === zero) return real ? per([div(pi, two)], pi) : per([div(pi, two), mul(rat(3, 2), pi)], TWO_PI); return s === zero || s === pi ? per([s], TWO_PI) : per([s, sub(TWO_PI, s)], TWO_PI); }
      case 'tan': return per([angle(atan(r))], pi);
      case 'cot': return per([r === zero ? div(pi, two) : angle(atan(inv(r)))], pi);
      case 'sec': return r === zero ? [] : invert(cos(a), inv(r), x, real, d);
      case 'csc': return r === zero ? [] : invert(sin(a), inv(r), x, real, d);
      case 'asin': return families(sub(a, sin(r)), x, real, d);
      case 'acos': return families(sub(a, cos(r)), x, real, d);
      case 'atan': return families(sub(a, tan(r)), x, real, d);
      case 'sinh': return families(sub(a, asinh(r)), x, real, d);
      case 'cosh': return r === one ? families(a, x, real, d) : [acosh(r), neg(acosh(r))].filter(on).flatMap(z => families(sub(a, z), x, real, d));
      case 'tanh': return families(sub(a, atanh(r)), x, real, d);
      case 'asinh': return families(sub(a, func('sinh', r)), x, real, d);
      case 'acosh': return families(sub(a, func('cosh', r)), x, real, d);
      case 'atanh': return families(sub(a, func('tanh', r)), x, real, d);
      case 'Abs': if (is(r, 'negative')) return []; return r === zero ? families(a, x, true, d) : [...families(sub(a, r), x, true, d), ...families(add(a, r), x, true, d)];
      case 'LambertW': return families(sub(a, mul(r, exp(r))), x, real, d);
    }
  }
  throw new SolveError(`cannot invert ${u}`);
}
const over = (f: Family[], _p: unknown) => f;
function ratLog(r: Rat, b: Rat): Expr { for (let k = -200n; k <= 200n; k++) { const p = pow(b, int(k)); if (same(p, r)) return int(k); } return div(log(r), log(b)); }

/** Complete solution families of f(x) = 0 (throws SolveError when no method applies). */
function families(f: Expr, x: Sym, real = false, depth = 0): Family[] {
  if (depth > 12) throw new SolveError('recursion too deep');
  if (freeOf(f, x)) { if (isZeroExpr(f)) throw new SolveError('the equation is satisfied by every value'); return []; }
  const d = depth + 1;
  if (isMul(f)) { const out: Family[] = []; for (const g of f.args) if (!freeOf(g, x)) out.push(...families(g, x, real, d)); return out; }
  if (isPow(f) && freeOf(f.exp, x)) { const [c] = coeffMul(f.exp); if (isRat(c) && c.p < 0n) return []; return families(f.base, x, real, d); }
  if (isPow(f) && freeOf(f.base, x)) return [];
  const p0 = polyIn(f, x);
  if (p0) return polySolve(p0, x);
  if (isFunc(f, 'Piecewise')) { const out: Family[] = []; for (const p of f.args) { const z = p.args[0]!; if (freeOf(z, x)) continue; for (const c of families(z, x, real, d)) if (!c.period && holdsAt(f, p, x, c.base)) out.push(c); } return out; }
  for (const n of ['Max', 'Min', 'Mod', 'floor', 'ceiling', 'sign', 'Heaviside']) if (has(f, n)) throw new SolveError(`no algorithm for ${n}`);
  // several absolute values: split the real line at their zeros
  const abs = [...preorder(f)].filter(p => isFunc(p, 'Abs') && !freeOf(p, x));
  if (abs.length) return absSolve(f, x, d);
  // common denominator first
  const [n, den] = X(() => tuple(...asFrac(normalizeExp(f, x))))?.args ?? [f, one];
  if (!freeOf(den!, x) || !same(n!, f)) { const g = X(() => factor(n!)) ?? n!; if (!same(g, f)) return families(g, x, real, d); }
  const fz = X(() => factor(f)); if (fz && isMul(fz) && !same(fz, f) && fz.args.filter(a => !freeOf(a, x)).length > 1) return families(fz, x, real, d);
  // polynomial in one generator u(x)
  const gens = generators(f, x);
  const trigs = gens.filter(g => g.kind === 'func' && ['sin', 'cos', 'tan', 'cot', 'sec', 'csc'].includes(g.name));
  if (gens.length === 1) {
    const u = gens[0]!, y = dummy('y'), h = replaceGen(f, u, y);
    if (freeOf(h, x)) {
      const ys = families(h, y, false, d); if (ys.some(s => s.period)) throw new SolveError('nested periodicity');
      const r = X(() => ys.flatMap(s => invert(u, s.base, x, real, d))); if (r) return r;
    }
  }
  if (trigs.length && trigs.length === gens.length) return trigSolve(f, x, real, d);
  const rad = gens.filter(g => isPow(g) && isRat(g.exp) && !isInt(g.exp));
  if (rad.length) return radicalSolve(f, x, real, d);
  if (gens.some(g => isFunc(g, 'log'))) {
    const c = logcombine(f, true); if (!same(c, f) && generators(c, x).length < gens.length) { const r = X(() => families(c, x, real, d)); if (r) return r; }
  }
  const w = lambert(f, x); if (w) return w;
  throw new SolveError(`no algorithm is implemented to solve ${f} = 0 for ${x}; try nsolve`);
}
function holdsAt(pw: Expr, branch: Expr, x: Sym, v: Expr): boolean { for (const p of pw.args) { const c = subs(p.args[1]!, x, v); if (p === branch) return c !== False; if (c === True) return false; } return false; }
/** Write all exponentials with commensurable exponents through one base, splitting a^(x+1) = a*a^x. */
function normalizeExp(f: Expr, x: Sym): Expr {
  let g = expand(f, { mul: false, multinomial: false, log: false, powerBase: false });
  const bases = new Set<string>(), bs: Rat[] = [];
  for (const p of preorder(g)) if (isPow(p) && isRat(p.base) && p.base.p > 0n && !freeOf(p.exp, x) && !bases.has(p.base.key)) { bases.add(p.base.key); bs.push(p.base); }
  if (bs.length > 1) for (const b of bs.slice().sort((a, c) => a.toNumber() - c.toNumber())) { const ls = bs.map(c => ratLog(c, b)); if (ls.every(isInt)) { g = transform(g, p => (isPow(p) && isRat(p.base) && !freeOf(p.exp, x) ? pow(b, expand(mul(ls[bs.findIndex(c => same(c, p.base))]!, p.exp))) : p)); break; } }
  return g;
}
/** Non-polynomial building blocks of f in x. */
function generators(f: Expr, x: Sym): Expr[] {
  const m = new Map<string, Expr>();
  const go = (e: Expr) => {
    if (freeOf(e, x)) return;
    if (isAdd(e) || isMul(e)) { e.args.forEach(go); return; }
    if (isPow(e) && isInt(e.exp)) { go(e.base); return; }
    if (isPow(e) && freeOf(e.base, x)) { const [c, r] = coeffMul(e.exp); const k = expPrim(e.base, r, x); const h = m.get(k.key); if (h) return; void c; m.set(k.key, k); return; }
    if (isPow(e) && isRat(e.exp)) { const h = [...m.values()].find(g => isPow(g) && same(g.base, e.base) && isRat(g.exp)) as any; const q = h ? (h.exp.q / bgcd(h.exp.q, e.exp.q)) * e.exp.q : e.exp.q; if (h) m.delete(h.key); const g = pow(e.base, rat(1n, q)); m.set(g.key, g); return; }
    m.set(e.key, e);
  };
  go(f);
  const r = [...m.values()];
  // x together with x**(1/q) is generated by the root alone
  const root = r.find(g => isPow(g) && g.base === x && isRat(g.exp)); if (root) return r.filter(g => g !== x);
  // commensurable exponentials
  const ex = r.filter(g => isPow(g) && freeOf(g.base, x)) as any[];
  if (ex.length > 1 && ex.every(g => same(g.base, ex[0].base))) { let c: Rat = one; const qs = ex.map(g => cancel(div(g.exp, ex[0].exp))); if (qs.every(isRat)) { for (const q of qs as Rat[]) c = rat(bgcd(c.p * q.q, q.p * c.q), c.q * q.q); return [...r.filter(g => !ex.includes(g)), pow(ex[0].base, mul(c, ex[0].exp))]; } }
  return r;
}
const expPrim = (b: Expr, r: Expr, _x: Sym) => pow(b, r);
function replaceGen(f: Expr, u: Expr, y: Expr): Expr {
  if (same(f, u)) return y;
  if (isPow(u)) {
    if (isPow(f) && same(f.base, u.base)) { const q = cancel(div(f.exp, u.exp)); if (isInt(q)) return pow(y, q); }
    if (same(u.base, f) && isRat(u.exp) && u.exp.p === 1n) return pow(y, int(u.exp.q));
  }
  return mapArgs(f, a => replaceGen(a, u, y));
}
function polySolve(p: UP, x: Sym): Family[] {
  const n = p.map(c => (isRat(c) ? c : cnorm(c))), r = polyRoots(n, { implicit: true, x });
  if (!r.complete) throw new SolveError('polynomial has no solution in radicals');
  return r.roots.map(([z]) => ({ base: z }));
}
function trigSolve(f: Expr, x: Sym, real: boolean, d: number): Family[] {
  let g = toSinCos(f); const as: Expr[] = [];
  const [num] = asFrac(g); g = num;
  for (const p of preorder(g)) if ((isFunc(p, 'sin') || isFunc(p, 'cos')) && !freeOf(p, x)) as.push(p.args[0]!);
  const ls = as.map(a => polyIn(a, x)); if (ls.some(l => l?.length !== 2)) throw new SolveError('nonlinear trigonometric argument');
  const k0 = ls[0]![1]!, b0 = ls[0]![0]!; let c: Rat = one;
  for (const l of ls) { const q = cancel(div(l![1]!, k0)); if (!isRat(q)) throw new SolveError('incommensurable angles'); c = rat(bgcd(c.p * q.q, q.p * c.q), c.q * q.q); }
  const v = dummy('v'), s = dummy('s'), co = dummy('c'), same0 = ls.every(l => same(l![0]!, b0)) && c === one && ls.every(l => same(l![1]!, k0));
  const base = same0 ? as[0]! : mul(c, k0, x), kk = same0 ? k0 : mul(c, k0);
  g = transform(g, p => { if ((isFunc(p, 'sin') || isFunc(p, 'cos')) && !freeOf(p, x)) { const w = same0 ? v : subs(p.args[0]!, x, div(v, kk)); return subs(subs(expand(func(p.name, expand(w)), { trig: true }), sin(v), s), cos(v), co); } return p; });
  if (g.free.has(x.key) || g.free.has(v.key)) throw new SolveError('mixed trigonometric equation');
  const back = (F: Family[]): Family[] => F.flatMap(z => { const sh = same0 ? b0 : zero; return [{ base: cancel(div(sub(z.base, sh), kk)), ...(z.period ? { period: cancel(div(z.period, kk)) } : {}) }]; });
  const redu = (e: Expr, keep: Sym, kill: Sym): Expr | undefined => { const p = polyIn(expand(e), kill); if (!p) return undefined; const q = add(...p.map((a, i) => mul(a, pow(sub(one, pow(keep, two)), int(i >> 1)), i & 1 ? kill : one))); const r = expand(q); return freeOf(r, kill) ? r : undefined; };
  const out: Family[] = [], done = new Set<string>(), push = (F: Family[]) => { for (const z of F) { const k = z.base.key + (z.period?.key ?? ''); if (!done.has(k)) { done.add(k); out.push(z); } } };
  for (const h of mulFactors(factor(g))) {
    const e = isPow(h) && isInt(h.exp) ? h.base : h;
    if (freeOf(e, s) && freeOf(e, co)) continue;
    const q = [redu(e, s, co), redu(e, co, s)], i = freeOf(e, co) ? 0 : freeOf(e, s) ? 1 : q[0] ? 0 : q[1] ? 1 : -1;
    if (i >= 0) { const y = i ? co : s; for (const r of families(factor(q[i]!), y, false, d)) push(back(invert(func(i ? 'cos' : 'sin', v), r.base, v, real, d))); continue; }
    const [e1, e2] = [polyIn(e, s), polyIn(e, co)];
    if (e1?.length === 2 && e2?.length === 2 && e1[0] === zero === false && isZeroExpr(subs(subs(e, s, zero), co, zero)) && freeOf(e1[1]!, co) ) { push(back(invert(tan(v), cancel(neg(div(e2[1]!, e1[1]!))), v, real, d))); continue; }
    const t = dummy('t'), w = add(one, pow(t, two)), r = factor(asFrac(subs(subs(e, s, div(mul(two, t), w)), co, div(sub(one, pow(t, two)), w)))[0]);
    if (isZeroExpr(subs(subs(e, s, zero), co, none))) push(back([{ base: pi, period: TWO_PI }]));
    for (const z of families(r, t, false, d)) { const a = angle(mul(two, atan(z.base))); if (real && isNumeric(a) && !isReal(a) && !B.isZero(evalfC(a, 60)?.im ?? B.ONE)) continue; push(back([{ base: a, period: TWO_PI }])); }
  }
  return out;
}
/** Eliminate radicals through resultants; extraneous roots are removed by the caller. */
function radicalSolve(f: Expr, x: Sym, real: boolean, d: number): Family[] {
  const m = new Map<string, { b: Expr; q: bigint; y: Sym }>();
  let g: Expr = f;
  for (let guard = 0; guard < 6; guard++) {
    const p = [...preorder(g)].reverse().find(p => isPow(p) && isRat(p.exp) && !isInt(p.exp) && !freeOf(p.base, x)) as any;
    if (!p) break;
    const q = [...preorder(g)].filter(t => isPow(t) && isRat(t.exp) && same(t.base, p.base)).reduce((a, t: any) => (a / bgcd(a, t.exp.q)) * t.exp.q, 1n), y = dummy('y');
    g = transform(g, t => (isPow(t) && isRat(t.exp) && same(t.base, p.base) ? pow(y, rmul(t.exp, int(q))) : t));
    m.set(y.key, { b: p.base, q, y });
  }
  let e = asFrac(g)[0];
  const list = [...m.values()].reverse();
  for (const { b, q, y } of list) {
    const p = polyIn(e, y), [bn, bd] = asFrac(b), r = polyIn(sub(mul(bd, pow(y, int(q))), bn), y);
    if (!p || !r) throw new SolveError('radical elimination failed');
    e = asFrac(uResultant(p, r))[0];
  }
  if (isZeroExpr(e)) throw new SolveError('the equation holds on a whole region, not only at isolated points');
  return families(factor(e), x, real, d);
}
/** Equations of the type (a x + b) exp(k x) + c = 0 and relatives. */
function lambert(f: Expr, x: Sym): Family[] | undefined {
  const g = expand(f, { log: true, powerBase: false }), y = dummy('y');
  const core = (h: Expr, v: Sym): Expr[] | undefined => {
    const eg = generators(h, v).filter(t => isPow(t) && freeOf(t.base, v)) as any[];
    if (eg.length !== 1) return undefined;
    const u = eg[0], q = polyIn(replaceGen(h, u, y), y), k0 = polyIn(u.exp, v);
    if (!q || q.length !== 2 || k0?.length !== 2) return undefined;
    let [c, a] = [polyIn(q[0]!, v), polyIn(q[1]!, v)], k = mul(k0[1]!, log(u.base)); const e0 = pow(u.base, k0[0]!);
    if (!a || !c) return undefined;
    a = a.map(t => mul(t, e0));
    if (a.length === 1 && c.length === 2) { [a, c] = [c, a]; k = neg(k); }
    if (a.length !== 2 || c.length !== 1) return undefined;
    // (a1 v + a0) e^{k v} + c0 = 0
    const [a0, a1] = a as [Expr, Expr], arg = simplify(mul(neg(div(mul(c[0]!, k), a1)), exp(div(mul(k, a0), a1)))), out = [LambertW(arg)];
    const n = isNumeric(arg) ? evalfC(arg, 60) : undefined; if (n && B.isZero(n.im) && B.sgn(n.re) < 0 && B.toNumber(n.re) > -Math.exp(-1) + 1e-15) out.push(LambertW(arg, -1));
    return out.map(w => simplify(sub(div(w, k), div(a0, a1))));
  };
  const r = core(g, x); if (r) return fams(...r);
  // powers x^x and logarithms: substitute x = exp(v)
  const v = dummy('v', { real: true });
  const powx = [...preorder(f)].some(p => isPow(p) && !freeOf(p.base, x) && !freeOf(p.exp, x)), lg = has(f, 'log');
  if (!powx && !lg) return undefined;
  let h = f;
  if (powx) { const ts = addTerms(f); const p = ts.filter(t => !freeOf(t, x)), c = ts.filter(t => freeOf(t, x)); if (p.length !== 1) return undefined; const [k, rest] = splitC(p[0]!, x); h = sub(logOfPow(rest), log(neg(div(add(...c), k)))); }
  const q = expand(subs(h, x, exp(v)), { log: true, force: true });
  const s = core(q, v); if (!s) return undefined;
  return fams(...s.map(t => { const z = exp(t); return simplify(z); }));
}
const splitC = (t: Expr, x: Sym): [Expr, Expr] => { const c: Expr[] = [], k: Expr[] = []; for (const g of mulFactors(t)) (freeOf(g, x) ? c : k).push(g); return [mul(...c), mul(...k)]; };
const logOfPow = (e: Expr): Expr => add(...mulFactors(e).map(t => (isPow(t) ? mul(t.exp, log(t.base)) : log(t))));
/** Real solutions of equations with absolute values, by cases. */
function absSolve(f: Expr, x: Sym, d: number): Family[] {
  const as = [...new Map([...preorder(f)].filter(p => isFunc(p, 'Abs') && !freeOf(p, x)).map(p => [p.key, p])).values()] as Func[];
  if (as.length > 8) throw new SolveError('too many absolute values');
  const y = dummy('y', { real: true });
  if (as.length === 1 && freeOf(replaceGen(f, as[0]!, y), x)) return families(replaceGen(f, as[0]!, y), y, true, d).filter(s => !isNeg(s.base)).flatMap(s => invert(as[0]!, s.base, x, true, d));
  const out: Family[] = [];
  for (let m = 0; m < 1 << as.length; m++) {
    let g = f; as.forEach((a, i) => { const s = m & (1 << i) ? neg(a.args[0]!) : a.args[0]!; g = transform(g, p => (same(p, a) ? s : p)); });
    if (isZeroExpr(g)) throw new SolveError('the equation holds on an interval; use solveset or an inequality');
    for (const s of families(g, x, true, d)) { if (s.period) throw new SolveError('periodic absolute value equation'); if (isNumeric(s.base) && !numericallyZero(subs(f, x, s.base))) continue; if (!out.some(o => same(o.base, s.base))) out.push(s); }
  }
  return out;
}
/** Reject spurious candidates (poles, extraneous radical roots). */
function valid(f: Expr, x: Sym, v: Expr): boolean {
  if (has(v, nan) || has(v, zoo) || has(v, oo)) return false;
  if (f.free.size === 1 && isNumeric(v)) {
    try { const env = new Map([[x.key, B.C0]]); for (const p of [100, 220]) { const z = raw(v, p + 80); env.set(x.key, z); const y = raw(f, p, env); if (B.cmag(y) > -p * 0.4 + Math.max(0, B.cmag(z)) * 4) return false; } return true; } catch (e) { if (!(e instanceof RangeError) && !(e instanceof NotNumeric)) throw e; }
    // removable singularities and poles are not solutions
    const w = subs(f, x, v); if (w === nan || isInfinite(w) || has(w, zoo)) return false;
    return numericallyZero(w) !== false;
  }
  const w = subs(f, x, v); if (has(w, zoo) || w === nan) return false;
  if (x.assumptions.real && is(v, 'real') === false) return false;
  return isZeroExpr(w, true) !== false || isZeroExpr(w) !== false;
}
const respects = (x: Sym, v: Expr): boolean => Object.entries(x.assumptions).every(([k, b]) => { const r = is(v, k as any); return r === undefined || r === b || (k === 'real' && b && r !== false); });
function solutionFamilies(f0: Expr, x: Sym, real = false): Family[] {
  const f = toZero(f0), F = families(f, x, real || !!x.assumptions.real), out: Family[] = [];
  for (const s of F) { let b = isNumeric(s.base) ? s.base : tidy(s.base); if (s.period && !valid(f, x, b)) b = add(b, s.period); if (valid(f, x, b) && !out.some(o => same(o.base, b))) out.push({ ...s, base: b }); }
  return out;
}
const tidy = (e: Expr): Expr => { const s = X(() => cancel(e)); return s && countOps(s) < countOps(e) ? s : e; };
hooks.ops.solveFamilies = (g: Expr, x: Sym) => X(() => solutionFamilies(g, x, true));

const isList = (e: any): e is ExprLike[] => Array.isArray(e);
export type Solution = Record<string, Expr>;
/**
 * Solve one equation for one symbol: returns the list of solutions (for periodic
 * equations one representative per family, as SymPy does; see `solveset` for all).
 */
export function solve(f: ExprLike, x?: ExprLike): Expr[] {
  const e = S(f), v = x === undefined ? e.freeSymbols[0] : S(x);
  if (!v) return [];
  if (!isSym(v)) { const y = dummy('y'); return solve(transform(toZero(e), p => (same(p, v) ? y : p)), y); }
  if (e === True || e === False) return [];
  return solutionFamilies(e, v).map(s => s.base).filter(b => respects(v, b)).sort(order);
}
const order = (a: Expr, b: Expr): number => {
  if (!isNumeric(a) || !isNumeric(b)) return 0;
  const p = evalfC(a, 40), q = evalfC(b, 40); if (!p || !q) return 0;
  const r = B.isZero(p.im), s = B.isZero(q.im); if (r !== s) return r ? -1 : 1;
  const d = B.toNumber(B.sub(p.re, q.re, 40)); return Math.abs(d) > 1e-10 ? d : B.toNumber(B.sub(p.im, q.im, 40));
};
hooks.ops.solve = solve;

/** Solve a system. Each solution maps symbol names to values; free symbols may remain. */
export function solveSystem(eqs: ExprLike[], vars?: ExprLike[]): Solution[] {
  const F = eqs.map(e => toZero(S(e))).filter(e => e !== zero && e !== True), vs = (vars ? vars.map(S) : [...new Map(F.flatMap(f => f.freeSymbols).map(s => [s.key, s])).values()]) as Sym[];
  if (F.some(f => f === False || (!f.free.size && !isZeroExpr(f)))) return [];
  const show = (m: Map<string, Expr>): Solution => Object.fromEntries(vs.filter(v => m.has(v.key)).map(v => [v.name, m.get(v.key)!]));
  const lin = linsolveCore(F, vs);
  if (lin !== null) return lin ? [show(lin)] : [];
  const pol = X(() => polySystem(F, vs)); if (pol) return pol.map(show);
  const sub1 = substitutionSolve(F, vs, 0); return sub1.map(show);
}
/** Map of pivots, undefined when inconsistent, null when the system is not linear. */
function linsolveCore(F: Expr[], vs: Sym[]): Map<string, Expr> | undefined | null {
  const A: Expr[][] = [];
  for (const f of F) {
    const n = X(() => asFrac(f)[0]); if (!n) return null;
    if ([...preorder(f)].some(p => isPow(p) && isRat(p.exp) && p.exp.p < 0n && vs.some(v => !freeOf(p, v)))) return null;
    const row: Expr[] = Array(vs.length + 1).fill(zero);
    for (const t of addTerms(n)) { const h = mulFactors(t).filter(g => vs.some(v => !freeOf(g, v))); if (!h.length) { row[vs.length] = sub(row[vs.length]!, t); continue; } const i = h.length === 1 ? vs.findIndex(v => same(v, h[0]!)) : -1; if (i < 0) return null; row[i] = add(row[i]!, div(t, h[0]!)); }
    A.push(row);
  }
  const [r, piv] = rref(A, vs.length);
  for (let i = piv.length; i < r.length; i++) if (r[i]![vs.length] !== zero) return undefined;
  const m = new Map<string, Expr>();
  piv.forEach((c, i) => m.set(vs[c]!.key, cancel(add(r[i]![vs.length]!, ...vs.map((v, j) => (j !== c ? neg(mul(r[i]![j]!, v)) : zero))))));
  return m;
}
export function linsolve(eqs: ExprLike[], vars: ExprLike[]): Solution | undefined { const vs = vars.map(S) as Sym[], r = linsolveCore(eqs.map(e => toZero(S(e))), vs); if (r === null) throw new SolveError('the system is not linear'); return r && Object.fromEntries(vs.filter(v => r.has(v.key)).map(v => [v.name, r.get(v.key)!])); }
function polySystem(F: Expr[], vs: Sym[]): Map<string, Expr>[] {
  const ns = F.map(f => { const [n, d] = asFrac(f); if (!vs.every(v => polyIn(n, v))) throw new NotPolynomial(''); return [n, d] as const; });
  const { gens, polys } = toPolys(ns.map(n => n[0]), vs);
  // parameters are treated as transcendental: only generic solutions are produced
  const run = (ord: Expr[], ps: Expr[]): Map<string, Expr>[] => {
    const { gens: g, polys: q } = toPolys(ps, ord), G = groebnerMP(q, 'lex').map(p => fromMP(p, g));
    if (G.some(p => !ord.some(v => !freeOf(p, v)))) { if (G.length === 1 && !G[0]!.free.size) return []; if (G.some(p => p !== zero && !ord.some(v => !freeOf(p, v)))) return []; }
    let sols: Map<string, Expr>[] = [new Map()];
    for (let i = ord.length - 1; i >= 0; i--) {
      const v = ord[i] as Sym, here = G.filter(p => !freeOf(p, v) && ord.slice(0, i).every(u => freeOf(p, u))), nx: Map<string, Expr>[] = [];
      for (const s of sols) {
        const cur = here.map(p => { let e = p; for (const [k, z] of s) e = subs(e, ord.find(o => o.key === k)!, z); const pp = polyIn(expand(e), v)?.map(cnorm); return pp; }).filter(p => p && p.length > 0 && !p.every(c => c === zero)) as UP[];
        const ok = cur.map(p => { p = p.slice(); while (p.length && p[p.length - 1] === zero) p.pop(); return p; }).filter(p => p.length);
        if (!ok.length) { nx.push(s); continue; }
        if (ok.some(p => p.length === 1)) continue;
        const best = ok.reduce((a, b) => (b.length < a.length ? b : a)), r = polyRoots(best, { implicit: true, x: v }); if (!r.complete) throw new SolveError('no closed form');
        for (const [z] of r.roots) { if (ok.length > 1 && isNumeric(z) && !ok.every(p => numericallyZero(p.reduceRight((a: Expr, c) => add(mul(a, z), c), zero)) !== false)) continue; const t = new Map(s); t.set(v.key, z); nx.push(t); }
      }
      sols = nx;
    }
    return sols;
  };
  void gens; void polys;
  const sols = run(vs, ns.map(n => n[0]));
  return sols.map(s => new Map([...s].map(([k, z]) => [k, isNumeric(z) ? betterNum(z) : tidy(z)] as const))).filter(s => F.every(f => { let e = f; for (const v of vs) if (s.has(v.key)) e = subs(e, v, s.get(v.key)!); return !has(e, zoo) && e !== nan && isZeroExpr(e) !== false; }))
    .sort((a, b) => { for (const v of vs) { const p = a.get(v.key), q = b.get(v.key); if (p && q) { const c = order(p, q); if (c) return c; } } return 0; });
}
const betterNum = (z: Expr): Expr => { const s = simplify(z); return countOps(s) < countOps(z) ? s : z; };
function substitutionSolve(F: Expr[], vs: Sym[], d: number): Map<string, Expr>[] {
  if (d > 6) throw new SolveError('system too deep');
  F = F.filter(f => f !== zero); if (!F.length) return [new Map()];
  if (F.some(f => !vs.some(v => !freeOf(f, v)))) { if (F.some(f => !vs.some(v => !freeOf(f, v)) && !isZeroExpr(f))) return []; F = F.filter(f => vs.some(v => !freeOf(f, v))); if (!F.length) return [new Map()]; }
  let err: unknown;
  for (const f of F.slice().sort((a, b) => countOps(a) - countOps(b))) for (const v of vs.filter(v => !freeOf(f, v)).sort((a, b) => countOccur(f, a) - countOccur(f, b))) {
    try {
      const out: Map<string, Expr>[] = [];
      for (const s of solve(f, v)) for (const m of substitutionSolve(F.filter(g => g !== f).map(g => { const h = subs(g, v, s); return simplify(h); }), vs.filter(u => u !== v), d + 1)) {
        let e = s; for (const u of vs) if (m.has(u.key)) e = subs(e, u, m.get(u.key)!);
        const r = new Map(m); r.set(v.key, isNumeric(e) ? betterNum(e) : e); out.push(r);
      }
      return out;
    } catch (e) { if (!(e instanceof SolveError) && !(e instanceof RangeError)) throw e; err = e; }
  }
  throw err instanceof SolveError ? err : new SolveError('no algorithm is implemented to solve this system');
}
const countOccur = (e: Expr, x: Sym): number => (e === x || same(e, x) ? 1 : e.args.reduce((s, a) => s + countOccur(a, x), 0));

// ---- sets and inequalities ----------------------------------------------------------------
/** Full solution set over the reals (default) or the complex numbers. */
export function solveset(f: ExprLike, x0?: ExprLike, domain: Expr = Reals): Expr {
  const e = S(f), x = (x0 === undefined ? e.freeSymbols[0] : S(x0)) as Sym;
  if (e === True) return domain; if (e === False) return EmptySet;
  if (isRel(e) && e.name !== 'Eq' && e.name !== 'Ne' || isFunc(e, 'And') || isFunc(e, 'Or')) return Intersection(solveInequality(e, x, domain), domain);
  if (isFunc(e, 'Ne')) return Complement(domain, solveset(sub(e.args[0]!, e.args[1]!), x, domain));
  const g = toZero(e);
  if (!g.free.has(x.key)) return isZeroExpr(g) ? domain : EmptySet;
  if (isZeroExpr(g, true)) return domain;
  const n = dummy('n', { integer: true }), real = domain !== Complexes, out: Expr[] = [];
  let F: Family[];
  try { F = solutionFamilies(g, x, real); } catch (err) {
    // the equation may hold identically between two kinks, e.g. |x-1| + |x+1| = 2
    const ks = err instanceof SolveError && real ? X(() => kinks(g, x)) : undefined;
    if (!ks?.length) throw err;
    const h = lambdify(x, g), v = ks.map(k => k.toNumber()), e2 = [noo, ...ks, oo], sets: Expr[] = [];
    const rest = zerosIn2(g, x, ks); if (!rest) throw err;
    for (let i = 0; i + 1 < e2.length; i++) { const l = i ? v[i - 1]! : v[0]! - 10, u = i < v.length ? v[i]! : v[v.length - 1]! + 10; if ([0.21, 0.5, 0.83].every(t => Math.abs(h(l + (u - l) * t)) < 1e-9)) sets.push(Interval(e2[i]!, e2[i + 1]!)); }
    return Intersection(Union(...sets, ...rest.map(r => FiniteSet(r))), domain);
  }
  for (const s of F) {
    if (real && isNumeric(s.base)) { const v = evalfC(s.base, 60); if (v && !B.isZero(v.im)) continue; }
    if (!s.period) { out.push(FiniteSet(s.base)); continue; }
    if (isFunc(domain, 'Interval')) { const z = zerosIn(g, x, domain.args[0], domain.args[1]); if (z) return Intersection(FiniteSet(...z), domain); }
    const [c] = coeffMul(s.period);
    out.push(new Func('ImageSet', [n, add(mul(isNeg(c) ? neg(s.period) : s.period, n), s.base), Integers]));
  }
  const r = Union(...out);
  return real && domain !== Reals ? Intersection(r, domain) : r;
}
/** Isolated zeros of a function with absolute values, ignoring branches on which it vanishes. */
function zerosIn2(g: Expr, x: Sym, _ks: Expr[]): Expr[] | undefined {
  const as = [...new Map([...preorder(g)].filter(p => isFunc(p, 'Abs') && !freeOf(p, x)).map(p => [p.key, p])).values()] as Func[], out: Expr[] = [];
  if (!as.length || as.length > 8) return undefined;
  for (let m = 0; m < 1 << as.length; m++) { let h = g; as.forEach((a, i) => { const s = m & (1 << i) ? neg(a.args[0]!) : a.args[0]!; h = transform(h, p => (same(p, a) ? s : p)); }); if (isZeroExpr(h)) continue; const z = X(() => families(h, x, true)); if (!z) return undefined; for (const s of z) if (isNumeric(s.base) && numericallyZero(subs(g, x, s.base))) out.push(s.base); }
  return out;
}
/** Solution set of an inequality or a boolean combination of relations in one real variable. */
export function solveInequality(r: Expr, x: Sym, domain: Expr = Reals): Expr {
  if (r === True) return Reals;
  if (r === False) return EmptySet;
  if (isFunc(r, 'And')) return Intersection(...r.args.map(a => solveInequality(a, x, domain)));
  if (isFunc(r, 'Or')) return Union(...r.args.map(a => solveInequality(a, x, domain)));
  if (isFunc(r, 'Eq') || isFunc(r, 'Ne')) return solveset(r, x, domain);
  if (!isRel(r)) throw new SolveError(`${r} is not an inequality`);
  const f = sub(r.args[0]!, r.args[1]!), strict = r.name === 'Lt' || r.name === 'Gt', wantPos = r.name === 'Gt' || r.name === 'Ge';
  if (f.free.size > 1) return symbolicInequality(f, r, x);
  const [a, b] = isFunc(domain, 'Interval') ? [domain.args[0]!, domain.args[1]!] : [noo, oo], fin = !isInfinite(a) && !isInfinite(b);
  const pts = new Map<string, Expr>(), z = zerosIn(f, x, fin ? a : undefined, fin ? b : undefined);
  if (!z) throw new SolveError(`cannot find all real zeros of ${f}${fin ? '' : '; restrict the domain to a bounded interval'}`);
  z.forEach(p => pts.set(p.key, p));
  const poles = new Set<string>(), put = (g: Expr) => { const q = freeOf(g, x) ? [] : zerosIn(g, x, fin ? a : undefined, fin ? b : undefined); if (!q) throw new SolveError(`cannot locate the singularities of ${f}`); q.forEach(p => { pts.set(p.key, p); poles.add(p.key); }); };
  for (const p of preorder(f)) { if (isPow(p) && !freeOf(p.base, x) && isRat(p.exp) && (!isInt(p.exp) || p.exp.p < 0n)) put(p.base); if (isFunc(p, 'log')) put(p.args[0]!); if (isFunc(p, 'tan') || isFunc(p, 'sec')) put(cos(p.args[0]!)); if (isFunc(p, 'cot') || isFunc(p, 'csc')) put(sin(p.args[0]!)); if (['asin', 'acos'].some(n => isFunc(p, n))) { put(sub(p.args[0]!, one)); put(add(p.args[0]!, one)); } }
  for (const k of kinks(f, x, fin ? a : undefined, fin ? b : undefined) ?? []) pts.set(k.key, k);
  const ps = [...pts.values()].sort((p, q) => compareNum(p, q) ?? 0), v = ps.map(p => p.toNumber()), h = lambdify(x, f), out: Expr[] = [];
  const good = (y: number) => (wantPos ? y > 0 : y < 0), lo = fin ? a.toNumber() : -Infinity, hi = fin ? b.toNumber() : Infinity, bd = [lo, ...v, hi], be = [a, ...ps, b];
  for (let i = 0; i + 1 < bd.length; i++) { const l = bd[i]!, u = bd[i + 1]!; if (u - l < 1e-14) continue; const m = l === -Infinity ? (u === Infinity ? 0.123 : u - 1) : u === Infinity ? l + 1 : (l + u) / 2, m2 = l === -Infinity && u !== Infinity ? u - 1e-3 : m; if (good(h(m)) || good(h(m2))) out.push(Interval(be[i]!, be[i + 1]!, true, true)); }
  for (const p of ps) { let ok = false; try { ok = truth(r, 100, new Map([[x.key, raw(p, 160)]])); } catch (e) { if (!(e instanceof NotNumeric) && !(e instanceof RangeError)) throw e; } if (ok && !(strict && z.some(q => same(q, p)))) out.push(FiniteSet(p)); }
  return Union(...out);
}
/** Linear inequalities with symbolic bounds of known coefficient sign. */
function symbolicInequality(f: Expr, r: Func, x: Sym): Expr {
  const p = polyIn(f, x); if (p?.length !== 2) throw new SolveError('inequality with parameters is not supported');
  const b = cancel(neg(div(p[0]!, p[1]!))), up = isPos(p[1]!) ? 1 : isNeg(p[1]!) ? -1 : 0; if (!up) throw new SolveError(`sign of ${p[1]} is unknown`);
  const gt = (r.name === 'Gt' || r.name === 'Ge') === up > 0, st = r.name === 'Gt' || r.name === 'Lt';
  return new Func('Interval', gt ? [b, oo, bool(st), True] : [noo, b, True, bool(st)]);
}
/** Inequalities as relations: reduceInequalities([x > 0, x**2 < 4], x). */
export function reduceInequalities(rs: ExprLike | ExprLike[], x0?: ExprLike): Expr {
  const r = And(...(isList(rs) ? rs : [rs]).map(S)); if (r === True || r === False) return r;
  const x = (x0 === undefined ? r.freeSymbols[0] : S(x0)) as Sym;
  return asRelational(solveInequality(r, x), x);
}
/** Solve a linear recurrence with constant coefficients: a(n+k) + ... = 0 given as coefficients [c0..ck]. */
export function rsolveCoeffs(c: ExprLike[], init: ExprLike[], n0: ExprLike = symbol('n', { integer: true })): Expr {
  const n = S(n0), rs = polyRoots(c.map(S)); if (!rs.complete) throw new SolveError('characteristic roots not available');
  const basis = rs.roots.flatMap(([r, m]) => Array.from({ length: m }, (_, j) => mul(pow(n, int(j)), pow(r, n))));
  const M = init.map((_, i) => basis.map(b => { const v = subs(b, n, int(i)); return isNumeric(v) ? simplify(v) : v; })), s = solveLinear(M, init.map(S)); if (!s) throw new SolveError('initial values are inconsistent');
  return add(...s.map((k, i) => mul(isNumeric(k) ? simplify(k) : k, basis[i]!)));
}
export { Eq, Or, I, sqrt, isNonneg, isMul, factorList, numericRoots, rat, together, diff, mapArgs, subsAll, reIm };
