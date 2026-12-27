/** Generalised power series (Puiseux with logarithms), limits by Gruntz' algorithm, Order terms. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, type Sym, S, Func, E, EulerGamma, I, add, addTerms, coeffMul, diff, div, dummy, exp, expand, func, half, hooks, int, inv, is, isAdd, isFunc, isInfinite, isInt, isMul, isNeg, isNum, isNumeric, isPos, isPow, isRat, isSym, mapArgs, mul, mulFactors, nan, neg, none, noo, one, oo, pi, pow, radd, rat, rcmp, rdiv, rfloor, rmul, rneg, rsub, same, sqrt, sub, subs, symbol, transform, tuple, two, zero, zoo, True, False, defs, structural, has, couldExtractMinus, bmod, iPiCoeff,
} from './core.ts';
import { evalfC, isZeroExpr } from './evalf.ts';
import { bernoulliNumber, cos, fact, floor, log, reIm, sin, isRel, sign, gamma, polygamma, erf, tan } from './functions.ts';

/** The expression has no expansion in powers of the variable (and its logarithm). */
export class NoSeries extends Error {}
export class LimitError extends Error {}
/** Truncated series: sum c*w^e + O(w^prec); prec undefined means exact. */
interface Ser { t: [Rat, Expr][]; prec?: Rat }
interface Ctx { w: Sym; lw: Expr; signOf: (e: Expr) => number; depth: number }

const minR = (a?: Rat, b?: Rat): Rat | undefined => (!a ? b : !b ? a : rcmp(a, b) <= 0 ? a : b);
const isZ = (e: Expr): boolean => e === zero || (e.kind !== 'rat' && e.kind !== 'sym' && isZeroExpr(e) === true);
function mkSer(ts: [Rat, Expr][], prec?: Rat): Ser {
  const m = new Map<string, [Rat, Expr[]]>();
  for (const [e, c] of ts) { if (prec && rcmp(e, prec) >= 0) continue; const h = m.get(e.key); if (h) h[1].push(c); else m.set(e.key, [e, [c]]); }
  const t = [...m.values()].map(([e, c]) => [e, c.length > 1 ? tidy(add(...c)) : c[0]!] as [Rat, Expr]).filter(([, c]) => !isZ(c)).sort((a, b) => rcmp(a[0], b[0]));
  return prec ? { t, prec } : { t };
}
const tidy = (e: Expr): Expr => (e.kind === 'rat' || isSym(e) ? e : expand(e, { log: false, powerBase: false, powerExp: false }));
const sAdd = (a: Ser, b: Ser): Ser => mkSer([...a.t, ...b.t], minR(a.prec, b.prec));
const sScale = (a: Ser, k: Expr, sh: Rat = zero): Ser => ({ t: a.t.map(([e, c]) => [radd(e, sh), tidy(mul(c, k))]), ...(a.prec ? { prec: radd(a.prec, sh) } : {}) });
const val = (a: Ser): Rat | undefined => a.t[0]?.[0] ?? a.prec;
function sMul(a: Ser, b: Ser, cap?: Rat): Ser {
  if ((!a.t.length && !a.prec) || (!b.t.length && !b.prec)) return { t: [] };
  const p = minR(minR(a.prec && radd(a.prec, val(b)!), b.prec && radd(b.prec, val(a)!)), cap), ts: [Rat, Expr][] = [];
  for (const [e, c] of a.t) for (const [f, d] of b.t) { const s = radd(e, f); if (p && rcmp(s, p) >= 0) break; ts.push([s, mul(c, d)]); }
  return mkSer(ts, p);
}
const cst = (c: Expr): Ser => ({ t: isZ(c) ? [] : [[zero, c]] });
/** Compose sum a_k u^k with a series u of positive valuation, up to absolute precision N. */
function compose(coef: (k: number) => Expr, u: Ser, N: Rat): Ser {
  const v = val(u);
  if (!v) return cst(coef(0));
  if (v.p <= 0n) throw new NoSeries('composition needs a vanishing argument');
  const K = Number(rfloor(rdiv(N, v))) + 1;
  if (K > 400) throw new NoSeries('too many terms');
  let r = mkSer([[zero, coef(0)]], N), p: Ser = { t: [[zero, one]] };
  for (let k = 1; k <= K; k++) {
    p = sMul(p, u, N);
    if (!p.t.length && !p.prec) break;
    const c = coef(k);
    if (c !== zero) r = sAdd(r, sScale(p, c)); else if (p.prec) r = { t: r.t, prec: minR(r.prec, p.prec)! };
    if (p.t.length === 0) break;
  }
  return r;
}
/** Split into singular/log part at or below w^0 and the vanishing remainder. */
const splitSer = (s: Ser): { polar: [Rat, Expr][]; c0: Expr; u: Ser } => ({
  polar: s.t.filter(([e]) => e.p < 0n), c0: s.t.find(([e]) => e.p === 0n)?.[1] ?? zero, u: { t: s.t.filter(([e]) => e.p > 0n), ...(s.prec ? { prec: s.prec } : {}) },
});
/** Expansion with at least one known term unless identically zero. */
function lead(e: Expr, c: Ctx, N: Rat): Ser {
  let n = N;
  for (let k = 0; k < 7; k++) { const s = ser(e, c, n); if (s.t.length || !s.prec) return s; n = rcmp(n, one) < 0 ? one : rmul(n, two); }
  if (isZeroExpr(e, true)) return { t: [] };
  throw new NoSeries('leading term not found');
}
/** Whether negative real leading coefficients are approached from below the cut. */
function belowCut(s: Ser, c: Expr): boolean {
  if (!isNeg(c)) return false;
  for (const [, d] of s.t.slice(1)) { const im = reIm(d)[1]; if (im !== zero) return isNeg(im); }
  return false;
}
function sPow(b: Ser, r: Rat, N: Rat): Ser {
  if (!b.t.length) { if (!b.prec) { if (r.p > 0n) return { t: [] }; throw new NoSeries('division by zero'); } throw new NoSeries('unknown leading term'); }
  if (isInt(r) && r.p >= 0n && r.p <= 8n) { let x: Ser = { t: [[zero, one]] }; for (let i = 0n; i < r.p; i++) x = sMul(x, b, i === r.p - 1n ? N : undefined); return x; }
  const [v, c] = b.t[0]!, ev = rmul(v, r), u = sScale({ t: b.t.slice(1), ...(b.prec ? { prec: b.prec } : {}) }, inv(c), rneg(v));
  let k = pow(c, r);
  if (!isInt(r) && belowCut(b, c)) k = mul(k, exp(mul(int(-2), pi, I, r)));
  const rel = rsub(N, ev);
  if (!u.t.length && !u.prec) return { t: [[ev, k]] };
  let bin: Rat = one; const bs = [one as Rat];
  const p = rel.p > 0n ? compose(i => { while (bs.length <= i) { const j = bs.length; bin = rmul(bin, rdiv(rsub(r, int(j - 1)), int(j))); bs.push(bin); } return bs[i]!; }, u, rel) : { t: [], prec: rel };
  if (rel.p <= 0n) return { t: [], prec: N };
  return sScale(p, k, ev);
}
function sExp(x: Ser, c: Ctx, N: Rat): Ser {
  const { polar, c0, u } = splitSer(x);
  if (polar.length) throw new NoSeries('essential singularity');
  // c0 may contain multiples of log(w)
  let sh: Rat = zero, k: Expr = one;
  if (isSym(c.lw) && c0.free.has(c.lw.key)) {
    const a = diff(c0, c.lw);
    if (!isRat(a)) throw new NoSeries('non-rational power');
    sh = a; k = exp(expand(sub(c0, mul(a, c.lw))));
  } else k = exp(c0);
  let f = 1n; const n = rsub(N, sh);
  if (n.p <= 0n) return { t: [], prec: N };
  const r = compose(i => { if (i) f *= BigInt(i); return rat(1n, f); }, u, n);
  return sScale(r, k, sh);
}
function sLog(s: Ser, c: Ctx, N: Rat): Ser {
  if (!s.t.length) throw new NoSeries('log of zero');
  const [v, k] = s.t[0]!, u = sScale({ t: s.t.slice(1), ...(s.prec ? { prec: s.prec } : {}) }, inv(k), rneg(v));
  let l = log(k);
  if (belowCut(s, k)) l = sub(l, mul(two, pi, I));
  const head = cst(add(l, mul(v, c.lw)));
  return !u.t.length && !u.prec ? head : sAdd(head, compose(i => (i ? rat(i % 2 ? 1 : -1, i) : zero), u, N));
}
/** Integrate F'(f) f' termwise; the constant is supplied. */
function viaDerivative(d: Expr, c0: Expr, c: Ctx, N: Rat): Ser {
  const s = ser(d, c, N);
  if (s.t.some(([e]) => e.key === '-1' || (isSym(c.lw) && false))) throw new NoSeries('logarithmic term');
  if (s.t.some(([, k]) => k.free.has(c.w.key) || (isSym(c.lw) && k.free.has(c.lw.key)))) throw new NoSeries('logarithmic coefficient');
  return mkSer([[zero, c0], ...s.t.map(([e, k]) => [radd(e, one), div(k, radd(e, one))] as [Rat, Expr])], s.prec ? radd(s.prec, one) : undefined);
}
const algebraicDerivative = new Set(['asin', 'acos', 'atan', 'acot', 'asinh', 'acosh', 'atanh', 'acoth', 'asec', 'acsc', 'erf', 'erfc', 'erfi', 'Si', 'Shi', 'fresnels', 'fresnelc']);

function ser(e: Expr, c: Ctx, N: Rat): Ser {
  if (!e.free.has(c.w.key)) return cst(e);
  if (e === c.w) return { t: [[one, one]] };
  if (++c.depth > 6000) throw new NoSeries('expansion too deep');
  switch (e.kind) {
    case 'add': return e.args.map(a => ser(a, c, N)).reduce(sAdd);
    case 'mul': {
      let ss = e.args.map(a => lead(a, c, N));
      if (ss.some(s => !s.t.length && !s.prec)) return { t: [] };
      const vs = ss.map(s => val(s)!), tot = vs.reduce(radd);
      ss = ss.map((s, i) => { const need = rsub(N, rsub(tot, vs[i]!)); return s.prec && rcmp(s.prec, need) < 0 ? ser(e.args[i]!, c, need) : s; });
      return ss.reduce((a, b) => sMul(a, b));
    }
    case 'pow': {
      const { base: b, exp: x } = e;
      if (b === E) return sExp(ser(x, c, rcmp(N, one) < 0 ? one : N), c, N);
      if (isRat(x)) {
        let s = lead(b, c, rcmp(N, one) < 0 ? one : N);
        if (s.t.length && s.prec) { const v = s.t[0]![0], need = radd(rsub(N, rmul(v, x)), v); if (rcmp(s.prec, need) < 0) s = ser(b, c, need); }
        return sPow(s, x, N);
      }
      if (b === c.w && !x.free.has(c.w.key)) throw new NoSeries('symbolic power');
      return sExp(ser(mul(x, log(b)), c, rcmp(N, one) < 0 ? one : N), c, N);
    }
    case 'func': return serFunc(e, c, N);
  }
  throw new NoSeries(e.kind);
}
function serFunc(e: Func, c: Ctx, N: Rat): Ser {
  const a = e.args[0]!, n1 = rcmp(N, one) < 0 ? one : N, go = (x: Expr) => ser(x, c, N);
  switch (e.name) {
    case 'log': { let s = lead(a, c, n1); const v = s.t[0]?.[0]; if (v && s.prec && rcmp(s.prec, radd(n1, v)) < 0) s = ser(a, c, radd(n1, v)); return sLog(s, c, N); }
    case 'sin': case 'cos': case 'sinh': case 'cosh': {
      const s = splitSer(ser(a, c, n1));
      if (s.polar.length) { if (e.name === 'sinh') return go(div(sub(exp(a), exp(neg(a))), two)); if (e.name === 'cosh') return go(div(add(exp(a), exp(neg(a))), two)); throw new NoSeries('oscillation'); }
      if (isSym(c.lw) && s.c0.free.has(c.lw.key)) throw new NoSeries('log argument');
      let f = 1n; const h = e.name.endsWith('h'), d0 = func(e.name, s.c0), d1 = h ? func(e.name === 'sinh' ? 'cosh' : 'sinh', s.c0) : e.name === 'sin' ? cos(s.c0) : neg(sin(s.c0));
      return compose(k => { if (k) f *= BigInt(k); const b = k % 2 ? d1 : d0; return mul(b, rat(!h && k % 4 >= 2 ? -1n : 1n, f)); }, s.u, N);
    }
    case 'tan': return go(div(sin(a), cos(a)));
    case 'cot': return go(div(cos(a), sin(a)));
    case 'sec': return go(inv(cos(a)));
    case 'csc': return go(inv(sin(a)));
    case 'tanh': return go(div(sub(one, exp(mul(int(-2), a))), add(one, exp(mul(int(-2), a)))));
    case 'coth': return go(div(add(one, exp(mul(int(-2), a))), sub(one, exp(mul(int(-2), a)))));
    case 'sech': return go(inv(func('cosh', a)));
    case 'csch': return go(inv(func('sinh', a)));
    case 'Abs': { const s = lead(a, c, N); if (!s.t.length) return s; const k = s.t[0]![1], g = c.signOf(k); if (g) return sScale(ser(a, c, N), int(g)); const [x, y] = reIm(k); if (y !== zero) return go(sqrt(add(pow(reIm(a)[0], two), pow(reIm(a)[1], two)))); void x; break; }
    case 'sign': { const s = lead(a, c, one); return s.t.length ? cst(int(c.signOf(s.t[0]![1]))) : { t: [] }; }
    case 'Heaviside': { const s = lead(a, c, one); return s.t.length ? cst(c.signOf(s.t[0]![1]) > 0 ? one : zero) : cst(e.args[1] ?? half); }
    case 'DiracDelta': return { t: [] };
    case 'floor': case 'ceiling': {
      const s = splitSer(lead(a, c, one));
      if (s.polar.length) throw new NoSeries('oscillation');
      const f = func(e.name, s.c0);
      if (is(s.c0, 'integer') || same(f, s.c0)) { const r = lead(sub(a, s.c0), c, one); if (!r.t.length) return cst(s.c0); const g = c.signOf(r.t[0]![1]); return cst(e.name === 'floor' ? (g < 0 ? sub(s.c0, one) : s.c0) : g > 0 ? add(s.c0, one) : s.c0); }
      return cst(f);
    }
    case 'frac': return go(sub(a, floor(a)));
    case 'Mod': return go(sub(a, mul(e.args[1]!, floor(div(a, e.args[1]!)))));
    case 'Max': case 'Min': return go(e.args.reduce((x, y) => { const s = lead(sub(x, y), c, one); return !s.t.length || c.signOf(s.t[0]![1]) > 0 === (e.name === 'Max') ? x : y; }));
    case 'Piecewise': for (const p of e.args) if (holds(p.args[1]!, c)) return go(p.args[0]!); throw new NoSeries('no branch');
    case 'gamma': case 'loggamma': {
      const s = splitSer(lead(a, c, one));
      if (s.polar.length) { if (e.name === 'gamma') return go(exp(stirling(a, N))); return go(stirling(a, N)); }
      if (isInt(s.c0) && s.c0.p <= 0n && e.name === 'gamma') { const m = -s.c0.p; const d: Expr[] = []; for (let i = 0n; i <= m; i++) d.push(add(a, int(i))); return go(div(gamma(add(a, int(m + 1n))), mul(...d))); }
      break;
    }
    case 'factorial': return go(gamma(add(a, one)));
    case 'binomial': { const b = e.args[1]!; return go(div(gamma(add(a, one)), mul(gamma(add(b, one)), gamma(add(a, neg(b), one))))); }
    case 'beta': return go(div(mul(gamma(a), gamma(e.args[1]!)), gamma(add(a, e.args[1]!))));
    case 'harmonic': if (e.args.length === 1) return go(add(polygamma(0, add(a, one)), EulerGamma)); break;
    case 'polygamma': {
      const z = e.args[1]!, s = splitSer(lead(z, c, one));
      if (!isInt(a)) break;
      const n = a.p;
      if (s.polar.length) return go(psiAsym(n, z, N));
      if (isInt(s.c0) && s.c0.p <= 0n) { const k = int((n & 1n ? -1n : 1n) * fact(n)), t: Expr[] = []; for (let i = 0n; i <= -s.c0.p; i++) t.push(neg(mul(k, pow(add(z, int(i)), int(-n - 1n))))); return go(add(polygamma(a, add(z, int(1n - s.c0.p))), ...t)); }
      break;
    }
    case 'Ei': case 'Ci': case 'Chi': {
      const s = splitSer(lead(a, c, one));
      if (!s.polar.length && s.c0 === zero) { // log + entire part
        const K = Number(rfloor(rdiv(n1, val(s.u) ?? one))) + 1, t: Expr[] = [];
        for (let k = 1; k <= K; k++) { if (e.name === 'Ei') t.push(div(pow(a, int(k)), int(BigInt(k) * fact(BigInt(k))))); else if (k % 2 === 0) t.push(div(mul(int(e.name === 'Ci' && k % 4 === 2 ? -1 : 1), pow(a, int(k))), int(BigInt(k) * fact(BigInt(k))))); }
        const r = go(add(EulerGamma, log(a), ...t)); return { t: r.t, prec: minR(r.prec, rmul(int(K + 1), val(s.u) ?? one))! };
      }
      if (s.polar.length && e.name === 'Ei') { const K = Number(rfloor(rdiv(radd(n1, one), rneg(s.polar[0]![0])))) + 3, t: Expr[] = []; for (let k = 0; k <= K; k++) t.push(mul(int(fact(BigInt(k))), pow(a, int(-k)))); return go(mul(exp(a), inv(a), add(...t))); }
      break;
    }
    case 'zeta': {
      const s = splitSer(lead(a, c, one));
      if (e.args.length === 1 && s.c0 === one && !s.polar.length) { const r = ser(add(inv(sub(a, one)), EulerGamma), c, one); return { t: r.t.filter(([x]) => x.p <= 0n), prec: val(s.u)! }; }
      if (s.polar.length && c.signOf(s.polar[0]![1]) > 0) return go(add(one, pow(two, neg(a)), pow(int(3), neg(a))));
      break;
    }
    case 'LambertW': { const s = splitSer(lead(a, c, one)); if (s.polar.length || same(s.c0, neg(inv(E)))) throw new NoSeries('LambertW'); if (s.c0 === zero && !e.args[1]) return compose(k => (k ? rat(BigInt(-k) ** BigInt(k - 1), fact(BigInt(k))) : zero), splitSer(ser(a, c, n1)).u, N); break; }
    case 'besselj': case 'besseli': {
      const z = e.args[1]!, s = splitSer(lead(z, c, one));
      if (!s.polar.length && s.c0 === zero && !a.free.has(c.w.key)) {
        const v = val(s.u) ?? one, K = Number(rfloor(rdiv(n1, rmul(two, v)))) + 1, t: Expr[] = [];
        for (let k = 0; k <= K; k++) t.push(mul(int(e.name === 'besselj' && k % 2 ? -1 : 1), inv(mul(int(fact(BigInt(k))), gamma(add(a, int(k + 1))))), pow(div(z, two), add(a, int(2 * k)))));
        const r = go(add(...t)); return { t: r.t, prec: minR(r.prec, rmul(int(2 * K + 2), v))! };
      }
      break;
    }
  }
  if (structural.has(e.name) || !defs.has(e.name)) {
    if (!defs.has(e.name) && e.args.length === 1) return taylor(e, 0, c, N);
    throw new NoSeries(e.name);
  }
  const wi = e.args.findIndex(x => x.free.has(c.w.key));
  if (e.args.filter(x => x.free.has(c.w.key)).length > 1) throw new NoSeries('several moving arguments');
  const s = splitSer(ser(e.args[wi]!, c, n1));
  if (s.polar.length || algebraicDerivative.has(e.name)) {
    if (isSym(c.lw) && s.c0.free.has(c.lw.key)) throw new NoSeries('log argument');
    let c0: Expr;
    if (s.polar.length) {
      const g = c.signOf(s.polar[0]![1]);
      c0 = func(e.name, ...e.args.map((x, i) => (i === wi ? (g > 0 ? oo : g < 0 ? noo : zoo) : x)));
      if (c0.kind === 'func' && c0.name === 'AccumBounds') throw new NoSeries('oscillation');
      if (!c0 || isInfinite(c0) || has(c0, oo) || has(c0, zoo) || has(c0, noo)) {
        const lr = hooks.ops.rewrite!(e, 'log'); // asinh, acosh at infinity
        if (!same(lr, e)) return go(lr);
        throw new NoSeries('unbounded function');
      }
      if (e.name === 'erf' || e.name === 'erfc') return go(e.name === 'erfc' && g > 0 ? erfcAsym(a, N) : e.name === 'erf' ? sub(c0, g > 0 ? erfcAsym(a, N) : neg(erfcAsym(neg(a), N))) : sub(two, erfcAsym(neg(a), N)));
    } else {
      c0 = func(e.name, s.c0);
      if (isInfinite(c0) || has(c0, oo) || has(c0, noo)) { const lr = hooks.ops.rewrite!(e, 'log'); if (!same(lr, e)) return go(lr); throw new NoSeries('singular'); }
      if (['asin', 'acos', 'atanh', 'acosh'].includes(e.name) && isNumeric(s.c0) && !isRegular(e.name, s.c0)) { const lr = hooks.ops.rewrite!(e, 'log'); return go(lr); }
    }
    if (algebraicDerivative.has(e.name)) return viaDerivative(diff(e, c.w), c0, c, rcmp(N, one) < 0 ? zero : N);
    throw new NoSeries('singular');
  }
  return taylor(e, wi, c, N);
}
/** asin/acos series through the derivative are fine strictly inside the cut plane. */
const isRegular = (n: string, z: Expr): boolean => { const v = z.toNumber(); return n === 'acosh' ? v >= 1 : v >= -1 && v <= 1; };
function taylor(e: Func, wi: number, c: Ctx, N: Rat): Ser {
  const s = splitSer(ser(e.args[wi]!, c, rcmp(N, one) < 0 ? one : N));
  if (s.polar.length || (isSym(c.lw) && s.c0.free.has(c.lw.key))) throw new NoSeries('singular');
  const u = dummy('u'); let d: Expr = new Func(e.name, e.args.map((x, i) => (i === wi ? u : x))), f = 1n;
  return compose(k => { if (k) { f *= BigInt(k); d = diff(d, u); } const v = subs(d, u, s.c0); if (isInfinite(v) || v === nan || has(v, zoo)) throw new NoSeries('singular'); return div(v, int(f)); }, s.u, N);
}
const terms = (N: Rat) => Math.max(3, Math.min(40, Number(rfloor(N)) + 3));
function stirling(z: Expr, N: Rat): Expr {
  const t: Expr[] = [mul(sub(z, half), log(z)), neg(z), div(log(mul(two, pi)), two)];
  for (let k = 1; k <= terms(N) / 2 + 1; k++) t.push(div(bernoulliNumber(2 * k), mul(int(2 * k * (2 * k - 1)), pow(z, int(2 * k - 1)))));
  return add(...t);
}
function psiAsym(n: bigint, z: Expr, N: Rat): Expr {
  const u = dummy('u'); const t: Expr[] = [log(u), neg(inv(mul(two, u)))];
  for (let k = 1; k <= terms(N) / 2 + 1; k++) t.push(neg(div(bernoulliNumber(2 * k), mul(int(2 * k), pow(u, int(2 * k))))));
  let e = add(...t); for (let i = 0n; i < n; i++) e = diff(e, u);
  return subs(e, u, z);
}
function erfcAsym(z: Expr, N: Rat): Expr {
  const t: Expr[] = []; let c: Rat = one;
  for (let k = 0; k <= terms(N) / 2 + 1; k++) { t.push(mul(c, pow(z, int(-2 * k)))); c = rmul(c, rat(-(2 * k + 1), 2)); }
  return mul(exp(neg(pow(z, two))), inv(mul(z, sqrt(pi))), add(...t));
}
/** Truth of a condition just next to the expansion point. */
function holds(cond: Expr, c: Ctx): boolean {
  if (cond === True) return true;
  if (cond === False) return false;
  if (isFunc(cond, 'And')) return cond.args.every(a => holds(a, c));
  if (isFunc(cond, 'Or')) return cond.args.some(a => holds(a, c));
  if (isFunc(cond, 'Not')) return !holds(cond.args[0]!, c);
  if (isRel(cond)) {
    const s = lead(sub(cond.args[0]!, cond.args[1]!), c, one), g = s.t.length ? c.signOf(s.t[0]![1]) : 0;
    switch (cond.name as string) { case 'Eq': return !s.t.length; case 'Ne': return !!s.t.length; case 'Lt': return g < 0; case 'Le': return g <= 0; case 'Gt': return g > 0; default: return g >= 0; }
  }
  throw new NoSeries('condition');
}
/** Sign of a coefficient (independent of w, possibly containing L = log w -> -oo). */
function coefSign(L: Sym) {
  return (k: Expr): number => {
    if (k.free.has(L.key)) { const p = hooks.ops.polyIn!(k, L) as Expr[] | undefined; if (!p) throw new NoSeries('sign of log'); return baseSign(p[p.length - 1]!) * (p.length % 2 ? 1 : -1); }
    return baseSign(k);
  };
}
function baseSign(k: Expr): number {
  if (isPos(k)) return 1;
  if (isNeg(k)) return -1;
  if (is(k, 'zero')) return 0;
  const x = hooks.ops.factor!(k); // e.g. a**2 + 2*a*b + b**2
  if (isPos(x)) return 1;
  if (isNeg(x)) return -1;
  throw new NoSeries(`sign of ${k} is unknown`);
}
const mkCtx = (w: Sym, L: Sym): Ctx => ({ w, lw: L, signOf: coefSign(L), depth: 0 });

// ---------------------------------------------------------------------------
// Limits
// ---------------------------------------------------------------------------
/** Combine c(L)*w^e with L = log(w) -> -oo. */
function resolveLead(s: Ser, L: Sym, depth: number): Expr {
  if (!s.t.length) return zero;
  const [e, k] = s.t[0]!;
  if (e.p > 0n) return zero;
  if (k.free.has(L.key)) {
    const x = dummy('x', { positive: true }), v = limitInf(subs(k, L, neg(x)), x, depth + 1);
    if (e.p === 0n || isInfinite(v)) return v;
    return v === zero ? (signInf(subs(k, L, neg(x)), x, depth + 1) > 0 ? oo : noo) : infSign(v);
  }
  return e.p === 0n ? k : infSign(k);
}
function infSign(k: Expr): Expr {
  if (is(k, 'real') === false || is(k, 'imaginary')) return isMul(k) && mulFactors(k).includes(I) && isRat(coeffMul(k)[0]) ? mul(oo, I, sign(div(k, I))) : mul(oo, sign(k));
  const g = tryNum(() => baseSign(k));
  if (g === undefined) return mul(oo, sign(k));
  return g > 0 ? oo : g < 0 ? noo : zero;
}
const tryNum = <T>(f: () => T): T | undefined => { try { return f(); } catch (e) { if (e instanceof NoSeries || e instanceof RangeError) return undefined; throw e; } };
/** Limit for x -> +oo. */
function limitInf(e: Expr, x: Sym, depth = 0): Expr {
  if (!e.free.has(x.key)) return e;
  if (depth > 28) throw new NoSeries('limit recursion too deep');
  if (e === x) return oo;
  if (['Si', 'Ci', 'fresnels', 'fresnelc', 'besselj', 'bessely'].some(n => has(e, n))) e = waveAsymptotics(e, x, depth);
  const cx = rotating(e, x, depth);
  if (cx) return cx;
  const osc = oscillation(e, x, depth);
  if (osc) return osc;
  // fast path: expansion in w = 1/x
  const w = dummy('w', { positive: true }), L = dummy('L', { real: true });
  const fast = tryNum(() => resolveLead(lead(powToExp(subs(e, x, inv(w))), mkCtx(w, L), one), L, depth));
  if (fast !== undefined && fast !== nan) return fast;
  return gruntz(tractable(powToExp(e), x, depth), x, depth);
}
const powToExp = (e: Expr): Expr => transform(e, t => (isPow(t) && t.base !== E && !isRat(t.exp) && t.exp.free.size > 0 && (t.free.size > t.exp.free.size || t.exp.args.length || isSym(t.exp)) ? exp(mul(t.exp, log(t.base))) : t));
/** Leading asymptotics of oscillating special functions with infinite argument. */
function waveAsymptotics(e: Expr, x: Sym, d: number): Expr {
  return transform(e, t => {
    if (t.kind !== 'func' || !['Si', 'Ci', 'fresnels', 'fresnelc', 'besselj', 'bessely'].includes(t.name) || !t.free.has(x.key)) return t;
    const z = t.args[t.args.length - 1]!, l = limitInf(z, x, d + 1);
    if (l === noo) { const m = func(t.name, ...t.args.slice(0, -1), neg(z)); return t.name === 'Si' || t.name.startsWith('f') ? neg(waveAsymptotics(m, x, d)) : t; }
    if (l !== oo) return t;
    const i = inv(z), q = mul(half, pi, pow(z, two)), pz = inv(mul(pi, z));
    switch (t.name) {
      case 'Si': return add(div(pi, two), neg(mul(cos(z), i)), neg(mul(sin(z), i, i)));
      case 'Ci': return sub(mul(sin(z), i), mul(cos(z), i, i));
      case 'fresnels': return sub(half, mul(cos(q), pz));
      case 'fresnelc': return add(half, mul(sin(q), pz));
      default: { const ph = sub(z, mul(half, pi, add(t.args[0]!, half))); return mul(sqrt(div(two, mul(pi, z))), t.name === 'besselj' ? cos(ph) : sin(ph)); }
    }
  });
}
/** Products containing exp(i*g) with g -> oo are decided by their modulus. */
function rotating(e: Expr, x: Sym, depth: number): Expr | undefined {
  e = powToExp(e);
  if (!has(e, I)) return undefined;
  const fs = mulFactors(e), es = fs.filter(f => isPow(f) && f.base === E && f.free.has(x.key));
  if (!es.length) return undefined;
  const t = expand(add(...es.map(f => (f as any).exp))), im: Expr[] = [], re: Expr[] = [];
  for (const u of addTerms(t)) if (mulFactors(u).includes(I)) im.push(div(u, I)); else re.push(u);
  if (!im.length) return undefined;
  const g = limitInf(add(...im), x, depth + 1);
  const rest = fs.filter(f => !es.includes(f));
  if (!isInfinite(g)) return isInfinite(limitInf(add(...re), x, depth + 1)) ? mul(exp(mul(I, g)), limitInf(mul(...rest, exp(add(...re))), x, depth + 1)) : undefined;
  const m = limitInf(func('Abs', mul(...rest, exp(add(...re)))), x, depth + 1);
  if (m === zero) return zero;
  if (m === oo) return zoo;
  throw new NoSeries('rotating phase');
}
/** Handle bounded oscillating parts sin(f), cos(f) with f -> oo. */
function oscillation(e: Expr, x: Sym, depth: number): Expr | undefined {
  const m = new Map<string, [Func, Sym]>(), unit = new Set<string>();
  let bad = false;
  const go = (t: Expr, den: boolean): Expr => {
    if (!t.free.has(x.key) || !t.args.length) return t;
    if ((isFunc(t, 'sin') || isFunc(t, 'cos'))) {
      const l = tryNum(() => limitInf(t.args[0]!, x, depth + 1));
      if (l && isInfinite(l)) { if (den) bad = true; let h = m.get(t.key); if (!h) m.set(t.key, (h = [t, dummy('b', { real: true })])); return h[1]; }
    }
    if (t.kind === 'func' && ['floor', 'ceiling', 'frac', 'Mod'].includes(t.name)) {
      const n = t.args[1] ?? one, l = t.free.has(x.key) && freeIn(n, x) ? tryNum(() => limitInf(t.args[0]!, x, depth + 1)) : undefined;
      if (l && isInfinite(l)) {
        // bounded fractional part b in [0, 1)
        const k = 'floor ' + t.args[0]!.key + n.key; let h = m.get(k); if (!h) m.set(k, (h = [t, dummy('b', { nonnegative: true })])); unit.add(h[1].key);
        const f = go(t.args[0]!, den);
        return t.name === 'floor' ? sub(f, h[1]) : t.name === 'ceiling' ? add(f, h[1]) : mul(n, h[1]);
      }
    }
    if (isPow(t) && isRat(t.exp) && t.exp.p < 0n) { const n = m.size, b = go(t.base, false); if (m.size > n || [...m.values()].some(([, s]) => b.free.has(s.key))) { const lt = tryNum(() => limitInf(b, x, depth + 1)); if (!lt || [...m.values()].some(([, s]) => lt.free.has(s.key))) bad = true; } return pow(b, t.exp); }
    if (t.kind === 'func' && ['tan', 'cot', 'sec', 'csc'].includes(t.name)) { const l = tryNum(() => limitInf(t.args[0]!, x, depth + 1)); if (l && isInfinite(l)) throw new LimitError(`${t} oscillates without bound`); }
    return mapArgs(t, a => go(a, den));
  };
  const f = go(e, false);
  if (!m.size) return undefined;
  if (bad) throw new NoSeries('oscillating denominator');
  const bs = [...m.values()].map(v => v[1]), l = limitInf(f, x, depth + 1);
  if (bs.every(b => !l.free.has(b.key))) return l;
  const zoomed = has(l, oo) || has(l, noo) || has(l, zoo);
  if (zoomed) return func('AccumBounds', noo, oo);
  if (bs.length === 1) {
    const p = hooks.ops.polyIn!(l, bs[0]!) as Expr[] | undefined;
    if (p && p.length === 2 && p.every(isNumeric) && unit.has(bs[0]!.key)) { const ends = [p[0]!, add(p[0]!, p[1]!)]; return func('AccumBounds', func('Min', ...ends), func('Max', ...ends)); }
    if (p && p.length === 2 && p.every(isNumeric)) { const r = func('Abs', p[1]!); return func('AccumBounds', sub(p[0]!, r), add(p[0]!, r)); }
    if (p && p.length === 3 && p[1] === zero && p.every(isNumeric)) { const ends = [p[0]!, add(p[0]!, p[2]!)]; return func('AccumBounds', func('Min', ...ends), func('Max', ...ends)); }
  }
  throw new NoSeries('oscillation');
}
const freeIn = (e: Expr, x: Sym) => !e.free.has(x.key);
/** Replace special functions with infinite argument by exp-log expressions. */
function tractable(e: Expr, x: Sym, depth: number): Expr {
  const six = int(6);
  const r = transform(e, t => {
    if (t.kind !== 'func' || !t.free.has(x.key)) return t;
    const a = t.args[0]!;
    switch (t.name) {
      case 'sinh': return div(sub(exp(a), exp(neg(a))), two);
      case 'cosh': return div(add(exp(a), exp(neg(a))), two);
      case 'tanh': return div(sub(exp(a), exp(neg(a))), add(exp(a), exp(neg(a))));
      case 'coth': return div(add(exp(a), exp(neg(a))), sub(exp(a), exp(neg(a))));
      case 'factorial': return tractable(gamma(add(a, one)), x, depth);
      case 'binomial': case 'beta': case 'harmonic': return t.name === 'binomial' ? tractable(div(gamma(add(a, one)), mul(gamma(add(t.args[1]!, one)), gamma(add(a, neg(t.args[1]!), one)))), x, depth) : t.name === 'beta' ? tractable(div(mul(gamma(a), gamma(t.args[1]!)), gamma(add(a, t.args[1]!))), x, depth) : t.args.length === 1 ? tractable(add(polygamma(0, add(a, one)), EulerGamma), x, depth) : t;
    }
    if (!['gamma', 'loggamma', 'erf', 'erfc', 'polygamma', 'zeta', 'Ei', 'Abs', 'sign', 'asinh', 'acosh'].includes(t.name)) return t;
    const z = t.name === 'polygamma' ? t.args[1]! : a, l = limitInf(z, x, depth + 1);
    switch (t.name) {
      case 'Abs': case 'sign': { const g = isInfinite(l) ? (l === oo ? 1 : -1) : baseSign(l) || signInf(z, x, depth + 1); return t.name === 'Abs' ? mul(int(g), a) : int(g); }
      case 'gamma': return l === oo ? exp(stirling(z, six)) : t;
      case 'loggamma': return l === oo ? stirling(z, six) : t;
      case 'polygamma': return l === oo && isInt(a) ? psiAsym(a.p, z, six) : t;
      case 'erf': return l === oo ? sub(one, erfcAsym(z, six)) : l === noo ? add(none, erfcAsym(neg(z), six)) : t;
      case 'erfc': return l === oo ? erfcAsym(z, six) : l === noo ? sub(two, erfcAsym(neg(z), six)) : t;
      case 'zeta': return l === oo ? add(one, exp(neg(mul(z, log(two))))) : t;
      case 'Ei': return l === oo || l === noo ? mul(exp(z), inv(z), add(one, inv(z), mul(two, pow(z, int(-2))), mul(six, pow(z, int(-3))))) : t;
      default: return isInfinite(l) ? hooks.ops.rewrite!(t, 'log') : t;
    }
  });
  return r;
}
// Gruntz' algorithm proper ----------------------------------------------------
type Mrv = Map<string, Expr>;
function mrv(e: Expr, x: Sym, d: number): Mrv {
  if (!e.free.has(x.key)) return new Map();
  if (e === x) return new Map([[x.key, x]]);
  if (isPow(e) && e.base === E) {
    const l = limitInf(e.exp, x, d + 1);
    return isInfinite(l) ? mrvMax(new Map([[e.key, e]]), mrv(e.exp, x, d), x, d) : mrv(e.exp, x, d);
  }
  return e.args.map(a => mrv(a, x, d)).reduce((a, b) => mrvMax(a, b, x, d), new Map());
}
const logOf = (e: Expr): Expr => (isPow(e) && e.base === E ? e.exp : log(e));
function mrvMax(a: Mrv, b: Mrv, x: Sym, d: number): Mrv {
  if (!a.size) return b;
  if (!b.size) return a;
  for (const k of a.keys()) if (b.has(k)) return new Map([...a, ...b]);
  const p = [...a.values()][0]!, q = [...b.values()][0]!;
  const l = limitInf(div(logOf(p), logOf(q)), x, d + 1);
  return l === zero ? b : isInfinite(l) ? a : new Map([...a, ...b]);
}
function signInf(e: Expr, x: Sym, d: number): number {
  if (!e.free.has(x.key)) return baseSign(e);
  if (e === x) return 1;
  if (isMul(e)) return e.args.reduce((s, a) => s * signInf(a, x, d), 1);
  if (isPow(e) && e.base === E) return 1;
  if (isPow(e) && signInf(e.base, x, d) > 0) return 1;
  if (isFunc(e, 'log')) return signInf(sub(e.args[0]!, one), x, d);
  const [c] = leadTerm(e, x, d);
  return signInf(c, x, d + 1);
}
function leadTerm(e: Expr, x: Sym, d: number): [Expr, Rat] {
  if (d > 30) throw new NoSeries('limit recursion too deep');
  let om = mrv(e, x, d);
  if (!om.size) return [e, zero];
  let up = 0;
  while (om.has(x.key)) { if (++up > 4) throw new NoSeries('logarithmic tower too high'); e = subs(e, x, exp(x)); om = mrv(e, x, d); }
  const list = [...om.values()].sort((a, b) => b.key.length - a.key.length), g = list[list.length - 1]! as any;
  const sg = signInf(g.exp, x, d + 1), w = dummy('w', { positive: true });
  // w = g^(-sg) -> 0+
  const m: [Expr, Expr][] = [];
  for (const f of list as any[]) {
    let c = limitInf(div(f.exp, g.exp), x, d + 1);
    if (!isRat(c)) {
      // irrational ratio such as log(3)/log(2): order exponents by a 40-digit rational stand-in
      const v = isNumeric(c) ? evalfC(c, 140) : undefined;
      if (!v || !B.isZero(v.im)) throw new NoSeries('incommensurable exponentials');
      const q = rat(B.floor(B.ldexp(v.re, 130)), 1n << 130n);
      m.push([f, mul(exp(expand(sub(f.exp, mul(c, g.exp)))), pow(w, rmul(q, int(-sg))))]);
      continue;
    }
    m.push([f, mul(exp(expand(sub(f.exp, mul(c, g.exp)))), pow(w, rmul(c, int(-sg))))]);
  }
  let f: Expr = e;
  for (const [a, b] of m) f = replaceExact(f, a, b);
  let lw: Expr = mul(int(-sg), g.exp);
  const ctx: Ctx = { w, lw, depth: 0, signOf: k => signInf(k, x, d + 1) };
  const s = lead(f, ctx, one);
  if (!s.t.length) return [zero, zero];
  let [ex, k] = s.t[0]!;
  for (; up; up--) k = subs(k, x, log(x));
  return [k, ex];
}
const replaceExact = (e: Expr, a: Expr, b: Expr): Expr => (same(e, a) ? b : mapArgs(e, t => replaceExact(t, a, b)));
function gruntz(e: Expr, x: Sym, d: number): Expr {
  if (!e.free.has(x.key)) return e;
  if (isPow(e) && e.base === E) { const l = limitInf(e.exp, x, d + 1); return l === oo ? oo : l === noo ? zero : l.kind === 'func' && l.name === 'AccumBounds' ? new Func('AccumBounds', l.args.map(a => exp(a))) : exp(l); }
  const [c, ex] = leadTerm(e, x, d);
  if (ex.p > 0n) return zero;
  if (ex.p < 0n) { const s = tryNum(() => signInf(c, x, d + 1)); if (s === undefined) { const l = limitInf(c, x, d + 1); return infSign(l); } return s > 0 ? oo : noo; }
  return limitInf(c, x, d + 1);
}

/** Simplify a limit value lightly. */
const polish = (e: Expr): Expr => { if (e.kind !== 'add' && e.kind !== 'mul' && e.kind !== 'pow' && e.kind !== 'func') return e; if (has(e, oo) || has(e, noo) || has(e, zoo)) return e; const s = hooks.ops.simplify!(e); return s; };
/**
 * limit(e, x, a, dir). `dir` is '+', '-' or '+-'. As in SymPy the default is the
 * limit from the right. Returns an unevaluated Limit when no answer is found and
 * throws LimitError when a two-sided limit provably does not exist.
 */
export function limit(e0: ExprLike, x0: ExprLike, a0: ExprLike, dir = '+'): Expr {
  const e = S(e0), x = S(x0), a = S(a0);
  if (!isSym(x)) throw new TypeError('limit variable must be a symbol');
  if (e.kind === 'func' && ['Tuple', 'List'].includes(e.name)) return mapArgs(e, t => limit(t, x, a, dir));
  if (!e.free.has(x.key)) return e;
  if (dir === '+-' && !isInfinite(a)) {
    const r = limit(e, x, a, '+'), l = limit(e, x, a, '-');
    if (isFunc(r, 'Limit') || isFunc(l, 'Limit')) return unev(e, x, a, dir);
    if (same(r, l) || hooks.ops.simplify!(sub(r, l)) === zero) return r;
    if (isInfinite(r) && isInfinite(l)) return zoo;
    throw new LimitError(`The limit does not exist since left hand limit = ${l} and right hand limit = ${r}`);
  }
  const y = dummy('x', { positive: true });
  const f = a === oo || a === zoo ? subs(e, x, y) : a === noo ? subs(e, x, neg(y)) : subs(e, x, dir === '-' ? sub(a, inv(y)) : add(a, inv(y)));
  try { return polish(limitInf(f, y)); } catch (err) {
    if ((globalThis as any).DBG) console.error(err);
    if (!(err instanceof NoSeries) && !(err instanceof RangeError)) throw err;
    // direct substitution as a last resort for functions regular at the point
    return unev(e, x, a, dir);
  }
}
const unev = (e: Expr, x: Expr, a: Expr, dir: string): Expr => new Func('Limit', [e, x, a, symbol(dir)]);

// ---------------------------------------------------------------------------
// Series and Order terms
// ---------------------------------------------------------------------------
/** O(expr) for x -> point. */
export function Order(e: ExprLike, x?: ExprLike, a: ExprLike = 0): Expr {
  const v = S(e), s = x === undefined ? v.freeSymbols[0] : S(x);
  if (!s) return new Func('O', [one, dummy('x'), zero]);
  if (v === zero) return zero;
  const [, r] = stripConst(v, s);
  return new Func('O', [r, s, S(a)]);
}
const stripConst = (e: Expr, x: Expr): [Expr, Expr] => { const c: Expr[] = [], r: Expr[] = []; for (const f of mulFactors(e)) (f.free.has(x.key) ? r : c).push(f); return [mul(...c), mul(...r)]; };
/** Exponent of the leading power of (x - a) (or 1/x at infinity) in a term. */
function ldegree(t: Expr, x: Expr, a: Expr = zero): number | undefined {
  if (!t.free.has(x.key)) return 0;
  const w = dummy('w', { positive: true }), L = dummy('L', { real: true });
  const f = isInfinite(a) ? subs(t, x, a === oo ? inv(w) : neg(inv(w))) : subs(t, x, add(a, w));
  const s = tryNum(() => lead(f, mkCtx(w, L), one));
  return s?.t.length ? Number(s.t[0]![0].p) / Number(s.t[0]![0].q) : undefined;
}
hooks.ops.ldegree = ldegree;
hooks.addOrder = ts => {
  const os = ts.filter(t => isFunc(t, 'O')) as Func[];
  let o = os[0]!, d = ldegree(o.args[0]!, o.args[1]!, o.args[2]) ?? 0;
  for (const p of os.slice(1)) { const k = ldegree(p.args[0]!, p.args[1]!, p.args[2]) ?? 0; if (k < d) { d = k; o = p; } }
  const rest = ts.filter(t => !isFunc(t, 'O') && (ldegree(t, o.args[1]!, o.args[2]) ?? -Infinity) < d);
  const cls = add(symbol('a'), symbol('b')).constructor as any;
  const poly = add(...rest);
  return poly === zero ? o : new cls([...addTerms(poly), o]);
};
hooks.mulOrder = fs => {
  const os = fs.filter(t => isFunc(t, 'O')) as Func[], o = os[0]!;
  return Order(mul(...fs.filter(t => !isFunc(t, 'O')), ...os.map(p => p.args[0]!)), o.args[1]!, o.args[2]!);
};
hooks.ops.powOrder = (o: Func, e: Expr) => Order(pow(o.args[0]!, e), o.args[1]!, o.args[2]!);
export function removeO(e: Expr): Expr { return isAdd(e) ? add(...e.args.filter(t => !isFunc(t, 'O'))) : isFunc(e, 'O') ? zero : e; }
/** Series expansion about x = a up to O((x-a)**n). */
export function series(e0: ExprLike, x0?: ExprLike, a0: ExprLike = 0, n = 6, dir = '+'): Expr {
  const e = S(e0), x = x0 === undefined ? e.freeSymbols[0] : S(x0), a = S(a0);
  if (!x || !e.free.has(x.key)) return e;
  if (!isSym(x)) throw new TypeError('series variable must be a symbol');
  const w = dummy('w', { positive: true }), L = dummy('L', { real: true });
  const inf = isInfinite(a), sg = a === noo || dir === '-' ? none : one, f = inf ? subs(e, x, mul(sg, inv(w))) : subs(e, x, add(a, mul(sg, w)));
  const h = inf ? inv(mul(sg, x)) : mul(sg, sub(x, a));
  let N: Rat = int(n), s: Ser = { t: [] };
  try {
    for (let i = 0; i < 8; i++) { s = ser(powToExp(f), mkCtx(w, L), N); if (!s.prec || rcmp(s.prec, int(n)) >= 0) break; N = radd(N, radd(rsub(int(n), s.prec), one)); }
  } catch (err) { if (err instanceof NoSeries) throw new NoSeries(`no power series for ${e} at ${a}: ${err.message}`); throw err; }
  const out = s.t.filter(([k]) => rcmp(k, int(n)) < 0).map(([k, c]) => mul(subs(coefTidy(c), L, log(h)), pow(h, k)));
  const poly = out;
  let lg = 0;
  if (s.t.some(([, c]) => c.free.has(L.key))) {
    // the neglected term may carry powers of log(x): O(x^3 log(x)^3) is not O(x^3)
    const more = tryNum(() => ser(powToExp(f), mkCtx(w, L), int(n + 1)))?.t.find(([k]) => rcmp(k, int(n)) >= 0);
    if (more) lg = Math.max(0, ((hooks.ops.polyIn!(more[1], L) as Expr[] | undefined)?.length ?? 1) - 1);
  }
  if (!s.prec && s.t.length === out.length) return add(...poly);
  const o = new Func('O', [mul(inf ? pow(inv(x), int(n)) : pow(h, int(n)), pow(log(h), int(lg))), x, a]);
  return add(...poly, o);
}
const coefTidy = (c: Expr): Expr => { if (!c.args.length) return c; const r = hooks.ops.cancel!(c); const e = expand(c, { log: false, powerBase: false }); return hooks.ops.countOps!(e) <= hooks.ops.countOps!(r) ? e : r; };
/** Coefficients of a Laurent expansion: used for residues. */
export function residue(e0: ExprLike, x0: ExprLike, a0: ExprLike): Expr {
  const e = S(e0), x = S(x0), a = S(a0), w = dummy('w'), L = dummy('L', { real: true });
  const s = ser(powToExp(subs(e, x, add(a, w))), mkCtx(w, L), one), t = s.t.find(([k]) => k.key === '-1');
  return t ? polish(t[1]) : zero;
}
hooks.ops.limit = limit; hooks.ops.series = series;
export { limitInf, tan, erf, B, evalfC, bmod, iPiCoeff, couldExtractMinus, tuple, isNum };
