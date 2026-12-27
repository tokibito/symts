/** Arbitrary precision numerical evaluation with automatic control of cancellation. */
import * as B from './bigfloat.ts';
import type { BC, BF } from './bigfloat.ts';
import { type Expr, type ExprLike, type Rat, S, Flt, checkTime, add, mul, complexFloat, defs, digitsToBits, hooks, isInt, mapArgs, nan, structural, zero, oo, noo, zoo, False, isNumeric } from './core.ts';

export class NotNumeric extends Error {}
/** Evaluators for heads that bind variables: they receive the unevaluated node. */
export const special = new Map<string, (e: Expr, prec: number) => BC>();
export type Env = ReadonlyMap<string, BC>;

export function raw(e: Expr, p: number, env?: Env): BC {
  switch (e.kind) {
    case 'rat': return B.C(e.q === 1n ? B.rnd(B.fromInt(e.p), p) : B.fromRat(e.p, e.q, p));
    case 'float': return B.C(e.v);
    case 'sym': { const v = env?.get(e.key); if (v) return v; throw new NotNumeric(`${e.name} has no value`); }
    case 'const':
      switch (e.name) {
        case 'pi': return B.C(B.pi(p));
        case 'E': return B.C(B.exp(B.ONE, p));
        case 'I': return B.CI;
        case 'EulerGamma': return B.C(B.euler(p));
        case 'Catalan': return B.C(B.catalan(p));
        case 'GoldenRatio': return B.C(B.ldexp(B.add(B.ONE, B.sqrt(B.fromInt(5), p), p), -1));
      }
      throw new NotNumeric(e.name);
    case 'add': return e.args.map(a => raw(a, p, env)).reduce((a, b) => B.cadd(a, b, p));
    case 'mul': {
      let r = B.C1;
      for (const a of e.args) r = B.cmul(r, raw(a, p, env), p);
      return r;
    }
    case 'pow': {
      checkTime();
      if (e.base.kind === 'const' && e.base.name === 'E') return B.cexp(raw(e.exp, p + 10, env), p);
      const b = raw(e.base, p + 10, env);
      if (isInt(e.exp) && e.exp.p < 1n << 60n && e.exp.p > -(1n << 60n)) return B.cpowi(b, e.exp.p, p);
      return B.cpow(b, raw(e.exp, p + 10, env), p);
    }
    case 'func': {
      checkTime();
      if (e.name === 'Piecewise') {
        for (const pr of e.args) {
          const c = env ? truth(pr.args[1]!, p, env) : pr.args[1]!.kind === 'const' ? (pr.args[1] as any).name === 'True' : truth(pr.args[1]!, p, new Map());
          if (c) return raw(pr.args[0]!, p, env);
        }
        throw new NotNumeric('no Piecewise branch applies');
      }
      const s = special.get(e.name);
      if (s) return s(env ? bind(e, env) : e, p);
      const d = defs.get(e.name)?.evalf;
      if (!d || structural.has(e.name)) throw new NotNumeric(e.name);
      const r = d(e.args.map(a => raw(a, p + 10, env)), p);
      if (!r) throw new NotNumeric(e.name);
      return r;
    }
  }
}
const bind = (e: Expr, env: Env): Expr => {
  for (const s of e.freeSymbols) { const v = env.get(s.key); if (v) e = e.subs(s, complexFloat(v, 50)); }
  return e;
};
/** Truth value of a relational or boolean expression at a numeric point. */
export function truth(c: Expr, p: number, env: Env): boolean {
  if (c.kind === 'const') return c.name === 'True';
  if (c.kind !== 'func') throw new NotNumeric('not a condition');
  switch (c.name) {
    case 'And': return c.args.every(a => truth(a, p, env));
    case 'Or': return c.args.some(a => truth(a, p, env));
    case 'Not': return !truth(c.args[0]!, p, env);
  }
  const inf = (e: Expr) => (e === oo ? 1 : e === noo ? -1 : 0);
  const [a, b] = c.args as [Expr, Expr];
  let s: number;
  if (inf(a) || inf(b)) s = inf(a) - inf(b);
  else {
    const d = B.csub(raw(a, p, env), raw(b, p, env), p);
    if (!B.isZero(d.im) && B.mag(d.im) > -p / 2) { if (c.name === 'Eq') return false; if (c.name === 'Ne') return true; throw new NotNumeric('complex comparison'); }
    s = B.mag(d.re) < -p * 0.8 ? 0 : B.sgn(d.re);
  }
  switch (c.name) {
    case 'Eq': return s === 0;
    case 'Ne': return s !== 0;
    case 'Lt': return s < 0;
    case 'Le': return s <= 0;
    case 'Gt': return s > 0;
    case 'Ge': return s >= 0;
  }
  throw new NotNumeric(c.name);
}

/**
 * Evaluate to `prec` correct bits. The working precision is raised until two
 * successive runs agree, so cancellation cannot silently destroy digits.
 * Components indistinguishable from zero are returned as exact zeros.
 */
export function evalfC(e: Expr, prec: number): BC | undefined {
  if (e.free.size || e === nan || e === oo || e === noo || e === zoo) return undefined;
  if (e.kind === 'rat' || e.kind === 'float') return raw(e, prec + 5);
  try {
    let prev = raw(e, prec + 15);
    for (let wp = prec + 45, k = 0; k < 7; k++, wp = Math.ceil(wp * 1.8)) {
      const cur = raw(e, wp), top = B.cmag(cur), out: BF[] = [];
      let ok = true;
      for (const [a, b] of [[prev.re, cur.re], [prev.im, cur.im]] as [BF, BF][]) {
        if (B.isZero(b)) { out.push(b); if (!B.isZero(a) && B.mag(a) > top - prec) ok = false; continue; }
        const d = B.mag(B.sub(a, b, 60));
        if (d <= B.mag(b) - prec) { out.push(B.rnd(b, prec + 5)); continue; }
        // shrinking with the precision: numerically zero
        if (B.mag(b) < -wp * 0.6 && k >= 2) { out.push(B.ZERO); continue; }
        ok = false;
      }
      if (ok) return B.C(out[0]!, out[1]!);
      prev = cur;
    }
    return undefined;
  } catch (err) {
    if (err instanceof NotNumeric || err instanceof RangeError) return undefined;
    throw err;
  }
}
hooks.evalfC = evalfC;

/** Numerical value with the given number of significant decimal digits. */
export function N(x: ExprLike, digits = 15): Expr {
  const e = S(x);
  if (e.kind === 'float') return e.digits <= digits ? e : new Flt(e.v, digits);
  if (e.kind === 'const' && !isNumeric(e)) return e;
  if (!e.free.size && !(e.kind === 'func' && structural.has(e.name) && !special.has(e.name) && e.name !== 'Piecewise')) {
    if (e === (e as any) && e.kind === 'const' && e.name === 'I') return e;
    const v = evalfC(e, digitsToBits(digits));
    if (v) return complexFloat(v, digits);
  }
  if (e.kind === 'rat' || e === False) return e;
  if (e.kind === 'pow' && e.exp.kind === 'rat') return isInt(e.exp) ? mapArgs(e, a => (a === e.exp ? a : N(a, digits))) : N(e.base, digits).pow(N(e.exp, digits));
  if (e.kind === 'func' && ['Integral', 'Sum', 'Product', 'Limit', 'Derivative', 'O', 'Subs'].includes(e.name)) return e;
  if (e.kind === 'add') return add(...e.args.map(a => N(a, digits)));
  if (e.kind === 'mul') return mul(...e.args.map(a => N(a, digits)));
  return mapArgs(e, a => N(a, digits));
}
hooks.ops.N = N;
/** Numerically test for zero; undefined when it cannot be decided. */
export function numericallyZero(e: Expr): boolean | undefined {
  if (e === zero) return true;
  const v = evalfC(e, 50);
  return v ? B.cisZero(v) || B.cmag(v) < -150 : undefined;
}
export type { Rat };

// ---- probabilistic identity testing --------------------------------------------
let seed = 20240607;
const rand = () => { seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
/** Random numeric point respecting the symbol's assumptions (complex when unrestricted). */
export function samplePoint(e: Expr, real = false): Map<string, BC> {
  const m = new Map<string, BC>();
  for (const s of e.free.values()) {
    const a = s.assumptions, r = () => B.fromNumber(0.07 * 60 ** rand());
    if (a.integer) { const k = BigInt(3 + Math.floor(rand() * 9)) * 2n + (a.odd ? 1n : a.even ? 0n : BigInt(Math.floor(rand() * 2))); m.set(s.key, B.cint(a.negative || a.nonpositive ? -k : k)); continue; }
    let v = r();
    if (a.negative || a.nonpositive) v = B.neg(v);
    else if (!a.positive && !a.nonnegative && rand() < 0.5) v = B.neg(v);
    m.set(s.key, a.imaginary ? B.C(B.ZERO, v) : a.real || real || a.positive || a.negative ? B.C(v) : B.C(v, rand() < 0.5 ? r() : B.neg(r())));
  }
  return m;
}
/** Value at a point with an estimate of whether it vanishes. */
export function zeroAt(e: Expr, env: Env): boolean | undefined {
  try {
    const terms = e.kind === 'add' ? e.args : [e];
    for (const p of [80, 260]) {
      const vs = terms.map(t => raw(t, p, env)), s = vs.reduce((a, b) => B.cadd(a, b, p)), top = Math.max(...vs.map(B.cmag));
      if (B.cisZero(s)) continue;
      if (B.cmag(s) > top - p * 0.6) return false;
    }
    return true;
  } catch (err) { if (err instanceof NotNumeric || err instanceof RangeError) return undefined; throw err; }
}
const branchy = new Set(['log', 'asin', 'acos', 'atan', 'acot', 'asinh', 'acosh', 'atanh', 'arg', 'LambertW', 'polylog', 'Ei', 'Ci', 'Chi', 'loggamma']);
const steps = new Set(['Heaviside', 'Piecewise', 'floor', 'ceiling', 'Mod', 'frac', 'Max', 'Min', 'sign', 'KroneckerDelta', 'DiracDelta']);
const stepped = (e: Expr): boolean => (e.kind === 'func' && steps.has(e.name)) || e.args.some(stepped);
const hasBranches = (e: Expr): boolean => (e.kind === 'func' && branchy.has(e.name)) || (e.kind === 'pow' && !isInt(e.exp) && !(e.base.kind === 'const' && e.base.name === 'E')) || e.args.some(hasBranches);
/**
 * Decide whether an expression is identically zero by evaluating it at random points.
 * `false` is certain; `true` holds with overwhelming probability; undefined if untestable.
 */
export function isZeroExpr(e: Expr, real = false): boolean | undefined {
  if (e === zero) return true;
  if (e.kind === 'rat' || e.kind === 'sym') return false;
  if (!e.free.size) { const n = numericallyZero(e); return n; }
  let hits = 0;
  if (!real && hasBranches(e)) {
    // identities such as log(x) + log(y) = log(x*y) fail only in part of the plane:
    // probe all four quadrants (and |Im| > pi) so that products cross the branch cuts
    const free = [...e.free.values()].filter(s => !Object.keys(s.assumptions).length), n = Math.min(free.length, 3);
    for (const side of [-1, 1, 3]) for (let m = 0; m < 1 << n; m++) {
      const env = samplePoint(e);
      free.forEach((s, i) => { const v = B.fromNumber(side === 3 ? 3.3 + rand() * 2 : 0.4 + rand() * 2); env.set(s.key, B.C(side < 0 ? B.neg(v) : v, i < n && m & (1 << i) ? v : B.neg(v))); });
      const r = zeroAt(e, env); if (r === false) return false; if (r) hits++;
    }
    if (free.length && !hits) return undefined;
    hits = Math.min(hits, 2);
  }
  const ints = [...e.free.values()].filter(s => s.assumptions.integer);
  if (ints.length > 1) {
    // binomial(n, k) vanishes for k > n: try every relative order of the integers (up to rotation)
    for (let k = 0; k < 2 * ints.length; k++) {
      const env = samplePoint(e, real);
      ints.forEach((s, i) => { const j = (i + k) % ints.length, rank = k < ints.length ? j : ints.length - 1 - j, a = s.assumptions, v = 4 + 8 * rank + 2 * Math.floor(rand() * 3) + (a.odd ? 1 : a.even ? 0 : Math.floor(rand() * 2)); env.set(s.key, B.cint(a.negative || a.nonpositive ? -v : v)); });
      const r = zeroAt(e, env); if (r === false) return false; if (r) hits++;
    }
    hits = Math.min(hits, 2);
  }
  for (let i = 0; i < 6 && hits < 3; i++) {
    const r = zeroAt(e, samplePoint(e, real));
    if (r === false) return false;
    if (r) hits++;
  }
  // step functions can vanish on every sampled point without being zero
  return hits >= 2 && !stepped(e) ? true : undefined;
}
