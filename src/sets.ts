/** Real sets: intervals, finite sets, unions, intersections and complements. */
import { type Expr, type ExprLike, S, Func, False, True, EmptySet, Reals, Integers, Naturals, Naturals0, Rationals, Complexes, bool, compareNum, defs, func, hooks, is, isFunc, isInt, noo, oo, same, isInfinite, isNumeric } from './core.ts';
import { And, Eq, Ge, Gt, Le, Lt, Or, floorNumeric } from './functions.ts';

export const Interval = (a: ExprLike, b: ExprLike, leftOpen = false, rightOpen = false): Expr => func('Interval', a, b, bool(leftOpen), bool(rightOpen));
export const FiniteSet = (...a: ExprLike[]): Expr => func('FiniteSet', ...a);
export const Union = (...a: Expr[]): Expr => func('Union', ...a);
export const Intersection = (...a: Expr[]): Expr => func('Intersection', ...a);
export const Complement = (a: Expr, b: Expr): Expr => func('Complement', a, b);

/** One maximal piece of a real set. */
interface Piece { a: Expr; b: Expr; lo: boolean; ro: boolean }
/** Decompose into ordered pieces; undefined for sets that are not finite unions of intervals. */
function pieces(s: Expr): Piece[] | undefined {
  if (s === EmptySet) return [];
  if (s === Reals) return [{ a: noo, b: oo, lo: true, ro: true }];
  if (isFunc(s, 'Interval')) return [{ a: s.args[0]!, b: s.args[1]!, lo: s.args[2] === True, ro: s.args[3] === True }];
  if (isFunc(s, 'FiniteSet')) return s.args.every(isNumeric) && s.args.every(x => is(x, 'real')) ? s.args.map(x => ({ a: x, b: x, lo: false, ro: false })) : undefined;
  if (isFunc(s, 'Union')) { const p = s.args.map(pieces); return p.every(Boolean) ? (p as Piece[][]).flat() : undefined; }
  return undefined;
}
const cmp = (a: Expr, b: Expr): number => { const c = compareNum(a, b); if (c === undefined) throw new RangeError(`cannot order ${a} and ${b}`); return c; };
function build(ps: Piece[]): Expr {
  ps = ps.filter(p => { const c = cmp(p.a, p.b); return c < 0 || (c === 0 && !p.lo && !p.ro); }).sort((p, q) => cmp(p.a, q.a) || Number(p.lo) - Number(q.lo));
  const out: Piece[] = [];
  for (const p of ps) {
    const l = out[out.length - 1];
    if (l) { const c = cmp(p.a, l.b); if (c < 0 || (c === 0 && !(p.lo && l.ro))) { const d = cmp(p.b, l.b); if (d > 0) { l.b = p.b; l.ro = p.ro; } else if (d === 0) l.ro = l.ro && p.ro; continue; } }
    out.push({ ...p });
  }
  const pts = out.filter(p => same(p.a, p.b)), iv = out.filter(p => !same(p.a, p.b));
  const sets: Expr[] = iv.map(p => (p.a === noo && p.b === oo ? Reals : new Func('Interval', [p.a, p.b, bool(p.lo || isInfinite(p.a)), bool(p.ro || isInfinite(p.b))])));
  if (pts.length) sets.push(new Func('FiniteSet', pts.map(p => p.a)));
  return sets.length === 0 ? EmptySet : sets.length === 1 ? sets[0]! : new Func('Union', sets);
}
const complementR = (ps: Piece[]): Piece[] => {
  const n = pieces(build(ps))!.sort((p, q) => cmp(p.a, q.a)), out: Piece[] = [];
  let a: Expr = noo, lo = true;
  for (const p of n) { out.push({ a, b: p.a, lo, ro: !p.lo }); a = p.b; lo = !p.ro; }
  out.push({ a, b: oo, lo, ro: true });
  return out.filter(p => !(isInfinite(p.a) && same(p.a, p.b)));
};
const inter = (A: Piece[], B: Piece[]): Piece[] => A.flatMap(p => B.map(q => {
  const c = cmp(p.a, q.a), d = cmp(p.b, q.b);
  return { a: c >= 0 ? p.a : q.a, lo: c > 0 ? p.lo : c < 0 ? q.lo : p.lo || q.lo, b: d <= 0 ? p.b : q.b, ro: d < 0 ? p.ro : d > 0 ? q.ro : p.ro || q.ro };
}));
const attempt = (f: () => Expr | undefined): Expr | undefined => { try { return f(); } catch (e) { if (e instanceof RangeError) return undefined; throw e; } };
defs.set('Interval', { eval: ([a, b, lo = False, ro = False]) => { const c = compareNum(a!, b!); if (c !== undefined && c > 0) return EmptySet; if (c === 0) return lo === True || ro === True || isInfinite(a!) ? EmptySet : new Func('FiniteSet', [a!]); if (a === noo && b === oo) return Reals; return new Func('Interval', [a!, b!, a === noo ? True : lo, b === oo ? True : ro]); } });
defs.set('FiniteSet', { eval: a => { const m = new Map(a.map(x => [x.key, x])); return m.size ? new Func('FiniteSet', [...m.values()]) : EmptySet; } });
defs.set('Union', { eval: a => { const s = a.flatMap(x => (isFunc(x, 'Union') ? [...x.args] : [x])).filter(x => x !== EmptySet); if (!s.length) return EmptySet; if (s.length === 1) return s[0]; const p = s.map(pieces), known = s.filter((_, i) => p[i]), rest = [...new Map(s.filter((_, i) => !p[i]).map(x => [x.key, x])).values()]; const k = known.length ? attempt(() => build(known.flatMap(x => pieces(x)!))) : EmptySet; if (!k) return undefined; const all = k === EmptySet ? rest : [...(isFunc(k, 'Union') ? k.args : [k]), ...rest]; return all.length === 1 ? all[0] : new Func('Union', all); } });
defs.set('Intersection', { eval: a => { if (a.includes(EmptySet)) return EmptySet; if (a.length === 1) return a[0]; const f = a.find(x => isFunc(x, 'FiniteSet')); if (f) { const o = a.filter(x => x !== f), t = f.args.map(x => o.map(s => contains(s, x))); if (t.every(r => r.every(c => c === True || c === False))) return FiniteSet(...f.args.filter((_, i) => t[i]!.every(c => c === True))); } const p = a.map(pieces); if (p.every(Boolean)) return attempt(() => build((p as Piece[][]).reduce(inter))); const r = a.filter(x => x !== Complexes); return r.length === 1 ? r[0] : undefined; } });
defs.set('Complement', { eval: ([a, b]) => { if (b === EmptySet) return a; const p = pieces(a!), q = pieces(b!); if (p && q) return attempt(() => build(inter(p, complementR(q)))); return undefined; } });
/** Membership as a boolean expression. */
export function contains(s: Expr, x0: ExprLike): Expr {
  const x = S(x0), t = (b: boolean | undefined) => (b === undefined ? new Func('Contains', [x, s]) : bool(b));
  switch (s) { case EmptySet: return False; case Reals: return isInfinite(x) ? False : t(is(x, 'real')); case Complexes: return t(is(x, 'finite')); case Rationals: return t(is(x, 'rational')); case Integers: { const f = isNumeric(x) && is(x, 'integer') === undefined ? floorNumeric(x) : undefined; return f !== undefined ? Eq(x, f) : t(is(x, 'integer')); } case Naturals: return And(contains(Integers, x), Gt(x, 0)); case Naturals0: return And(contains(Integers, x), Ge(x, 0)); }
  if (isFunc(s, 'Interval')) { const [a, b, lo, ro] = s.args as [Expr, Expr, Expr, Expr]; if (is(x, 'real') === false || isInfinite(x)) return False; return And(a === noo ? True : lo === True ? Gt(x, a) : Ge(x, a), b === oo ? True : ro === True ? Lt(x, b) : Le(x, b)); }
  if (isFunc(s, 'FiniteSet')) return Or(...s.args.map(a => Eq(x, a)));
  if (isFunc(s, 'Union')) return Or(...s.args.map(a => contains(a, x)));
  if (isFunc(s, 'Intersection')) return And(...s.args.map(a => contains(a, x)));
  if (isFunc(s, 'ImageSet')) { const [n, e] = s.args as [Expr, Expr], c = hooks.ops.solve!(e.sub(x), n) as Expr[]; if (c.length && c.every(isNumeric)) return Or(...c.map(k => contains(s.args[2]!, k))); }
  return new Func('Contains', [x, s]);
}
/** Total length of a real set. */
export function measure(s: Expr): Expr { const p = pieces(s); if (!p) throw new TypeError(`measure of ${s} is not available`); return p.reduce((m: Expr, q) => m.add(q.b.sub(q.a)), S(0)); }
/** Relational form, e.g. (x < -1) | (x > 1). */
export function asRelational(s: Expr, x: Expr): Expr {
  if (s === Reals) return True;
  if (s === EmptySet) return False;
  if (isFunc(s, 'Union')) return Or(...s.args.map(a => asRelational(a, x)));
  if (isFunc(s, 'FiniteSet')) return Or(...s.args.map(a => Eq(x, a)));
  if (isFunc(s, 'Interval')) { const [a, b, lo, ro] = s.args as [Expr, Expr, Expr, Expr]; return And(a === noo ? True : lo === True ? Gt(x, a) : Ge(x, a), b === oo ? True : ro === True ? Lt(x, b) : Le(x, b)); }
  return contains(s, x);
}
export { isInt };
