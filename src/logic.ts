/** Boolean algebra: normal forms, simplification and satisfiability. */
import { type Expr, type ExprLike, S, False, True, bool, compareNum, func, hooks, isFunc, isNumeric, same, xreplace } from './core.ts';
import { And, Not, Or, isRel, negated, reversed } from './functions.ts';

export function atoms(e: Expr): Expr[] { const m = new Map<string, Expr>(), go = (x: Expr) => { if (x === True || x === False) return; if (isFunc(x, 'And') || isFunc(x, 'Or') || isFunc(x, 'Not') || isFunc(x, 'Xor')) x.args.forEach(go); else if (isRel(x) && m.has(func(negated[x.name]!, ...x.args).key)) return; else m.set(x.key, x); }; go(e); return [...m.values()].sort((a, b) => (a.key < b.key ? -1 : 1)); }
function evalAt(e: Expr, v: ReadonlyMap<string, boolean>): boolean {
  if (e === True) return true; if (e === False) return false;
  const h = v.get(e.key); if (h !== undefined) return h;
  if (isFunc(e, 'And')) return e.args.every(a => evalAt(a, v));
  if (isFunc(e, 'Or')) return e.args.some(a => evalAt(a, v));
  if (isFunc(e, 'Not')) return !evalAt(e.args[0]!, v);
  if (isFunc(e, 'Xor')) return e.args.filter(a => evalAt(a, v)).length % 2 === 1;
  if (isRel(e)) { const n = v.get(func(negated[e.name]!, ...e.args).key); if (n !== undefined) return !n; }
  throw new TypeError(`${e} is not a boolean expression`);
}
/** Negation normal form without Xor. */
function nnf(e: Expr, neg = false): Expr {
  if (isFunc(e, 'Not')) return nnf(e.args[0]!, !neg);
  if (isFunc(e, 'And') || isFunc(e, 'Or')) return ((e.name === 'And') !== neg ? And : Or)(...e.args.map(a => nnf(a, neg)));
  if (isFunc(e, 'Xor')) { const [a, ...r] = e.args as [Expr, ...Expr[]], b = r.length > 1 ? func('Xor', ...r) : r[0]!; return nnf(Or(And(a, Not(b)), And(Not(a), b)), neg); }
  return neg ? Not(e) : e;
}
const distr = (e: Expr, over: 'And' | 'Or'): Expr => {
  const mk = over === 'And' ? And : Or, other = over === 'And' ? Or : And, on = over === 'And' ? 'Or' : 'And';
  if (isFunc(e, on)) return other(...e.args.map(a => distr(a, over)));
  if (!isFunc(e, over)) return e;
  let acc: Expr[][] = [[]];
  for (const a of e.args.map(a => distr(a, over))) acc = acc.flatMap(x => (isFunc(a, on) ? a.args : [a]).map(b => [...x, b]));
  if (acc.length > 20000) throw new RangeError('normal form too large');
  return other(...acc.map(x => mk(...x)));
};
export const toDNF = (e: ExprLike): Expr => distr(nnf(S(e)), 'And');
export const toCNF = (e: ExprLike): Expr => distr(nnf(S(e)), 'Or');
/** Prime implicants with a minimal cover (Quine-McCluskey). */
function minimise(vars: Expr[], ones: number[]): Expr {
  const n = vars.length;
  if (!ones.length) return False; if (ones.length === 1 << n) return True;
  let cur = new Map<string, [number, number]>(ones.map(m => [`${m},0`, [m, 0]])); const primes: [number, number][] = [];
  while (cur.size) {
    const nx = new Map<string, [number, number]>(), used = new Set<string>(), l = [...cur];
    for (let i = 0; i < l.length; i++) for (let j = 0; j < i; j++) { const [a, m] = l[i]![1], [b, k] = l[j]![1], d = a ^ b; if (m === k && d && !(d & (d - 1))) { nx.set(`${a & b},${m | d}`, [a & b, m | d]); used.add(l[i]![0]); used.add(l[j]![0]); } }
    for (const [k, t] of l) if (!used.has(k)) primes.push(t);
    cur = nx;
  }
  const covers = ([v, m]: [number, number], o: number) => (o & ~m) === (v & ~m), pick: [number, number][] = []; let left = ones.slice();
  for (const o of ones) { const c = primes.filter(p => covers(p, o)); if (c.length === 1 && !pick.includes(c[0]!)) pick.push(c[0]!); }
  left = left.filter(o => !pick.some(p => covers(p, o)));
  while (left.length) { const b = primes.reduce((a, p) => (left.filter(o => covers(p, o)).length > left.filter(o => covers(a, o)).length ? p : a)); pick.push(b); left = left.filter(o => !covers(b, o)); }
  return Or(...pick.map(([v, m]) => And(...vars.flatMap((x, i) => (m & (1 << i) ? [] : [v & (1 << i) ? x : Not(x)])))));
}
const lits = (e: Expr): number => (e.args.length && !isRel(e) ? e.args.reduce((s, a) => s + lits(a), 0) + (isFunc(e, 'Not') ? 0 : 0) : 1);
export function simplifyLogic(e0: ExprLike): Expr {
  const e = S(e0), vs = atoms(e);
  if (!vs.length || vs.length > 10) return relSimplify(e);
  const ones: number[] = [], zeros: number[] = [];
  for (let m = 0; m < 1 << vs.length; m++) (evalAt(e, new Map(vs.map((v, i) => [v.key, !!(m & (1 << i))]))) ? ones : zeros).push(m);
  const d = minimise(vs, ones), c = nnf(Not(minimise(vs, zeros)));
  return relSimplify([d, c, e].reduce((a, b) => (lits(b) < lits(a) ? b : a)));
}
hooks.ops.simplifyLogic = simplifyLogic;
/** Merge numeric bounds on the same expression: x > 1 & x > 2 -> x > 2. */
function relSimplify(e: Expr): Expr {
  if (!isFunc(e, 'And') && !isFunc(e, 'Or')) return e;
  const and = e.name === 'And', best = new Map<string, Expr>(), rest: Expr[] = [];
  for (const a0 of e.args.map(relSimplify)) {
    let a = a0; if (isRel(a) && isNumeric(a.args[0]!) && !isNumeric(a.args[1]!)) a = func(reversed[a.name]!, a.args[1]!, a.args[0]!);
    if (!isRel(a) || !isNumeric(a.args[1]!) || a.name === 'Eq' || a.name === 'Ne') { rest.push(a); continue; }
    const up = a.name === 'Lt' || a.name === 'Le', k = a.args[0]!.key + up, h = best.get(k); if (!h) { best.set(k, a); continue; }
    const c = compareNum(a.args[1]!, h.args[1]!); if (c === undefined) { rest.push(a); continue; }
    const strict = (a as any).name === (up ? 'Lt' : 'Gt'); if (c === 0 ? strict === and : (c < 0) === (up === and)) best.set(k, a);
  }
  return (and ? And : Or)(...best.values(), ...rest);
}
/** A satisfying assignment (DPLL), or false. */
export function satisfiable(e0: ExprLike): Map<Expr, boolean> | false {
  const e = S(e0), vs = atoms(e);
  const go = (f: Expr, i: number): Map<Expr, boolean> | false => {
    if (f === True) return new Map(); if (f === False) return false;
    const v = vs[i]!; for (const b of [true, false]) { const r = go(assign(f, v, b), i + 1); if (r) { r.set(v, b); return r; } } return false;
  };
  const r = go(nnf(e), 0); if (!r) return false;
  return new Map(vs.filter(v => r.has(v)).map(v => [v, r.get(v)!]));
}
const assign = (f: Expr, v: Expr, b: boolean): Expr => { if (same(f, v)) return bool(b); if (isRel(v) && isRel(f) && same(f, func(negated[v.name]!, ...v.args))) return bool(!b); if (isFunc(f, 'And')) return And(...f.args.map(a => assign(a, v, b))); if (isFunc(f, 'Or')) return Or(...f.args.map(a => assign(a, v, b))); if (isFunc(f, 'Not')) return Not(assign(f.args[0]!, v, b)); return f; };
export function truthTable(e0: ExprLike, vars?: ExprLike[]): [boolean[], boolean][] { const e = S(e0), vs = vars ? vars.map(S) : atoms(e), out: [boolean[], boolean][] = []; for (let m = 0; m < 1 << vs.length; m++) { const r = vs.map((_, i) => !!(m & (1 << (vs.length - 1 - i)))); out.push([r, evalAt(e, new Map(vs.map((v, i) => [v.key, r[i]!])))]); } return out; }
export { xreplace };
