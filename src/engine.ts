/**
 * Safe evaluator for SymPy-style input such as `integrate(x**2, (x, 0, 1))`.
 * Only the commands in the table below can be called; no JavaScript is executed.
 */
import { type Expr, Expr as ExprClass, S, E, False, Func, Reals, True, bool, diffN, expand, func, hooks, int, isFunc, isInt, isSym, symbol, type Assumptions, type Rat, type Sym, mapArgs, Complexes } from './core.ts';
import { N } from './evalf.ts';
import { isRel } from './functions.ts';
import * as F from './functions.ts';
import * as P from './polys.ts';
import * as R from './roots.ts';
import * as Z from './simplify.ts';
import * as L from './series.ts';
import * as Sv from './solve.ts';
import * as Sm from './sums.ts';
import * as Nt from './ntheory.ts';
import * as Lg from './logic.ts';
import * as Sets from './sets.ts';
import * as T from './transforms.ts';
import { integrate } from './integrate.ts';
import { nsolve } from './numeric.ts';
import { Matrix, hessian, jacobian, wronskian } from './matrices.ts';
import { checkodesol, dsolve } from './dsolve.ts';
import { latex, str } from './printer.ts';
import { type ParseOptions, ParseError, parseValue } from './parser.ts';

export type Value = Expr | Matrix | string | boolean | number | undefined | Value[] | Map<Expr, any> | { [k: string]: Value };
type Kw = Record<string, any>;
type Cmd = (a: any[], kw: Kw) => any;
const num = (x: any, d: number): number => (x === undefined ? d : isInt(x) ? Number(x.p) : x.toNumber());
const yes = (v: any) => v === True;
const m = (x: any): Matrix => { if (x instanceof Matrix) return x; if (Array.isArray(x)) return Matrix.from(x); throw new TypeError('expected a matrix'); };
/** Apply to every entry of matrices and lists. */
const each = (f: (e: Expr, ...r: any[]) => any): Cmd => ([e, ...r]) => (e instanceof Matrix ? e.map(x => f(x, ...r)) : Array.isArray(e) ? e.map(x => f(x, ...r)) : f(need(e), ...r));
const need = (e: any): Expr => { if (e === undefined) throw new TypeError('missing argument'); if (typeof e === 'string') return S(e); if (!(e instanceof ExprClass)) throw new TypeError('expected an expression'); return e as Expr; };
const isIneq = (e: any): boolean => e instanceof ExprClass && ((isRel(e as Expr) && !isFunc(e as Expr, 'Eq')) || isFunc(e as Expr, 'And') || isFunc(e as Expr, 'Or'));
const solveCmd: Cmd = ([e, ...x]) => {
  const v: any[] = Array.isArray(x[0]) ? x[0] : x;
  if (Array.isArray(e)) return e.some(isIneq) ? Sv.reduceInequalities(e, v[0]) : e.length === 1 && v.length <= 1 ? Sv.solve(e[0], v[0]) : Sv.solveSystem(e, v.length ? v : undefined);
  if (isIneq(e)) return Sv.reduceInequalities(e, v[0]);
  return v.length > 1 ? Sv.solveSystem([e], v) : Sv.solve(need(e), v[0]);
};
const order = (o: any): P.Order => (typeof o === 'string' ? (o as P.Order) : 'lex');
const doit = (e: Expr): Expr => {
  const r = mapArgs(e, doit); if (r.kind !== 'func') return r; const a = r.args, lims = () => a.slice(1).map(l => [...l.args] as any);
  switch (r.name) { case 'Integral': return integrate(a[0]!, ...lims()); case 'Sum': return Sm.summation(a[0]!, ...lims()); case 'Product': return Sm.product(a[0]!, lims()[0]); case 'Limit': return L.limit(a[0]!, a[1]!, a[2]!, (a[3] as Sym | undefined)?.name ?? '+'); case 'Derivative': return diffN(a[0]!, a.slice(1).flatMap(l => [...l.args])); case 'Subs': return a[0]!.subs(a[1]!, a[2]!); }
  return r;
};
hooks.ops.doit = doit;
export const commands: Record<string, Cmd> = {
  expand: ([e], k) => (e instanceof Matrix ? e.expand() : expand(need(e), { trig: yes(k.trig), func: yes(k.func), complex: yes(k.complex), force: yes(k.force) })),
  expand_trig: each(e => expand(e, { trig: true })), expand_log: ([e], k) => Z.expandLogs(e, yes(k.force)), expand_func: each(e => expand(e, { func: true })), expand_complex: each(e => expand(e, { complex: true })),
  factor: each(e => P.factor(e)), cancel: each(e => P.cancel(e)), together: each(e => P.together(e)), apart: ([e, x]) => P.apart(e, x), collect: ([e, x]) => P.collect(e, x), simplify: each(e => Z.simplify(e)), trigsimp: each(e => Z.trigsimp(e)), powsimp: ([e], k) => Z.powsimp(e, { force: yes(k.force) }),
  radsimp: each(e => Z.radsimp(e)), sqrtdenest: each(e => Z.sqrtdenest(e)), logcombine: ([e], k) => Z.logcombine(e, yes(k.force)), gammasimp: each(e => Z.gammasimp(e)), combsimp: each(e => Z.gammasimp(e)), nsimplify: ([e, c]) => Z.nsimplify(e, c), rewrite: ([e, t]) => Z.rewrite(e, t === E || (t as any)?.name === undefined ? String(t) : (t as any).name), count_ops: ([e]) => int(Z.countOps(e)),
  numer: ([e]) => P.asFrac(e)[0], denom: ([e]) => P.asFrac(e)[1], fraction: ([e]) => P.asFrac(e),
  degree: ([e, x]) => int(P.degree(e, x ?? e.freeSymbols[0])), Poly: ([e]) => expand(e), all_coeffs: ([e, x]) => P.allCoeffs(e, x ?? e.freeSymbols[0]), gcd: a => a.flat().reduce((x: Expr, y: Expr) => P.gcd(x, y)), lcm: a => a.flat().reduce((x: Expr, y: Expr) => P.lcm(x, y)), quo: ([a, b, x]) => P.quo(a, b, x ?? b.freeSymbols[0]), rem: ([a, b, x]) => P.rem(a, b, x ?? b.freeSymbols[0]), div: ([a, b, x]) => P.pdiv(a, b, x ?? b.freeSymbols[0]),
  factor_list: ([e]) => { const [c, f] = P.factorList(e); return [c, f.map(([p, k]) => [p, int(k)])]; }, sqf_list: ([e]) => { const [c, f] = P.sqfList(e); return [c, f.map(([p, k]) => [p, int(k)])]; }, resultant: ([a, b, x]) => P.resultant(a, b, x ?? a.freeSymbols[0]), discriminant: ([a, x]) => P.discriminant(a, x ?? a.freeSymbols[0]), groebner: ([f, ...g], k) => P.groebner(f, g.flat(), order(k.order)),
  roots: ([e, x]) => { const v = x ?? e.freeSymbols[0], r = R.polyRoots(P.polyIn(expand(e), v)!, { x: v }); return new Map(r.roots.map(([z, n]) => [z, int(n)])); }, nroots: ([e], k) => R.nroots(e, num(k.n, 15)), real_roots: ([e]) => R.realRoots(e),
  diff: ([e, ...v]) => (e instanceof Matrix ? e.diff(...v) : diffN(need(e), v.flatMap(x => (Array.isArray(x) ? x : [x])))), integrate: ([e, ...l]) => (e instanceof Matrix ? e.integrate(...l) : integrate(need(e), ...l)),
  limit: ([e, x, a, d], k) => L.limit(e, x, a, k.dir ?? d ?? '+'), series: ([e, x, a, n], k) => L.series(e, x, a ?? 0, num(k.n ?? n, 6)), residue: ([e, x, a]) => L.residue(e, x, a), O: ([e, ...x]) => L.Order(e, x[0]), Order: ([e, x]) => L.Order(e, x), removeO: ([e]) => L.removeO(e),
  summation: ([e, ...l]) => Sm.summation(e, ...l), product: ([e, l]) => Sm.product(e, l), is_convergent: ([e, l]) => { const r = Sm.isConvergent(e, l); if (r === undefined) throw new RangeError('convergence could not be decided'); return bool(r); },
  solve: solveCmd, solveset: ([e, x], k) => Sv.solveset(e, x, k.domain ?? Reals), linsolve: ([e, v]) => Sv.linsolve(e, v) ?? [], nonlinsolve: ([e, v]) => Sv.solveSystem(e, v), nsolve: ([f, x, a], k) => nsolve(f, x, a, num(k.prec, 15)), reduce_inequalities: ([e, x]) => Sv.reduceInequalities(e, x),
  dsolve: ([e, y], k) => { const ics = k.ics as Map<Expr, Expr> | undefined; void ics; return dsolve(e, y); }, checkodesol: ([e, s]) => bool(checkodesol(e, s)), laplace_transform: ([f, t, s]) => T.laplaceTransform(f, t, s), inverse_laplace_transform: ([f, s, t]) => T.inverseLaplaceTransform(f, s, t), fourier_series: ([f, l], k) => T.fourierSeries(f, l, num(k.n, 3)),
  N: ([e, d]) => (e instanceof Matrix ? e.evalf(num(d, 15)) : N(need(e), num(d, 15))), evalf: ([e, d]) => (e instanceof Matrix ? e.evalf(num(d, 15)) : N(need(e), num(d, 15))), subs: ([e, a, b]) => (e instanceof Matrix ? e.subs(a, b) : Array.isArray(a) ? e.subs(a as any) : need(e).subs(a, b)), doit: ([e]) => doit(e), latex: ([e]) => toLatex(e), str: ([e]) => format(e), free_symbols: ([e]) => e.freeSymbols, equals: ([a, b]) => bool(Z.simplify(a.sub(b)).key === '0'),
  Matrix: a => (a.length === 3 && !Array.isArray(a[0]) ? Matrix.build(num(a[0], 0), num(a[1], 0), (i, j) => a[2][i * num(a[1], 0) + j]) : m(a[0])), eye: ([n]) => Matrix.eye(num(n, 1)), zeros: ([r, c]) => Matrix.zeros(num(r, 1), num(c, num(r, 1))), ones: ([r, c]) => Matrix.ones(num(r, 1), num(c, num(r, 1))), diag: a => Matrix.diag(...a),
  det: ([a]) => m(a).det(), inv: ([a]) => m(a).inv(), transpose: ([a]) => m(a).T, T: ([a]) => m(a).T, H: ([a]) => m(a).H, trace: ([a]) => m(a).trace(), rank: ([a]) => int(m(a).rank()), rref: ([a]) => { const [r, p] = m(a).rref(); return [r, p.map(int)]; }, nullspace: ([a]) => m(a).nullspace(), columnspace: ([a]) => m(a).columnspace(), adjugate: ([a]) => m(a).adjugate(), charpoly: ([a, x]) => m(a).charpoly(x),
  eigenvals: ([a]) => new Map(m(a).eigenvals().map(([v, k]) => [v, int(k)])), eigenvects: ([a]) => m(a).eigenvects().map(([v, k, b]) => [v, int(k), b]), diagonalize: ([a]) => m(a).diagonalize(), jordan_form: ([a]) => m(a).jordanForm(), singular_values: ([a]) => m(a).singularValues(), norm: ([a, p]) => m(a).norm(p ?? 2), dot: ([a, b]) => m(a).dot(m(b)), cross: ([a, b]) => m(a).cross(m(b)), LUdecomposition: ([a]) => { const [l, u, p] = m(a).LU(); return [l, u, p.map(int)]; }, QRdecomposition: ([a]) => m(a).QR(), cholesky: ([a]) => m(a).cholesky(), LUsolve: ([a, b]) => m(a).solve(m(b)),
  round: ([e, d]) => { const k = S(10).pow(d ?? 0), y = need(e).mul(k), f = F.floor(y), h = y.sub(f).sub(S(1).div(2)), up = h.is('positive') || (h.is('zero') && f.is('odd')); return (up ? f.add(1) : f).div(k); },
  jacobian: ([f, v]) => jacobian(f instanceof Matrix ? f.flat() : f, v instanceof Matrix ? v.flat() : v), hessian: ([f, v]) => hessian(f, v), wronskian: ([f, x]) => wronskian(f, x),
  exp: ([e]) => (e instanceof Matrix ? e.exp() : need(e) && S(E).pow(e)),
  isprime: ([n]) => bool(Nt.isprime(n)), nextprime: ([n]) => Nt.nextprime(n), prevprime: ([n]) => Nt.prevprime(n), prime: ([n]) => Nt.prime(n), primepi: ([n]) => Nt.primepi(n), primerange: ([a, b]) => Nt.primerange(a, b), factorint: ([n]) => Nt.factorint(n), primefactors: ([n]) => Nt.primefactors(n), divisors: ([n]) => Nt.divisors(n), divisor_count: ([n]) => Nt.divisorCount(n), divisor_sigma: ([n, k]) => Nt.divisorSigma(n, k ?? 1), totient: ([n]) => Nt.totient(n), mobius: ([n]) => Nt.mobius(n), igcd: a => Nt.igcd(...a), ilcm: a => Nt.ilcm(...a), gcdex: ([a, b]) => Nt.igcdex(a, b), mod_inverse: ([a, n]) => Nt.modInverse(a, n), pow_mod: ([a, e, n]) => Nt.powerMod(a, e, n), n_order: ([a, n]) => Nt.nOrder(a, n), primitive_root: ([p]) => Nt.primitiveRoot(p), sqrt_mod: ([a, p]) => Nt.sqrtMod(a, p), jacobi_symbol: ([a, n]) => Nt.jacobiSymbol(a, n), crt: ([a, b]) => Nt.crt(a, b), continued_fraction: ([a]) => Nt.continuedFraction(a), partition: ([n]) => Nt.partition(n), stirling: ([n, k]) => Nt.stirling(n, k),
  simplify_logic: ([e]) => Lg.simplifyLogic(e), to_cnf: ([e]) => Lg.toCNF(e), to_dnf: ([e]) => Lg.toDNF(e), satisfiable: ([e]) => { const r = Lg.satisfiable(e); return r === false ? False : new Map([...r].map(([k, v]) => [k, bool(v)])); },
  Interval: ([a, b, l, r]) => Sets.Interval(a, b, yes(l), yes(r)), FiniteSet: a => Sets.FiniteSet(...a), Union: a => Sets.Union(...a), Intersection: a => Sets.Intersection(...a), Complement: ([a, b]) => Sets.Complement(a, b), contains: ([s, x]) => Sets.contains(s, x),
  symbols: ([n], k) => { const a = Object.fromEntries(Object.entries(k).map(([p, v]) => [p, v === True])) as Assumptions, l = String(n).split(/[\s,]+/).filter(Boolean).map(s => symbol(s, a)); return l.length === 1 ? l[0] : l; }, Symbol: ([n], k) => symbol(String(n), Object.fromEntries(Object.entries(k).map(([p, v]) => [p, v === True]))), Function: ([n]) => (...a: Expr[]) => new Func(String(n), a.map(S)),
};
export interface EvaluateOptions extends ParseOptions {}
/** Evaluate one SymPy-style expression or command. */
export function evaluate(src: string, o: EvaluateOptions | Record<string, unknown> = {}): any {
  const opts = ('locals' in o || 'rational' in o || 'implicit' in o ? o : { locals: o }) as ParseOptions;
  const v = parseValue(src, { ...opts, commands: { ...commands, ...opts.commands } });
  if (v === undefined) throw new ParseError('the command returned no value', 0);
  return v;
}
/** Calculator session with variables: `a = 3`, `x = symbols('x', positive=True)`, `f(t) = t**2`. */
export class Session {
  readonly vars: Record<string, unknown> = {};
  run(line: string): any {
    const a = /^\s*([\p{L}_][\p{L}\p{N}_]*(?:\s*,\s*[\p{L}_][\p{L}\p{N}_]*)*)\s*=(?!=)([\s\S]*)$/u.exec(line);
    if (a) { const v = evaluate(a[2]!, { locals: this.vars }), ns = a[1]!.split(',').map(s => s.trim()); if (ns.length === 1) this.vars[ns[0]!] = v; else { if (!Array.isArray(v) || v.length !== ns.length) throw new TypeError(`cannot unpack into ${ns.length} names`); ns.forEach((n, i) => { this.vars[n] = v[i]; }); } this.vars._ = v; return v; }
    const f = /^\s*([\p{L}_][\p{L}\p{N}_]*)\s*\(([^()=]*)\)\s*=(?!=)([\s\S]*)$/u.exec(line);
    if (f && !(f[1]! in commands)) { const ps = f[2]!.split(',').map(s => s.trim()).filter(Boolean), sy = ps.map(p => symbol(p)), body = evaluate(f[3]!, { locals: { ...this.vars, ...Object.fromEntries(ps.map((p, i) => [p, sy[i]])) } }) as Expr; this.vars[f[1]!] = (...xs: Expr[]) => { if (xs.length !== sy.length) throw new TypeError(`${f[1]} takes ${sy.length} argument(s)`); return body.subs(sy.map((s, i) => [s, xs[i]!] as [Expr, Expr])); }; return body; }
    const v = evaluate(line, { locals: this.vars }); this.vars._ = v; return v;
  }
}
/** Text form of any value returned by `evaluate`. */
export function format(v: any): string {
  if (Array.isArray(v)) return `[${v.map(x => (x instanceof ExprClass ? str(x as Expr, 1) : format(x))).join(', ')}]`;
  if (v instanceof Map) return `{${[...v].map(([a, b]) => `${format(a)}: ${format(b)}`).join(', ')}}`;
  if (v && typeof v === 'object' && Object.getPrototypeOf(v) === Object.prototype) return `{${Object.entries(v).map(([a, b]) => `${a}: ${format(b)}`).join(', ')}}`;
  return typeof v === 'function' ? '<function>' : String(v);
}
/** LaTeX form of any value returned by `evaluate`. */
export function toLatex(v: any): string {
  if (v instanceof ExprClass) return latex(v as Expr);
  if (v instanceof Matrix) return v.toLatex();
  if (Array.isArray(v)) return `\\left[ ${v.map(toLatex).join(', \\  ')}\\right]`;
  if (v instanceof Map) return `\\left\\{ ${[...v].map(([a, b]) => `${toLatex(a)} : ${toLatex(b)}`).join(', \\  ')}\\right\\}`;
  if (v && typeof v === 'object') return `\\left\\{ ${Object.entries(v).map(([a, b]) => `${latex(symbol(a))} : ${toLatex(b)}`).join(', \\  ')}\\right\\}`;
  return `\\text{${String(v)}}`;
}
export { F as functions, func, Complexes, type Rat, isSym };
