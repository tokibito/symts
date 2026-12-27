/** Text (SymPy `str` compatible) and LaTeX output, including SymPy's term ordering. */
import * as B from './bigfloat.ts';
import {
  type Expr, type Num, type Rat, dict, E, Func, I, coeffMul, defs, exp as mkExp, half, hooks, inv, isAdd, isFunc, isInt, isMul, isNum, isNumeric, isPos, isPow, isRat, mul, neg, none, nsgn, one, pow, rat, Pow, Mul, zero, noo, rcmp, rneg, True,
} from './core.ts';
import { evalfC } from './evalf.ts';

// ---- ordering --------------------------------------------------------------
type Key = (number | string | Key)[];
const classNames: Record<string, string> = dict<string>({ pi: 'Pi', E: 'Exp1', I: 'ImaginaryUnit', oo: 'Infinity', '-oo': 'NegativeInfinity', zoo: 'ComplexInfinity' });
const fnRank = ['exp', 'log', 'sin', 'cos', 'tan', 'cot', 'sinh', 'cosh', 'tanh', 'coth', 'conjugate', 're', 'im'];
const keyCache = new WeakMap<Expr, Key>();
export function sortKey(e: Expr): Key {
  let k = keyCache.get(e);
  if (!k) keyCache.set(e, (k = makeKey(e)));
  return k;
}
const numKey = (n: Num): number => (isRat(n) ? Number(n.p) / Number(n.q) : B.toNumber(n.v));
function makeKey(e: Expr): Key {
  if (isNum(e)) return [[1, 0, 'Number'], [0, []], [], numKey(e)];
  const [c, r0] = coeffMul(e);
  let r = r0, x: Expr = one;
  if (isPow(r)) { if (r.base === E) r = new Func('exp', [r.exp]); else { x = r.exp; r = r.base; } }
  let cls: Key, args: Key;
  switch (r.kind) {
    case 'rat': case 'float': cls = [1, 0, 'Number']; args = [1, [numKey(r)]]; break;
    case 'const': cls = r.name.endsWith('oo') ? [1, 0, 'Number'] : [2, 0, classNames[r.name] ?? r.name]; args = [1, [r.name]]; break;
    case 'sym': cls = [2, 0, r.id ? 'Dummy' : 'Symbol']; args = [1, [r.name, r.id]]; break;
    case 'add': cls = [3, 1, 'Add']; args = [r.args.length, orderedTerms(r).map(sortKey)]; break;
    case 'mul': cls = [3, 0, 'Mul']; args = [r.args.length, orderedFactors(r).map(sortKey)]; break;
    case 'pow': cls = [3, 2, 'Pow']; args = [2, r.args.map(sortKey)]; break;
    default: { const i = fnRank.indexOf(r.name); cls = [defs.has(r.name) || r.name === 'exp' ? 4 : 5, i < 0 ? 13 : i, r.name]; args = [r.args.length, r.args.map(sortKey)]; }
  }
  return [cls, args, sortKey(x), numKey(c)];
}
export function cmpKey(a: Key[number], b: Key[number]): number {
  if (Array.isArray(a) && Array.isArray(b)) {
    for (let i = 0; i < Math.min(a.length, b.length); i++) { const c = cmpKey(a[i]!, b[i]!); if (c) return c; }
    return a.length - b.length;
  }
  if (typeof a === typeof b) return a < b ? -1 : a > b ? 1 : 0;
  return typeof a === 'number' ? -1 : 1;
}
export const compareExpr = (a: Expr, b: Expr): number => cmpKey(sortKey(a), sortKey(b)) || (a.key < b.key ? -1 : a.key > b.key ? 1 : 0);
export const orderedFactors = (e: Expr): Expr[] => (isMul(e) ? [...e.args].sort(compareExpr) : [e]);
/** Base and integer-like exponent used as a monomial generator. */
function decompose(f: Expr): [Expr, number] {
  if (!isPow(f)) return [f, 1];
  if (f.base === E) { const [c, t] = coeffMul(f.exp); return isInt(c) ? [t === one ? E : mkExp(t), Number(c.p)] : isRat(c) ? [mkExp(mul(rat(1n, c.q), t)), Number(c.p)] : [f, 1]; }
  if (isRat(f.exp)) return [isInt(f.exp) ? f.base : new Pow(f.base, rat(1n, f.exp.q)), Number(f.exp.p)];
  const [c, t] = coeffMul(f.exp);
  return isInt(c) ? [new Pow(f.base, t), Number(c.p)] : [f, 1];
}
const termCache = new WeakMap<Expr, Expr[]>();
export function orderedTerms(e: Expr): Expr[] {
  if (!isAdd(e)) return [e];
  const hit = termCache.get(e);
  if (hit) return hit;
  let out: Expr[];
  const first = e.args[0]!, second = e.args[1]!;
  const num = (a: Expr) => isNum(a) || (a.kind === 'const' && isNumeric(a) && a !== I);
  if (e.args.length === 2 && (num(first) || num(second))) {
    const [n, m] = num(first) ? [first, second] : [second, first];
    if (isMul(m) && m.args.length === 2 && isNum(m.args[0]!) && nsgn(m.args[0]) < 0 && isPos(n)) { termCache.set(e, (out = [n, m])); return out; }
  }
  const gens = new Map<string, Expr>();
  const info = e.args.map(t => {
    const mon = new Map<string, number>(), order = isFunc(t, 'O');
    let re = 1, im = 0;
    for (const f of isMul(t) ? t.args : [t]) {
      if (isNumeric(f)) {
        const v = isNum(f) ? { re: numKey(f), im: 0 } : (z => ({ re: z ? B.toNumber(z.re) : 1, im: z ? B.toNumber(z.im) : 0 }))(evalfC(f, 53));
        [re, im] = [re * v.re - im * v.im, re * v.im + im * v.re];
      } else { const [b, x] = decompose(f); mon.set(b.key, (mon.get(b.key) ?? 0) + x); gens.set(b.key, b); }
    }
    return { t, mon, re, im, order };
  });
  const gs = [...gens.values()].sort(compareExpr).map(g => g.key);
  info.sort((a, b) => {
    if (a.order !== b.order) return a.order ? 1 : -1;
    for (const g of gs) { const d = (b.mon.get(g) ?? 0) - (a.mon.get(g) ?? 0); if (d) return d; }
    return (a.im ? 1 : 0) - (b.im ? 1 : 0) || a.im - b.im || a.re - b.re || compareExpr(a.t, b.t);
  });
  out = info.map(i => i.t);
  // power series read best in ascending order
  if (info.some(i => i.order)) {
    const o = info.find(i => i.order)!.t, v = o.args[1];
    const deg = (t: Expr): number => { const d = v ? hooks.ops.ldegree?.(t, v, o.args[2]) : undefined; return d ?? 0; };
    const s = info.filter(i => !i.order).map(i => i.t);
    const ds = new Map(s.map(t => [t, deg(t)]));
    out = [...s.sort((a, b) => ds.get(a)! - ds.get(b)!), ...info.filter(i => i.order).map(i => i.t)];
  }
  termCache.set(e, out);
  return out;
}

// ---- text ---------------------------------------------------------------------
const P = { or: 20, and: 30, rel: 35, add: 40, mul: 50, pow: 60, atom: 1000 };
const relSym: Record<string, string> = dict<string>({ Lt: '<', Le: '<=', Gt: '>', Ge: '>=' });
function prec(e: Expr): number {
  switch (e.kind) {
    case 'rat': return e.p < 0n ? P.add : e.q === 1n ? P.atom : P.mul;
    case 'float': return nsgn(e) < 0 ? P.add : P.atom;
    case 'const': return e === noo ? P.add : P.atom;
    case 'add': return P.add;
    case 'mul': return couldNeg(e) ? P.add : P.mul;
    case 'pow': return e.base === E ? P.atom : P.pow;
    case 'func': return relSym[e.name] ? P.rel : e.name === 'And' ? P.and : e.name === 'Or' ? P.or : e.name === 'Not' ? P.pow : P.atom;
    default: return P.atom;
  }
}
const couldNeg = (e: Mul) => isNum(e.args[0]!) ? nsgn(e.args[0]) < 0 : e.args.includes(noo);
const paren = (e: Expr, p: number, strict = false): string => { const s = str(e, 1), q = prec(e); return q < p || (strict && q === p) ? `(${s})` : s; };
/** Numerator and denominator factor lists in print order. */
function splitMul(e: Expr): { sign: boolean; num: Expr[]; den: Expr[] } {
  const [c, r] = coeffMul(e), num: Expr[] = [], den: Expr[] = [], sign = nsgn(c) < 0;
  const a: Num = sign ? (neg(c) as Num) : c;
  if (isRat(a)) { if (a.p !== 1n) num.push(rat(a.p)); if (a.q !== 1n) den.push(rat(a.q)); } else num.push(a);
  for (const f of r === one ? [] : orderedFactors(r)) {
    if (isPow(f) && f.base !== E && nsgn(coeffMul(f.exp)[0]) < 0 && !isAdd(f.exp)) den.push(pow(f.base, neg(f.exp)));
    else num.push(f);
  }
  return { sign, num, den };
}
export function str(e: Expr, level = 0): string {
  switch (e.kind) {
    case 'rat': return e.q === 1n ? `${e.p}` : `${e.p}/${e.q}`;
    case 'float': return B.toDecimal(e.v, e.digits, level > 0);
    case 'const': return e.name;
    case 'sym': return e.id ? `_${e.name}` : e.name;
    case 'add': {
      let s = '';
      for (const t of orderedTerms(e)) { let u = paren(t, P.add); if (!s) s = u; else s += u.startsWith('-') ? ` - ${u.slice(1)}` : ` + ${u}`; }
      return s;
    }
    case 'mul': {
      const { sign, num, den } = splitMul(e);
      // (-1)*(sum) and similar need the parentheses of a product
      const n = num.map(f => paren(f, P.mul)).join('*') || '1', d = den.map(f => paren(f, P.mul, den.length === 1));
      return `${sign ? '-' : ''}${n}${den.length ? (den.length === 1 ? `/${d[0]}` : `/(${d.join('*')})`) : ''}`;
    }
    case 'pow': {
      if (e.base === E) return e.exp === one ? 'E' : `exp(${str(e.exp, 1)})`;
      if (e.exp === half) return `sqrt(${str(e.base, 1)})`;
      if (e.exp === none) return `1/${paren(e.base, P.pow, false)}`;
      if (isRat(e.exp) && rcmp(e.exp, rneg(half)) === 0) return `1/sqrt(${str(e.base, 1)})`;
      return `${paren(e.base, P.pow, true)}**${paren(e.exp, P.pow, true)}`;
    }
    case 'func': return strFunc(e);
  }
}
const list = (a: readonly Expr[]) => a.map(x => str(x, 1)).join(', ');
export const strInterval = (a: readonly Expr[]): string => {
  const [l, r, lo, ro] = a as [Expr, Expr, Expr, Expr], L = lo === True, R = ro === True, s = `${str(l, 1)}, ${str(r, 1)}`;
  return L && R ? `Interval.open(${s})` : L ? `Interval.Lopen(${s})` : R ? `Interval.Ropen(${s})` : `Interval(${s})`;
};
function strFunc(e: Func): string {
  if (relSym[e.name]) return `${paren(e.args[0]!, P.rel, true)} ${relSym[e.name]} ${paren(e.args[1]!, P.rel, true)}`;
  switch (e.name) {
    case 'And': case 'Or': return [...e.args].sort(compareExpr).map(a => { const s = str(a, 1); return a.kind === 'func' && (relSym[a.name] || a.name === 'And' || a.name === 'Or') ? `(${s})` : s; }).join(e.name === 'And' ? ' & ' : ' | ');
    case 'Not': return `~${paren(e.args[0]!, P.atom)}`;
    case 'Tuple': return `(${list(e.args)}${e.args.length === 1 ? ',' : ''})`;
    case 'List': return `[${list(e.args)}]`;
    case 'FiniteSet': return `{${list([...e.args].sort(compareExpr))}}`;
    case 'Interval': return strInterval(e.args);
    case 'ImageSet': return `ImageSet(Lambda(${str(e.args[0]!, 1)}, ${str(e.args[1]!, 1)}), ${str(e.args[2]!, 1)})`;
    case 'Integral': case 'Sum': case 'Product': return `${e.name}(${[str(e.args[0]!, 1), ...e.args.slice(1).map(l => (l.args.length === 1 ? str(l.args[0]!, 1) : str(l, 1)))].join(', ')})`;
    case 'Derivative': return `Derivative(${[str(e.args[0]!, 1), ...e.args.slice(1).map(l => (l.args[1] === one ? str(l.args[0]!, 1) : str(l, 1)))].join(', ')})`;
    case 'Limit': return `Limit(${list(e.args.slice(0, 3))}, dir='${(e.args[3] as any)?.name ?? '+'}')`;
    case 'O': return `O(${str(e.args[0]!, 1)}${e.args.length > 2 && e.args[2] !== zero ? `, (${str(e.args[1]!)}, ${str(e.args[2]!)})` : ''})`;
    case 'Max': case 'Min': case 'Union': case 'Intersection': return `${e.name}(${list([...e.args].sort(e.name === 'Union' ? intervalOrder : compareExpr))})`;
  }
  return `${e.name}(${list(e.args)})`;
}
const intervalOrder = (a: Expr, b: Expr): number => {
  const l = (s: Expr) => (isFunc(s, 'Interval') ? s.args[0]!.toNumber() : isFunc(s, 'FiniteSet') ? Math.min(...s.args.map(x => x.toNumber())) : Infinity), d = l(a) - l(b);
  return d || compareExpr(a, b);
};
hooks.print = e => str(e);

// ---- LaTeX ----------------------------------------------------------------------
const greek = new Set('alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega varepsilon vartheta varphi varrho'.split(' '));
const texFn: Record<string, string> = dict<string>({
  asin: '\\operatorname{asin}', acos: '\\operatorname{acos}', atan: '\\operatorname{atan}', gamma: '\\Gamma', zeta: '\\zeta', loggamma: '\\log\\Gamma', besselj: 'J', bessely: 'Y', besseli: 'I', besselk: 'K',
  sin: '\\sin', cos: '\\cos', tan: '\\tan', cot: '\\cot', sec: '\\sec', csc: '\\csc', sinh: '\\sinh', cosh: '\\cosh', tanh: '\\tanh', coth: '\\coth', log: '\\log', re: '\\operatorname{re}', im: '\\operatorname{im}', arg: '\\arg', Max: '\\max', Min: '\\min',
  Heaviside: '\\theta', DiracDelta: '\\delta', LambertW: 'W', Si: '\\operatorname{Si}', polygamma: '\\operatorname{polygamma}', elliptic_k: 'K', elliptic_e: 'E',
});
const texRel: Record<string, string> = dict<string>({ Eq: '=', Ne: '\\neq', Lt: '<', Le: '\\leq', Gt: '>', Ge: '\\geq' });
export function texSymbol(n: string): string {
  const m = /^([A-Za-z]+?)_?(\d+)$/.exec(n), one = (s: string) => (greek.has(s) ? `\\${s}` : s.replace(/([#%&$])/g, '\\$1'));
  const parts = m ? [m[1]!, m[2]!] : n.replace(/^_+/, '').split('_');
  return parts.length === 1 ? one(parts[0]!) : `${one(parts[0]!)}_{${parts.slice(1).map(one).join(' ')}}`;
}
const texParen = (s: string) => `\\left(${s}\\right)`;
const tp = (e: Expr, p: number, strict = false): string => { const s = latex(e), q = prec(e); return q < p || (strict && q === p) ? texParen(s) : s; };
export function latex(e: Expr): string {
  switch (e.kind) {
    case 'rat': return e.q === 1n ? `${e.p}` : `${e.p < 0n ? '- ' : ''}\\frac{${e.p < 0n ? -e.p : e.p}}{${e.q}}`;
    case 'float': { const s = B.toDecimal(e.v, e.digits, true), m = /^(.*)e([+-]\d+)$/.exec(s); return m ? `${m[1]} \\cdot 10^{${Number(m[2])}}` : s; }
    case 'const': return ({ pi: '\\pi', E: 'e', I: 'i', oo: '\\infty', '-oo': '-\\infty', zoo: '\\tilde{\\infty}', nan: '\\text{NaN}', EulerGamma: '\\gamma', Catalan: 'G', GoldenRatio: '\\phi', True: '\\text{True}', False: '\\text{False}', EmptySet: '\\emptyset', Reals: '\\mathbb{R}', Integers: '\\mathbb{Z}', Complexes: '\\mathbb{C}', Naturals: '\\mathbb{N}', Naturals0: '\\mathbb{N}_0', Rationals: '\\mathbb{Q}' } as Record<string, string>)[e.name]!;
    case 'sym': return texSymbol(e.name);
    case 'add': { let s = ''; for (const t of orderedTerms(e)) { const u = tp(t, P.add); s += !s ? u : u.startsWith('-') ? ` - ${u.slice(1).trim()}` : ` + ${u}`; } return s; }
    case 'mul': {
      const { sign, num, den } = splitMul(e);
      const join = (fs: Expr[]) => fs.map((f, i) => { const s = fs.length === 1 && den.length ? latex(f) : tp(f, P.mul); return { s: isFunc(f, 'Integral') || isFunc(f, 'Sum') ? (i < fs.length - 1 ? texParen(s) : s) : s, d: /^[\d]/.test(s) }; }).reduce((a, x) => (!a ? x.s : a + (x.d && /\d$/.test(a) ? ' \\cdot ' : ' ') + x.s), '');
      const n = join(num) || '1';
      return `${sign ? '- ' : ''}${den.length ? `\\frac{${n}}{${join(den)}}` : n}`;
    }
    case 'pow': {
      if (e.base === E) return `e^{${latex(e.exp)}}`;
      if (isRat(e.exp) && !isInt(e.exp) && babs1(e.exp)) { const q = e.exp.q, r = q === 2n ? `\\sqrt{${latex(e.base)}}` : `\\sqrt[${q}]{${latex(e.base)}}`; return e.exp.p < 0n ? `\\frac{1}{${r}}` : r; }
      if (isRat(e.exp) && e.exp.p < 0n) return `\\frac{1}{${latex(inv(e))}}`;
      if (e.base.kind === 'func' && defs.has(e.base.name) && e.base.args.length === 1 && texFn[e.base.name] && isInt(e.exp)) return `${texFn[e.base.name]}^{${latex(e.exp)}}{\\left(${latex(e.base.args[0]!)} \\right)}`;
      const b = latex(e.base);
      return `${prec(e.base) <= P.pow || e.base.kind === 'func' && !['Abs', 'factorial'].includes(e.base.name) && prec(e.base) < P.atom ? texParen(b) : b}^{${latex(e.exp)}}`;
    }
    case 'func': return texFunc(e);
  }
}
const babs1 = (r: Rat) => r.p === 1n || r.p === -1n;
function texFunc(e: Func): string {
  const a = e.args, L = (i: number) => latex(a[i]!), all = () => a.map(latex).join(', ');
  if (texRel[e.name]) return `${L(0)} ${texRel[e.name]} ${L(1)}`;
  switch (e.name) {
    case 'Abs': return `\\left|{${L(0)}}\\right|`;
    case 'conjugate': return `\\overline{${L(0)}}`;
    case 'floor': return `\\left\\lfloor{${L(0)}}\\right\\rfloor`;
    case 'ceiling': return `\\left\\lceil{${L(0)}}\\right\\rceil`;
    case 'factorial': return `${tp(a[0]!, P.pow, true)}!`;
    case 'factorial2': return `${tp(a[0]!, P.pow, true)}!!`;
    case 'binomial': return `{\\binom{${L(0)}}{${L(1)}}}`;
    case 'And': return a.map(x => tp(x, P.rel)).join(' \\wedge ');
    case 'Or': return a.map(x => tp(x, P.rel)).join(' \\vee ');
    case 'Not': return `\\neg ${tp(a[0]!, P.atom)}`;
    case 'Tuple': return `\\left( ${a.map(latex).join(', \\  ')}\\right)`;
    case 'List': return `\\left[ ${a.map(latex).join(', \\  ')}\\right]`;
    case 'FiniteSet': return `\\left\\{${[...a].sort(compareExpr).map(latex).join(', ')}\\right\\}`;
    case 'Interval': return `\\left${a[2] === True ? '(' : '['}${L(0)}, ${L(1)}\\right${a[3] === True ? ')' : ']'}`;
    case 'Union': return a.map(latex).join(' \\cup ');
    case 'Intersection': return a.map(latex).join(' \\cap ');
    case 'ImageSet': return `\\left\\{${L(1)}\\; \\middle|\\; ${L(0)} \\in ${L(2)}\\right\\}`;
    case 'AccumBounds': return `\\left\\langle ${L(0)}, ${L(1)}\\right\\rangle`;
    case 'Piecewise': return `\\begin{cases} ${a.map(p => `${latex(p.args[0]!)} & ${p.args[1] === True ? '\\text{otherwise}' : `\\text{for}\\: ${latex(p.args[1]!)}`}`).join(' \\\\')} \\end{cases}`;
    case 'Integral': return `${a.slice(1).reverse().map(l => (l.args.length === 3 ? `\\int\\limits_{${latex(l.args[1]!)}}^{${latex(l.args[2]!)}}` : '\\int')).join(' ')} ${tp(a[0]!, P.mul)}\\, ${a.slice(1).map(l => `d${latex(l.args[0]!)}`).join('\\, ')}`;
    case 'Sum': case 'Product': return `${a.slice(1).reverse().map(l => `\\${e.name === 'Sum' ? 'sum' : 'prod'}_{${latex(l.args[0]!)}=${latex(l.args[1]!)}}^{${latex(l.args[2]!)}}`).join(' ')} ${tp(a[0]!, P.mul)}`;
    case 'Limit': { const d = (a[3] as any)?.name ?? '+'; return `\\lim_{${L(1)} \\to ${L(2)}${d === '+-' ? '' : `^${d}`}} ${tp(a[0]!, P.mul)}`; }
    case 'Derivative': { const n = a.slice(1).reduce((s, l) => s + Number((l.args[1] as Rat).p), 0), d = a[0]!.freeSymbols.length > 1 ? '\\partial' : 'd'; return `\\frac{${d}${n > 1 ? `^{${n}}` : ''}}{${a.slice(1).map(l => `${d} ${latex(l.args[0]!)}${l.args[1] === one ? '' : `^{${latex(l.args[1]!)}}`}`).join(' ')}} ${tp(a[0]!, P.mul)}`; }
    case 'Subs': return `\\left. ${L(0)} \\right|_{\\substack{ ${L(1)}=${L(2)} }}`;
    case 'O': return `O\\left(${L(0)}\\right)`;
    case 'erf': case 'erfc': case 'erfi': return `\\operatorname{${e.name}}{\\left(${L(0)} \\right)}`;
    case 'besselj': case 'bessely': case 'besseli': case 'besselk': return `${texFn[e.name]}_{${L(0)}}\\left(${L(1)}\\right)`;
    case 'RisingFactorial': return `{${tp(a[0]!, P.pow, true)}}^{\\left(${L(1)}\\right)}`;
    case 'fibonacci': return `F_{${L(0)}}`;
    case 'lucas': return `L_{${L(0)}}`;
    case 'bernoulli': return a.length === 1 ? `B_{${L(0)}}` : `B_{${L(0)}}\\left(${L(1)}\\right)`;
    case 'harmonic': return a.length === 1 ? `\\operatorname{H}_{${L(0)}}` : `\\operatorname{H}_{${L(0)},${L(1)}}`;
    case 'KroneckerDelta': return `\\delta_{${L(0)} ${L(1)}}`;
    case 'Mod': return `${tp(a[0]!, P.mul)} \\bmod ${tp(a[1]!, P.mul, true)}`;
  }
  const n = defs.has(e.name) ? texFn[e.name] ?? `\\operatorname{${e.name.replace(/_/g, '\\_')}}` : e.name.length === 1 ? e.name : `\\operatorname{${texSymbol(e.name)}}`;
  return `${n}{\\left(${all()} \\right)}`;
}
hooks.latex = latex;
