/** Presentation MathML output: browsers render it natively, no library needed. */
import { type Expr, Expr as ExprClass, E, coeffMul, dict, half, isAdd, isFunc, isInt, isMul, isNum, isPow, isRat, neg, none, nsgn, one, pow, True, defs, type Func } from './core.ts';
import { compareExpr, orderedFactors, orderedTerms, str, texSymbol } from './printer.ts';
import { Matrix } from './matrices.ts';

const esc = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const mi = (s: string) => `<mi>${esc(s)}</mi>`, mn = (s: string) => `<mn>${esc(s)}</mn>`, mo = (s: string) => `<mo>${esc(s)}</mo>`, row = (...a: string[]) => (a.length === 1 ? a[0]! : `<mrow>${a.join('')}</mrow>`);
const paren = (s: string, l = '(', r = ')') => row(mo(l), s, mo(r)), sep = (a: string[], s = ',') => a.flatMap((x, i) => (i ? [mo(s), x] : [x])).join('');
const greek = dict<string>({ alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', epsilon: 'ε', zeta: 'ζ', eta: 'η', theta: 'θ', iota: 'ι', kappa: 'κ', lambda: 'λ', mu: 'μ', nu: 'ν', xi: 'ξ', pi: 'π', rho: 'ρ', sigma: 'σ', tau: 'τ', upsilon: 'υ', phi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω', Gamma: 'Γ', Delta: 'Δ', Theta: 'Θ', Lambda: 'Λ', Xi: 'Ξ', Sigma: 'Σ', Phi: 'Φ', Psi: 'Ψ', Omega: 'Ω' });
const consts = dict<string>({ pi: 'π', E: 'e', I: 'i', oo: '∞', '-oo': '−∞', zoo: '∞̃', nan: 'NaN', EulerGamma: 'γ', Catalan: 'G', GoldenRatio: 'φ', EmptySet: '∅', Reals: 'ℝ', Integers: 'ℤ', Complexes: 'ℂ', Naturals: 'ℕ', Rationals: 'ℚ' });
const rels = dict<string>({ Eq: '=', Ne: '≠', Lt: '<', Le: '≤', Gt: '>', Ge: '≥' });
const names = dict<string>({ gamma: 'Γ', zeta: 'ζ', LambertW: 'W', Heaviside: 'θ', DiracDelta: 'δ', besselj: 'J', bessely: 'Y', besseli: 'I', besselk: 'K' });
function symbolML(n: string): string { const m = /^\\?([^_{}]+)(?:_\{(.*)\})?$/.exec(texSymbol(n)), g = (s: string) => greek[s.replace('\\', '')] ?? s; return m?.[2] ? `<msub>${mi(g(m[1]!))}${mi(m[2].split(' ').map(g).join(' '))}</msub>` : mi(g(m?.[1] ?? n)); }
const P = (e: Expr): number => (isAdd(e) || (isNum(e) && nsgn(e) < 0) || (isMul(e) && isNum(e.args[0]!) && nsgn(e.args[0]) < 0) ? 1 : isMul(e) || (isRat(e) && !isInt(e)) || (isFunc(e) && (rels[e.name] || ['And', 'Or', 'Integral', 'Sum', 'Product', 'Limit', 'Derivative'].includes(e.name))) ? 2 : isPow(e) ? 3 : 9);
const wrap = (e: Expr, p: number) => (P(e) < p ? paren(ml(e)) : ml(e));
function ml(e: Expr): string {
  switch (e.kind) {
    case 'rat': { const a = e.p < 0n ? -e.p : e.p, s = e.q === 1n ? mn(`${a}`) : `<mfrac>${mn(`${a}`)}${mn(`${e.q}`)}</mfrac>`; return e.p < 0n ? row(mo('−'), s) : s; }
    case 'float': { const s = str(e, 1), m = /^(-?)([\d.]+)e([+-]\d+)$/.exec(s); return m ? row(m[1] ? mo('−') : '', mn(m[2]!), mo('×'), `<msup>${mn('10')}${mn(String(Number(m[3])))}</msup>`) : s.startsWith('-') ? row(mo('−'), mn(s.slice(1))) : mn(s); }
    case 'const': return consts[e.name] ? mi(consts[e.name]!) : `<mtext>${e.name}</mtext>`;
    case 'sym': return symbolML(e.name);
    case 'add': return row(...orderedTerms(e).flatMap((t, i) => { const [c] = coeffMul(t), n = nsgn(c) < 0; return [i ? mo(n ? '−' : '+') : n ? mo('−') : '', wrap(n ? neg(t) : t, 2)].filter(Boolean); }));
    case 'mul': {
      const [c, r] = coeffMul(e), num: Expr[] = [], den: Expr[] = [], a = nsgn(c) < 0 ? neg(c) : c;
      if (isRat(a)) { if (a.p !== 1n) num.push(isRat(a) ? ratNum(a.p) : a); if (a.q !== 1n) den.push(ratNum(a.q)); } else num.push(a);
      for (const f of orderedFactors(r)) if (isPow(f) && f.base !== E && nsgn(coeffMul(f.exp)[0]) < 0 && !isAdd(f.exp)) den.push(pow(f.base, neg(f.exp))); else num.push(f);
      const join = (fs: Expr[]) => (fs.length === 1 && den.length ? ml(fs[0]!) : row(...fs.flatMap((f, i) => { const s = wrap(f, i === fs.length - 1 && P(f) === 2 ? 2 : isFunc(f) && P(f) === 2 ? 3 : 2); return i ? [mo(isNum(f) ? '·' : '\u2062'), s] : [s]; }))) || mn('1');
      const s = den.length ? `<mfrac>${num.length ? join(num) : mn('1')}${join(den)}</mfrac>` : join(num); return nsgn(c) < 0 ? row(mo('−'), s) : s;
    }
    case 'pow': {
      if (e.base !== E && isRat(e.exp) && e.exp.p < 0n) return `<mfrac>${mn('1')}${ml(pow(e.base, neg(e.exp)))}</mfrac>`;
      if (e.exp === half) return `<msqrt>${ml(e.base)}</msqrt>`;
      if (isRat(e.exp) && !isInt(e.exp) && e.exp.p === 1n) return `<mroot>${row(ml(e.base))}${mn(`${e.exp.q}`)}</mroot>`;
      if (isFunc(e.base) && e.base.args.length === 1 && isInt(e.exp) && !special.has(e.base.name)) return row(`<msup>${head(e.base)}${ml(e.exp)}</msup>`, mo('\u2061'), paren(ml(e.base.args[0]!)));
      return `<msup>${P(e.base) < 9 ? paren(ml(e.base)) : row(ml(e.base))}${row(ml(e.exp))}</msup>`;
    }
    case 'func': return fn(e);
  }
}
const ratNum = (n: bigint): Expr => one.mul(n);
const special = new Set(['Abs', 'factorial', 'factorial2', 'floor', 'ceiling', 'conjugate', 'binomial', 'Integral', 'Sum', 'Derivative', 'Product', 'Limit']);
const head = (e: Func): string => (defs.has(e.name) ? mi(names[e.name] ?? e.name) : symbolML(e.name));
function fn(e: Func): string {
  const a = e.args, L = (i: number) => ml(a[i]!);
  if (rels[e.name]) return row(L(0), mo(rels[e.name]!), L(1));
  switch (e.name) {
    case 'Abs': return paren(L(0), '|', '|');
    case 'floor': return paren(L(0), '⌊', '⌋');
    case 'ceiling': return paren(L(0), '⌈', '⌉');
    case 'conjugate': return `<mover>${L(0)}${mo('¯')}</mover>`;
    case 'factorial': return row(P(a[0]!) < 9 ? paren(L(0)) : L(0), mo('!'));
    case 'factorial2': return row(P(a[0]!) < 9 ? paren(L(0)) : L(0), mo('!!'));
    case 'binomial': return paren(`<mfrac linethickness="0">${row(L(0))}${row(L(1))}</mfrac>`);
    case 'And': case 'Or': return row(sep([...a].sort(compareExpr).map(x => ml(x)), e.name === 'And' ? '∧' : '∨'));
    case 'Not': return row(mo('¬'), wrap(a[0]!, 9));
    case 'Tuple': return paren(sep(a.map(ml)));
    case 'List': return paren(sep(a.map(ml)), '[', ']');
    case 'FiniteSet': return paren(sep([...a].sort(compareExpr).map(ml)), '{', '}');
    case 'Interval': return paren(sep([L(0), L(1)]), a[2] === True ? '(' : '[', a[3] === True ? ')' : ']');
    case 'Union': return row(sep(a.map(ml), '∪'));
    case 'Intersection': return row(sep(a.map(ml), '∩'));
    case 'ImageSet': return paren(row(L(1), mo('|'), L(0), mo('∈'), L(2)), '{', '}');
    case 'Piecewise': return row(mo('{'), `<mtable columnalign="left left">${a.map(p => `<mtr><mtd>${ml(p.args[0]!)}</mtd><mtd>${p.args[1] === True ? '<mtext>otherwise</mtext>' : row('<mtext>if&#160;</mtext>', ml(p.args[1]!))}</mtd></mtr>`).join('')}</mtable>`);
    case 'Integral': return row(...a.slice(1).reverse().map(l => (l.args.length === 3 ? `<msubsup>${mo('∫')}${row(ml(l.args[1]!))}${row(ml(l.args[2]!))}</msubsup>` : mo('∫'))), wrap(a[0]!, 2), ...a.slice(1).flatMap(l => ['<mspace width="0.17em"/>', mi('d'), ml(l.args[0]!)]));
    case 'Sum': case 'Product': return row(...a.slice(1).reverse().map(l => `<munderover>${mo(e.name === 'Sum' ? '∑' : '∏')}${row(ml(l.args[0]!), mo('='), ml(l.args[1]!))}${row(ml(l.args[2]!))}</munderover>`), wrap(a[0]!, 2));
    case 'Limit': return row(`<munder>${mo('lim')}${row(L(1), mo('→'), L(2))}</munder>`, wrap(a[0]!, 2));
    case 'Derivative': { const d = a[0]!.freeSymbols.length > 1 ? '∂' : 'd', n = a.slice(1).reduce((s, l) => s + Number((l.args[1] as any).p), 0), pw = (s: string, k: number) => (k > 1 ? `<msup>${s}${mn(`${k}`)}</msup>` : s); return row(`<mfrac>${pw(mi(d), n)}${row(...a.slice(1).flatMap(l => [mi(d), pw(ml(l.args[0]!), Number((l.args[1] as any).p))]))}</mfrac>`, wrap(a[0]!, 3)); }
    case 'besselj': case 'bessely': case 'besseli': case 'besselk': return row(`<msub>${head(e)}${row(L(0))}</msub>`, paren(L(1)));
    case 'O': return row(mi('O'), paren(L(0)));
    case 'CRootOf': return row(mi('CRootOf'), paren(sep(a.map(ml))));
  }
  return row(head(e), mo('\u2061'), paren(sep(a.map(ml))));
}
function value(v: any): string {
  if (v instanceof ExprClass) return ml(v as Expr);
  if (v instanceof Matrix) return paren(`<mtable>${v.data.map(r => `<mtr>${r.map(x => `<mtd>${ml(x)}</mtd>`).join('')}</mtr>`).join('')}</mtable>`, '[', ']');
  if (Array.isArray(v)) return paren(sep(v.map(value)), '[', ']');
  if (v instanceof Map) return paren(sep([...v].map(([a, b]) => row(value(a), mo(':'), value(b)))), '{', '}');
  if (v && typeof v === 'object') return paren(sep(Object.entries(v).map(([a, b]) => row(symbolML(a), mo('='), value(b)))), '{', '}');
  return `<mtext>${esc(String(v))}</mtext>`;
}
/** MathML element for an expression, a matrix or any value returned by `evaluate`. */
export const toMathML = (v: unknown, display: 'block' | 'inline' = 'block'): string => `<math xmlns="http://www.w3.org/1998/Math/MathML" display="${display}">${value(v)}</math>`;
export { none };
