/**
 * Core expression tree: numbers, symbols, Add/Mul/Pow with automatic evaluation,
 * applied functions, assumptions, differentiation, substitution and traversal.
 *
 * Expressions are immutable. Structural equality is equality of `key`.
 */
import * as B from './bigfloat.ts';
import type { BC, BF } from './bigfloat.ts';

export type Tri = boolean | undefined;
export type Prop = 'real' | 'positive' | 'negative' | 'zero' | 'integer' | 'rational' | 'even' | 'odd' | 'finite'
  | 'imaginary' | 'nonnegative' | 'nonpositive' | 'nonzero' | 'prime' | 'complex' | 'extended_real';
export type Assumptions = Partial<Record<Prop, boolean>>;
/** Anything accepted where an expression is expected. */
export type ExprLike = Expr | number | bigint | string;

/** Prototype-free lookup table: keys come from user input, so `constructor` must not resolve. */
export const dict = <T>(o: Record<string, T>): Record<string, T> => Object.assign(Object.create(null) as Record<string, T>, o);
/** Late-bound operations so that the core does not import the algorithm modules. */
export const hooks: {
  evalfC: (e: Expr, prec: number) => BC | undefined;
  print: (e: Expr) => string;
  latex: (e: Expr) => string;
  parse: (s: string) => Expr;
  addOrder?: (terms: Expr[]) => Expr;
  mulOrder?: (factors: Expr[]) => Expr;
  ops: Record<string, (...a: any[]) => any>;
} = { ops: {} } as any;

/** Cooperative wall-clock limit, checked inside the expensive inner loops. */
export class TimeLimitError extends RangeError {}
let deadline = Infinity, tick = 0;
export function checkTime(): void { if (deadline !== Infinity && (++tick & 63) === 0 && Date.now() > deadline) throw new TimeLimitError('time limit exceeded'); }
/** Run f with a time limit in milliseconds; nested limits can only shorten it. */
export function withTimeLimit<T>(ms: number, f: () => T): T { const old = deadline; deadline = Math.min(old, Date.now() + ms); try { return f(); } finally { deadline = old; } }
export const timeIsUp = (): boolean => Date.now() > deadline;

export abstract class ExprBase {
  abstract readonly kind: 'rat' | 'float' | 'const' | 'sym' | 'add' | 'mul' | 'pow' | 'func';
  readonly args: readonly Expr[];
  private _key?: string;
  private _free?: ReadonlyMap<string, Sym>;
  /** @internal memoised assumption queries */
  _asm?: Map<Prop, Tri>;
  constructor(args: readonly Expr[] = []) { this.args = args; }
  /** `this` typed as the expression union. */
  private get self(): Expr { return this as unknown as Expr; }
  protected abstract makeKey(): string;
  get key(): string { return (this._key ??= this.makeKey()); }
  get free(): ReadonlyMap<string, Sym> { return (this._free ??= computeFree(this.self)); }

  /** Structural equality (SymPy's `==`). */
  equals(o: ExprLike): boolean { return this.key === S(o).key; }
  has(o: Expr | string): boolean { return has(this.self, o); }
  is(p: Prop): Tri { return is(this.self, p); }
  get freeSymbols(): Sym[] { return [...this.free.values()].sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0)); }

  add(...o: ExprLike[]): Expr { return add(this.self, ...o.map(S)); }
  sub(o: ExprLike): Expr { return sub(this.self, S(o)); }
  mul(...o: ExprLike[]): Expr { return mul(this.self, ...o.map(S)); }
  div(o: ExprLike): Expr { return div(this.self, S(o)); }
  pow(o: ExprLike): Expr { return pow(this.self, S(o)); }
  neg(): Expr { return neg(this.self); }

  diff(...v: (ExprLike)[]): Expr { return diffN(this.self, v.map(S)); }
  subs(old: ExprLike | Map<Expr, ExprLike> | [ExprLike, ExprLike][], nw?: ExprLike): Expr {
    if (old instanceof Map) return subsAll(this.self, [...old].map(([a, b]) => [a, S(b)]));
    if (Array.isArray(old)) return subsAll(this.self, old.map(([a, b]) => [S(a), S(b)]));
    return subs(this.self, S(old), S(nw!));
  }
  expand(hints?: ExpandHints): Expr { return expand(this.self, hints); }
  evalf(digits = 15): Expr { return hooks.ops.N!(this.self, digits); }
  simplify(): Expr { return hooks.ops.simplify!(this.self); }
  factor(...g: ExprLike[]): Expr { return hooks.ops.factor!(this.self, ...g.map(S)); }
  integrate(...lims: any[]): Expr { return hooks.ops.integrate!(this.self, ...lims); }
  limit(x: ExprLike, a: ExprLike, dir?: string): Expr { return hooks.ops.limit!(this.self, S(x), S(a), dir); }
  series(x: ExprLike, a: ExprLike = 0, n = 6): Expr { return hooks.ops.series!(this.self, S(x), S(a), n); }
  /** Evaluate unevaluated integrals, sums, limits and derivatives. */
  doit(): Expr { return hooks.ops.doit!(this.self); }
  toString(): string { return hooks.print(this.self); }
  toLatex(): string { return hooks.latex(this.self); }
  toJSON(): string { return this.toString(); }
  /** Double precision value; NaN when the expression is not a real number. */
  toNumber(): number {
    if (this.self === oo) return Infinity;
    if (this.self === noo) return -Infinity;
    const c = hooks.evalfC(this.self, 64);
    return c && B.isZero(c.im) ? B.toNumber(c.re) : NaN;
  }
}

/** A mathematical expression; discriminated by `kind`. */
export type Expr = Rat | Flt | Const | Sym | Add | Mul | Pow | Func;
export const Expr = ExprBase;

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------
export const bgcd = (a: bigint, b: bigint): bigint => { if (a < 0n) a = -a; if (b < 0n) b = -b; while (b) [a, b] = [b, a % b]; return a; };
export const bmod = (a: bigint, n: bigint): bigint => { const r = a % n; return r !== 0n && r < 0n !== n < 0n ? r + n : r; };
export const babs = (a: bigint): bigint => (a < 0n ? -a : a);

/** Exact rational number (integers have q = 1). */
export class Rat extends ExprBase {
  readonly kind = 'rat';
  readonly p: bigint;
  readonly q: bigint;
  constructor(p: bigint, q: bigint) { super(); this.p = p; this.q = q; }
  protected makeKey() { return this.q === 1n ? `${this.p}` : `${this.p}/${this.q}`; }
  get isInt() { return this.q === 1n; }
}
const small: Rat[] = [];
for (let i = -16; i <= 64; i++) small.push(new Rat(BigInt(i), 1n));
export function int(n: number | bigint): Rat {
  if (typeof n === 'number') {
    if (n >= -16 && n <= 64 && Number.isInteger(n)) return small[n + 16]!;
    n = BigInt(n);
  }
  return n >= -16n && n <= 64n ? small[Number(n) + 16]! : new Rat(n, 1n);
}
export function rat(p: number | bigint, q: number | bigint = 1n): Rat {
  p = BigInt(p); q = BigInt(q);
  if (q === 0n) throw new RangeError('Rational with zero denominator');
  if (q === 1n) return int(p);
  if (q === 2n && p === 1n) return half;
  const g = bgcd(p, q);
  if (q < 0n) { p = -p; q = -q; }
  return q === g ? int(p / g) : p === g && q === 2n * g ? half : new Rat(p / g, q / g);
}
export const zero = int(0), one = int(1), two = int(2), none = int(-1), half: Rat = new Rat(1n, 2n);
export const radd = (a: Rat, b: Rat) => (a.q === 1n && b.q === 1n ? int(a.p + b.p) : rat(a.p * b.q + b.p * a.q, a.q * b.q));
export const rsub = (a: Rat, b: Rat) => rat(a.p * b.q - b.p * a.q, a.q * b.q);
export const rmul = (a: Rat, b: Rat) => (a.q === 1n && b.q === 1n ? int(a.p * b.p) : rat(a.p * b.p, a.q * b.q));
export const rdiv = (a: Rat, b: Rat) => rat(a.p * b.q, a.q * b.p);
export const rneg = (a: Rat) => (a.q === 1n ? int(-a.p) : new Rat(-a.p, a.q));
export const rcmp = (a: Rat, b: Rat) => { const d = a.p * b.q - b.p * a.q; return d > 0n ? 1 : d < 0n ? -1 : 0; };
export const rfloor = (a: Rat): bigint => (a.p - bmod(a.p, a.q)) / a.q;
export function rpowi(a: Rat, n: bigint): Rat {
  return n >= 0n ? rat(a.p ** n, a.q ** n) : rat(a.q ** -n, a.p ** -n);
}

export const digitsToBits = (d: number) => Math.max(1, Math.round((d + 1) * 3.3219280948873626));
/** Floating point number carrying its own decimal precision. */
export class Flt extends ExprBase {
  readonly kind = 'float';
  readonly v: BF;
  readonly digits: number;
  constructor(v: BF, digits = 15) { super(); this.v = B.rnd(v, digitsToBits(digits)); this.digits = digits; }
  protected makeKey() { return `F${B.toDecimal(this.v, this.digits + 2, true)}@${this.digits}`; }
}
export const float = (x: number | string, digits?: number): Flt => {
  if (typeof x === 'number') return new Flt(B.fromNumber(x), digits ?? 15);
  const d = digits ?? Math.max(15, x.replace(/[eE].*$/, '').replace(/^[-+0.]+|\./g, '').length);
  return new Flt(B.fromDecimal(x, digitsToBits(d) + 5), d);
};
export type Num = Rat | Flt;
export const isNum = (e: Expr): e is Num => e.kind === 'rat' || e.kind === 'float';
export const isRat = (e: Expr): e is Rat => e.kind === 'rat';
/** Brands keep the false branch of a guard from excluding the whole class. */
export type IntExpr = Rat & { readonly __int?: true } & { readonly q: 1n };
export type NamedFunc = Func & { readonly name: string & { readonly __named: true } };
export const isInt = (e: Expr): e is IntExpr => e.kind === 'rat' && e.q === 1n;
const toBF = (a: Num, p: number): BF => (a.kind === 'rat' ? B.fromRat(a.p, a.q, p) : a.v);
function fop(a: Num, b: Num, f: (x: BF, y: BF, p: number) => BF): Flt {
  const d = Math.min(a.kind === 'float' ? a.digits : Infinity, b.kind === 'float' ? b.digits : Infinity), p = digitsToBits(d);
  return new Flt(f(toBF(a, p + 10), toBF(b, p + 10), p), d);
}
const nadd = (a: Num, b: Num): Num => (a.kind === 'rat' && b.kind === 'rat' ? radd(a, b) : a === zero ? b : b === zero ? a : fop(a, b, B.add));
export const nmul = (a: Num, b: Num): Num => (a.kind === 'rat' && b.kind === 'rat' ? rmul(a, b) : a === one ? b : b === one ? a : a === zero || b === zero ? zero : fop(a, b, B.mul));
export const nsgn = (a: Num): number => (a.kind === 'rat' ? (a.p > 0n ? 1 : a.p < 0n ? -1 : 0) : B.sgn(a.v));
export const ncmp = (a: Num, b: Num): number => (a.kind === 'rat' && b.kind === 'rat' ? rcmp(a, b) : B.cmp(toBF(a, 200), toBF(b, 200)));

// ---------------------------------------------------------------------------
// Constants, symbols and composite nodes
// ---------------------------------------------------------------------------
export class Const extends ExprBase {
  readonly kind = 'const';
  readonly name: string;
  constructor(name: string) { super(); this.name = name; }
  protected makeKey() { return `@${this.name}`; }
}
export const pi = new Const('pi'), E = new Const('E'), I = new Const('I'), EulerGamma = new Const('EulerGamma'),
  Catalan = new Const('Catalan'), GoldenRatio = new Const('GoldenRatio'),
  oo = new Const('oo'), noo = new Const('-oo'), zoo = new Const('zoo'), nan = new Const('nan'),
  True = new Const('True'), False = new Const('False'),
  EmptySet = new Const('EmptySet'), Reals = new Const('Reals'), Integers = new Const('Integers'), Complexes = new Const('Complexes'),
  Naturals = new Const('Naturals'), Naturals0 = new Const('Naturals0'), Rationals = new Const('Rationals');
export const constants: ReadonlyMap<string, Const> = new Map(
  [pi, E, I, EulerGamma, Catalan, GoldenRatio, oo, zoo, nan, True, False, EmptySet, Reals, Integers, Complexes, Naturals, Naturals0, Rationals].map(c => [c.name, c]));
export const bool = (b: boolean) => (b ? True : False);
export const isInfinite = (e: Expr) => e === oo || e === noo || e === zoo;

const implied: Partial<Record<Prop, Assumptions>> = {
  prime: { integer: true, positive: true }, even: { integer: true, odd: false }, odd: { integer: true, even: false, zero: false },
  integer: { rational: true }, rational: { real: true }, zero: { even: true, nonnegative: true, nonpositive: true, positive: false, negative: false },
  positive: { real: true, zero: false, negative: false, nonnegative: true, nonpositive: false },
  negative: { real: true, zero: false, positive: false, nonnegative: false, nonpositive: true },
  nonnegative: { real: true, negative: false }, nonpositive: { real: true, positive: false }, nonzero: { zero: false },
  real: { finite: true, complex: true, imaginary: false, extended_real: true }, imaginary: { real: false, complex: true, zero: false, finite: true },
  complex: { finite: true },
};
function closeAssumptions(a: Assumptions): Assumptions {
  const r: Assumptions = {};
  const set = (k: Prop, v: boolean) => {
    if (r[k] !== undefined) { if (r[k] !== v) throw new TypeError(`inconsistent assumptions: ${k}`); return; }
    r[k] = v;
    if (v) for (const [k2, v2] of Object.entries(implied[k] ?? {})) set(k2 as Prop, v2!);
    if (!v && k === 'zero') r.nonzero ??= true;
    if (r.integer && r.even === false) r.odd ??= true;
    if (r.integer && r.odd === false) r.even ??= true;
    if (r.nonnegative && r.zero === false && r.positive === undefined) set('positive', true);
    if (r.nonpositive && r.zero === false && r.negative === undefined) set('negative', true);
  };
  for (const [k, v] of Object.entries(a)) if (v !== undefined) set(k as Prop, v);
  return r;
}
export class Sym extends ExprBase {
  readonly kind = 'sym';
  readonly name: string;
  readonly assumptions: Assumptions;
  readonly id: number;
  constructor(name: string, a: Assumptions, id: number) { super(); this.name = name; this.assumptions = a; this.id = id; }
  protected makeKey() {
    const a = Object.entries(this.assumptions).filter(([, v]) => v !== undefined).map(([k, v]) => (v ? k : '!' + k)).sort().join(',');
    return `$${this.name}${a ? `{${a}}` : ''}${this.id ? `#${this.id}` : ''}`;
  }
}
const symTable = new Map<string, Sym>();
/** Symbols are interned: equal names and assumptions give the identical object. */
export const symbol = (name: string, a: Assumptions = {}): Sym => { const s = new Sym(name, closeAssumptions(a), 0), h = symTable.get(s.key); if (h) return h; symTable.set(s.key, s); return s; };
/** `symbols('x y z')` returns an array of symbols. */
export const symbols = (names: string, a: Assumptions = {}): Sym[] => names.split(/[\s,]+/).filter(Boolean).map(n => symbol(n, a));
let dummyId = 0;
export const dummy = (name = 'x', a: Assumptions = {}): Sym => new Sym(name, closeAssumptions(a), ++dummyId);

export class Add extends ExprBase {
  readonly kind = 'add';
  protected makeKey() { return `(+${this.args.map(a => a.key).join(' ')})`; }
}
export class Mul extends ExprBase {
  readonly kind = 'mul';
  protected makeKey() { return `(*${this.args.map(a => a.key).join(' ')})`; }
}
export class Pow extends ExprBase {
  readonly kind = 'pow';
  readonly base: Expr;
  readonly exp: Expr;
  constructor(b: Expr, e: Expr) { super([b, e]); this.base = b; this.exp = e; }
  protected makeKey() { return `(^${this.base.key} ${this.exp.key})`; }
}
/** Applied function, relation, boolean operation or unevaluated operator (Integral, Sum, ...). */
export class Func extends ExprBase {
  readonly kind = 'func';
  readonly name: string;
  constructor(name: string, args: readonly Expr[]) { super(args); this.name = name; }
  protected makeKey() { return `(${this.name}${this.args.map(a => ' ' + a.key).join('')})`; }
}
export const isFunc = (e: Expr, name?: string): e is NamedFunc => e.kind === 'func' && (name === undefined || e.name === name);
export const isAdd = (e: Expr): e is Add => e.kind === 'add';
export const isMul = (e: Expr): e is Mul => e.kind === 'mul';
export const isPow = (e: Expr): e is Pow => e.kind === 'pow';
export const isSym = (e: Expr): e is Sym => e.kind === 'sym';
export const same = (a: Expr, b: Expr) => a === b || a.key === b.key;

export interface FuncDef {
  /** Automatic evaluation; undefined keeps the call unevaluated. */
  eval?: (args: readonly Expr[]) => Expr | undefined;
  /** Partial derivative with respect to argument i. */
  diff?: (args: readonly Expr[], i: number) => Expr | undefined;
  evalf?: (args: BC[], prec: number) => BC | undefined;
  is?: (args: readonly Expr[], p: Prop) => Tri;
  latex?: string;
  /** Allowed argument counts. */
  nargs?: readonly number[];
}
export const defs = new Map<string, FuncDef>();
export function func(name: string, ...args: ExprLike[]): Expr {
  const a = args.map(S), d = defs.get(name);
  if (d?.nargs && !d.nargs.includes(a.length)) throw new TypeError(`${name} takes ${d.nargs.join(' or ')} argument(s), got ${a.length}`);
  if (a.some(x => x === nan) && d?.eval && !structural.has(name)) return nan;
  return d?.eval?.(a) ?? new Func(name, a);
}
/** Heads that are containers or bind variables rather than numeric functions. */
export const structural = new Set(['Tuple', 'List', 'Piecewise', 'Integral', 'Sum', 'Product', 'Limit', 'Derivative', 'Subs', 'O',
  'Eq', 'Ne', 'Lt', 'Le', 'Gt', 'Ge', 'And', 'Or', 'Not', 'Interval', 'FiniteSet', 'Union', 'Intersection', 'Complement', 'ImageSet', 'ConditionSet', 'AccumBounds', 'Contains']);
export const tuple = (...a: Expr[]): Expr => new Func('Tuple', a);

/** Convert JavaScript values to expressions. Strings are parsed. */
export function S(x: ExprLike): Expr {
  if (x instanceof ExprBase) return x as Expr;
  if (typeof x === 'bigint') return int(x);
  if (typeof x === 'number') {
    if (Number.isInteger(x)) return int(x);
    return Number.isNaN(x) ? nan : x === Infinity ? oo : x === -Infinity ? noo : float(x);
  }
  if (typeof x === 'string') return hooks.parse(x);
  throw new TypeError(`cannot convert ${String(x)} to an expression`);
}

// ---------------------------------------------------------------------------
// Add
// ---------------------------------------------------------------------------
const byKey = (a: Expr, b: Expr) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0);
/** Split into numeric coefficient and the rest. */
export function coeffMul(e: Expr): [Num, Expr] {
  if (isNum(e)) return [e, one];
  if (e.kind === 'mul' && isNum(e.args[0]!)) return [e.args[0]!, e.args.length === 2 ? e.args[1]! : new Mul(e.args.slice(1))];
  return [one, e];
}
function withCoeff(c: Num, t: Expr): Expr {
  if (c === one) return t;
  if (t === one) return c;
  if (t.kind === 'add') return new Mul([c, t]);
  return t.kind === 'mul' ? new Mul([c, ...t.args]) : new Mul([c, t]);
}
export function add(...input: Expr[]): Expr {
  let c: Num = zero, inf: Expr | undefined;
  const terms = new Map<string, [Num, Expr]>();
  let order = false;
  const stack = input.slice().reverse();
  while (stack.length) {
    const a = stack.pop()!;
    if (a.kind === 'add') { for (let i = a.args.length - 1; i >= 0; i--) stack.push(a.args[i]!); continue; }
    if (isNum(a)) { c = nadd(c, a); continue; }
    if (a === nan) return nan;
    if (isInfinite(a)) { if (inf && (inf !== a || a === zoo)) return nan; inf = a; continue; }
    if (a.kind === 'func' && a.name === 'O') order = true;
    const [k, t] = coeffMul(a), old = terms.get(t.key);
    if (old) old[0] = nadd(old[0], k); else terms.set(t.key, [k, t]);
  }
  let out: Expr[] = [];
  for (const [k, t] of terms.values()) {
    if (k.kind === 'rat' ? k.p === 0n : B.isZero(k.v)) continue;
    out.push(k !== one && t.kind === 'add' ? mul(k, t) : withCoeff(k, t));
  }
  if (out.some(o => o.kind === 'add')) return add(...out, c, ...(inf ? [inf] : []));
  if (order && hooks.addOrder) return hooks.addOrder(c === zero ? out : [c, ...out]);
  if (inf) {
    if (out.some(t => isMul(t) && t.args.some(isInfinite) && isReal(t))) return nan;
    out = out.filter(t => !(inf === zoo ? is(t, 'finite') : is(t, 'real')));
    if (!out.length) return inf;
    out.sort(byKey);
    return new Add([inf, ...out]);
  }
  out.sort(byKey);
  if (c !== zero && !(c.kind === 'float' && B.isZero(c.v) && out.length)) out.unshift(c);
  return out.length === 0 ? c : out.length === 1 ? out[0]! : new Add(out);
}
export const neg = (a: Expr): Expr => mul(none, a);
export const sub = (a: Expr, b: Expr): Expr => add(a, neg(b));

// ---------------------------------------------------------------------------
// Mul
// ---------------------------------------------------------------------------
export const baseExp = (e: Expr): [Expr, Expr] => (e.kind === 'pow' ? [e.base, e.exp] : [e, one]);
export function mul(...input: Expr[]): Expr {
  checkTime();
  let c: Num = one, n1: Rat = zero; // n1: exponent of (-1)
  let inf = 0, cinf = false, order = false;
  const bases = new Map<string, { b: Expr; ex: Map<string, [Num, Expr]> }>();
  const rads = new Map<bigint, Rat>();
  const stack = input.slice().reverse();
  while (stack.length) {
    const a = stack.pop()!;
    if (a.kind === 'mul') { for (let i = a.args.length - 1; i >= 0; i--) stack.push(a.args[i]!); continue; }
    if (isNum(a)) { c = nmul(c, a); continue; }
    if (a === nan) return nan;
    if (a === oo || a === noo) { inf = (inf || 1) * (a === oo ? 1 : -1); continue; }
    if (a === zoo) { cinf = true; continue; }
    if (a === I) { n1 = radd(n1, half); continue; }
    if (a.kind === 'func' && a.name === 'O') { order = true; }
    const [b, e] = baseExp(a);
    if (b.kind === 'rat' && e.kind === 'rat') {
      if (b.p === -1n && b.q === 1n) { n1 = radd(n1, e); continue; }
      if (b.q === 1n) { rads.set(b.p, radd(rads.get(b.p) ?? zero, e)); continue; }
    }
    let g = bases.get(b.key);
    if (!g) bases.set(b.key, (g = { b, ex: new Map() }));
    const [k, t] = coeffMul(e), old = g.ex.get(t.key);
    if (old) old[0] = nadd(old[0], k); else g.ex.set(t.key, [k, t]);
  }
  const zeroC = c.kind === 'rat' ? c.p === 0n : B.isZero(c.v);
  if (zeroC) {
    if (inf || cinf) return nan;
    return c;
  }
  let out: Expr[] = [];
  let again = false;
  for (const { b, ex } of bases.values()) {
    for (const [k, t] of ex.values()) {
      const e = t === one ? k : mul(k, t);
      if (e === zero) continue;
      const pw = ex.size === 1 && e === one ? b : pow(b, e);
      if (pw === one) continue;
      const [pb] = baseExp(pw);
      if (!same(pb, b) && !(pw.kind === 'func')) again = true;
      out.push(pw);
    }
  }
  if (rads.size) {
    // canonicalise numeric radicals through their prime factorisation
    if (rads.size > 1 || !isCanonRad(rads)) {
      const [k, fs] = radicals([...rads]);
      c = nmul(c, k); out.push(...fs);
    } else for (const [b, e] of rads) out.push(new Pow(int(b), e));
  }
  if (n1 !== zero) {
    const w = rfloor(n1);
    if (w & 1n) c = nmul(c, none);
    n1 = radd(n1, int(-w));
    if (n1.p !== 0n) out.push(n1.p === 1n && n1.q === 2n ? I : new Pow(none, n1));
  }
  if (again) return mul(c, ...(inf ? [inf > 0 ? oo : noo] : []), ...(cinf ? [zoo] : []), ...out);
  if (order && hooks.mulOrder && out.length + (c === one ? 0 : 1) > 1) return hooks.mulOrder([c, ...out]);
  if (cinf || inf) {
    if (out.some(t => is(t, 'zero'))) return nan;
    if (cinf) { out = out.filter(t => !(is(t, 'zero') === false)); return out.length ? new Mul([zoo, ...out.sort(byKey)]) : zoo; }
    let s = inf * nsgn(c);
    out = out.filter(t => { if (isPos(t)) return false; if (isNeg(t)) { s = -s; return false; } return true; });
    if (!out.length) return s > 0 ? oo : noo;
    return new Mul([s > 0 ? oo : noo, ...out.sort(byKey)]);
  }
  if (!out.length) return c;
  if (c === one && out.length === 1) return out[0]!;
  if (out.length === 1 && out[0]!.kind === 'add') return add(...out[0]!.args.map(t => mul(c, t)));
  out.sort(byKey);
  return new Mul(c === one ? out : [c, ...out]);
}
export const div = (a: Expr, b: Expr): Expr => mul(a, pow(b, none));
export const inv = (a: Expr): Expr => pow(a, none);

const factorCache = new Map<bigint, [bigint, number][]>();
/** Partial factorisation by trial division; a large cofactor is returned as is. */
export function smallFactors(n: bigint): [bigint, number][] {
  const hit = factorCache.get(n);
  if (hit) return hit;
  const key = n, r: [bigint, number][] = [];
  for (let d = 2n; d < 32768n && d * d <= n; d += d === 2n ? 1n : 2n) {
    let k = 0;
    while (n % d === 0n) { n /= d; k++; }
    if (k) r.push([d, k]);
  }
  if (n > 1n) {
    let k = 1;
    if (n > 1n << 30n) for (let q = 2; q <= 64 && q < B.bitLength(n); q++) { const t = iroot(n, q); if (t ** BigInt(q) === n) { n = t; k *= q; q = 1; } }
    r.push([n, k]);
  }
  if (factorCache.size > 5000) factorCache.clear();
  factorCache.set(key, r);
  return r;
}
/** Integer k-th root (floor). */
export function iroot(n: bigint, k: number): bigint {
  if (k === 2) return B.isqrt(n);
  if (n < 2n) return n;
  const K = BigInt(k);
  let x = 1n << BigInt(Math.ceil(B.bitLength(n) / k));
  for (;;) { const y = ((K - 1n) * x + n / x ** (K - 1n)) / K; if (y >= x) return x; x = y; }
}
function radicals(list: [bigint, Rat][]): [Rat, Expr[]] {
  const pr = new Map<bigint, Rat>();
  let c: Rat = one;
  for (const [b, e] of list) for (const [p, k] of smallFactors(b)) pr.set(p, radd(pr.get(p) ?? zero, rmul(int(k), e)));
  const groups = new Map<string, [Rat, bigint]>();
  for (const [p, e] of pr) {
    const w = rfloor(e), f = radd(e, int(-w));
    if (w) c = rmul(c, rpowi(int(p), w));
    if (f.p === 0n) continue;
    const g = groups.get(f.key);
    if (g) g[1] *= p; else groups.set(f.key, [f, p]);
  }
  return [c, [...groups.values()].map(([e, b]) => new Pow(int(b), e))];
}
function isCanonRad(m: Map<bigint, Rat>): boolean {
  for (const [b, e] of m) if (rcmp(e, zero) <= 0 || rcmp(e, one) >= 0 || smallFactors(b).some(f => f[1] > 1)) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Pow
// ---------------------------------------------------------------------------
export const sqrt = (e: ExprLike): Expr => pow(S(e), half);
export const cbrt = (e: ExprLike): Expr => pow(S(e), rat(1, 3));
export const root = (e: ExprLike, n: ExprLike): Expr => pow(S(e), inv(S(n)));
export const exp = (e: ExprLike): Expr => pow(E, S(e));
/** Multiple r with e = r*I*pi, if any. */
export function iPiCoeff(e: Expr): Rat | undefined {
  if (e.kind !== 'mul') return undefined;
  const [c, r] = coeffMul(e);
  return c.kind === 'rat' && r.kind === 'mul' && r.args.length === 2 && r.args.includes(I) && r.args.includes(pi) ? c : undefined;
}
export function pow(b: Expr, e: Expr): Expr {
  if (e === zero) return one;
  if (e === one) return b;
  if (b === nan || e === nan) return nan;
  if (b === one) return isInfinite(e) ? nan : one;
  if (e === zoo) return nan;
  if (b.kind === 'const') {
    if (b === E) { const r = expEval(e); if (r) return r; }
    if (b === I && e.kind === 'rat') return pow(none, rdiv(e, two));
    if (b === oo || b === noo || b === zoo) {
      if (isPos(e)) {
        if (b === oo || b === zoo) return b;
        return isInt(e) ? (e.p & 1n ? noo : oo) : e === oo ? zoo : new Pow(b, e);
      }
      if (isNeg(e)) return zero;
    }
  }
  if (e === oo || e === noo) {
    if (isNum(b) || isNumeric(b)) {
      const a = absVal(b);
      if (a) {
        const s = compareNum(a, one);
        if (s === 0) return nan;
        if (s !== undefined) return (s > 0) === (e === oo) ? (isPos(b) ? oo : zoo) : zero;
      }
    }
    return new Pow(b, e);
  }
  if (b.kind === 'rat' && b.p === 0n) {
    if (isPos(e)) return zero;
    if (isNeg(e)) return zoo;
    return new Pow(b, e);
  }
  if (b.kind === 'float' && B.isZero(b.v) && isNum(e)) return nsgn(e) > 0 ? b : zoo;
  if (isNum(b) && isNum(e)) {
    if (b.kind === 'rat' && e.kind === 'rat') {
      if (e.q === 1n) {
        if (babs(e.p) * BigInt(B.bitLength(b.p) + B.bitLength(b.q)) > 40_000_000n) return new Pow(b, e);
        return rpowi(b, e.p);
      }
      if (b.p < 0n) return b.p === -1n && b.q === 1n ? negOnePow(e) : mul(pow(rneg(b), e), negOnePow(e));
      const list: [bigint, Rat][] = [];
      if (b.p !== 1n) list.push([b.p, e]);
      if (b.q !== 1n) list.push([b.q, rneg(e)]);
      const [c, fs] = radicals(list);
      return fs.length === 1 && c === one ? fs[0]! : fs.length ? new Mul(c === one ? fs.sort(byKey) : [c, ...fs.sort(byKey)]) : c;
    }
    const d = Math.min(b.kind === 'float' ? b.digits : Infinity, e.kind === 'float' ? e.digits : Infinity), p = digitsToBits(d);
    return complexFloat(B.cpow(B.C(toBF(b, p + 10)), B.C(toBF(e, p + 10)), p), d);
  }
  if (b.kind === 'rat' && b.p === 1n) return pow(int(b.q), neg(e));
  if (b.kind === 'pow') {
    const { base: bb, exp: be } = b;
    if (isInt(e) || (be.kind === 'rat' && rcmp(be, one) <= 0 && rcmp(be, none) > 0) || (isNonneg(bb) && isReal(be) && e.kind === 'rat')) return pow(bb, mul(be, e));
    if (is(be, 'even') && isReal(bb) && isNum(e)) return pow(func('Abs', bb), mul(be, e));
  }
  if (b.kind === 'mul') {
    if (isInt(e)) return mul(...b.args.map(a => pow(a, e)));
    // -log(1/3) and the like: a positive product that must stay whole
    if (isNum(e) && !(b.args.length === 2 && b.args[0] === none && isNeg(b.args[1]!))) {
      const pos: Expr[] = [], rest: Expr[] = [];
      let s = 1;
      for (const a of b.args) {
        if (a === none) s = -s;
        else if (isNonneg(a)) pos.push(a);
        else if (isNeg(a)) { pos.push(neg(a)); s = -s; }
        else rest.push(a);
      }
      if (pos.length) {
        if (s < 0) rest.unshift(none);
        return mul(...pos.map(a => pow(a, e)), rest.length ? pow(mul(...rest), e) : one);
      }
    }
  }
  if (isInt(e) && e.p < 0n && b.kind === 'add') {
    // 1/(a + b I) with rational parts is rationalised, as in SymPy
    const g = gaussian(b);
    if (g) {
      const [x, y] = g, n = radd(rmul(x, x), rmul(y, y));
      const w = add(rdiv(x, n), mul(rneg(rdiv(y, n)), I));
      if (e.p === -1n) return w;
      return pow(w, rneg(e));
    }
  }
  if (e.kind === 'float' && b.kind === 'const' && !isInfinite(b) && b !== E) {
    const v = hooks.evalfC(new Pow(b, e), digitsToBits(e.digits));
    if (v) return complexFloat(v, e.digits);
  }
  if (b.kind === 'func') {
    if (b.name === 'Abs' && is(e, 'even') && isReal(b.args[0]!)) return pow(b.args[0]!, e);
    if (b.name === 'O' && hooks.ops.powOrder) return hooks.ops.powOrder(b, e);
  }
  return new Pow(b, e);
}
/** Rational real and imaginary parts of a Gaussian rational. */
export function gaussian(e: Expr): [Rat, Rat] | undefined {
  let x: Rat = zero, y: Rat = zero;
  for (const t of e.kind === 'add' ? e.args : [e]) {
    if (t.kind === 'rat') x = t;
    else if (t === I) y = one;
    else if (t.kind === 'mul' && t.args.length === 2 && t.args[1] === I && t.args[0]!.kind === 'rat') y = t.args[0] as Rat;
    else return undefined;
  }
  return [x, y];
}
function negOnePow(e: Rat): Expr {
  const w = rfloor(e), f = radd(e, int(-w)), s = w & 1n ? none : one;
  if (f.p === 0n) return s;
  const r = f.p === 1n && f.q === 2n ? I : new Pow(none, f);
  return s === one ? r : new Mul([none, r]);
}
export function complexFloat(v: BC, digits: number): Expr {
  const re = new Flt(v.re, digits);
  return B.isZero(v.im) ? re : B.isZero(v.re) ? mul(new Flt(v.im, digits), I) : add(re, mul(new Flt(v.im, digits), I));
}
function expEval(e: Expr): Expr | undefined {
  if (e === oo) return oo;
  if (e === noo) return zero;
  if (e.kind === 'float') return new Flt(B.exp(e.v, digitsToBits(e.digits)), e.digits);
  if (isFunc(e, 'log')) return e.args[0]!;
  const r = iPiCoeff(e);
  if (r) {
    if (r.q === 1n) return r.p & 1n ? none : one;
    if (r.q === 2n) return bmod(r.p, 4n) === 1n ? I : neg(I);
    const w = 2n * rfloor(rdiv(radd(r, one), two)), m = radd(r, int(-w)); // reduce to [-1, 1)
    return w === 0n ? undefined : new Pow(E, mul(m, I, pi));
  }
  if (e.kind === 'mul') {
    const [c, t] = coeffMul(e);
    if (isFunc(t, 'log') && c.kind === 'rat') return pow(t.args[0]!, c);
  }
  if (e.kind === 'add') {
    const outF: Expr[] = [], keep: Expr[] = [];
    for (const t of e.args) {
      const v = t.kind === 'const' || t.kind === 'float' ? undefined : expEval(t);
      if (v && !(isPow(v) && v.base === E)) outF.push(v); else keep.push(t);
    }
    if (outF.length) return mul(...outF, pow(E, add(...keep)));
  }
  return undefined;
}

// ---------------------------------------------------------------------------
// Assumptions
// ---------------------------------------------------------------------------
export const isPos = (e: Expr) => e === oo || is(e, 'positive') === true;
export const isNeg = (e: Expr) => e === noo || is(e, 'negative') === true;
export const isNonneg = (e: Expr) => e === oo || is(e, 'nonnegative') === true;
export const isReal = (e: Expr) => is(e, 'real') === true;
/** No free symbols and no unevaluated structure: has a numeric value. */
export function isNumeric(e: Expr): boolean {
  if (e.free.size) return false;
  if (e.kind === 'const') return !isInfinite(e) && e !== nan && e !== True && e !== False && !/Set|s$|0$/.test(e.name);
  if (e.kind === 'func') { const d = defs.get(e.name); if (!d?.evalf) return false; }
  return e.args.every(isNumeric);
}
function absVal(b: Expr): Expr | undefined { return isPos(b) ? b : isNeg(b) ? neg(b) : isNum(b) ? b : undefined; }
/** Sign of a - b for numeric expressions. */
export function compareNum(a: Expr, b: Expr): number | undefined {
  if (same(a, b)) return 0;
  if (isNum(a) && isNum(b)) return ncmp(a, b);
  if (a === oo || b === noo) return 1;
  if (a === noo || b === oo) return -1;
  const d = sub(a, b);
  return isPos(d) ? 1 : isNeg(d) ? -1 : is(d, 'zero') ? 0 : undefined;
}
export function is(e: Expr, p: Prop): Tri {
  if (e.kind === 'sym') return symIs(e, p);
  const memo = (e._asm ??= new Map());
  if (memo.has(p)) return memo.get(p);
  memo.set(p, undefined);
  const r = infer(e, p);
  memo.set(p, r);
  return r;
}
function symIs(s: Sym, p: Prop): Tri {
  const a = s.assumptions;
  if (a[p] !== undefined) return a[p];
  if (p === 'zero' && a.nonzero) return false;
  if (p === 'nonzero' && a.zero === false) return true;
  if ((p === 'positive' || p === 'negative' || p === 'integer' || p === 'rational') && a.real === false) return false;
  return undefined;
}
const not = (t: Tri): Tri => (t === undefined ? undefined : !t);
const all = (es: readonly Expr[], p: Prop): Tri => { let u = false; for (const x of es) { const t = is(x, p); if (t === false) return false; if (t === undefined) u = true; } return u ? undefined : true; };
function infer(e: Expr, p: Prop): Tri {
  switch (p) {
    case 'nonzero': return not(is(e, 'zero'));
    case 'prime': return undefined;
    case 'complex': return is(e, 'finite');
    case 'extended_real': return e === oo || e === noo ? true : is(e, 'real');
    case 'nonnegative': {
      if (is(e, 'positive') || is(e, 'zero')) return true;
      if (is(e, 'negative') || is(e, 'real') === false) return false;
      if (e.kind === 'add') return e.args.every(isNonneg) ? true : undefined;
      if (e.kind === 'mul') return e.args.every(isNonneg) ? true : e.args.filter(a => !isNonneg(a)).length === 2 && e.args.every(a => isNonneg(a) || is(a, 'nonpositive')) ? true : undefined;
      if (e.kind === 'pow') return isReal(e.base) && is(e.exp, 'even') && is(e.base, 'zero') !== undefined ? true : (isNonneg(e.base) && isReal(e.exp) && isNonneg(e.exp)) || (isReal(e.base) && isInt(e.exp) && e.exp.p > 0n && !(e.exp.p & 1n)) ? true : undefined;
      break;
    }
    case 'nonpositive': return is(e, 'negative') || is(e, 'zero') ? true : is(e, 'positive') ? false
      : e.kind === 'add' && e.args.every(a => is(a, 'nonpositive')) ? true
      : e.kind === 'mul' && e.args.filter(a => !isNonneg(a)).length === 1 && e.args.every(a => isNonneg(a) || is(a, 'nonpositive')) ? true : undefined;
    case 'even': if (is(e, 'integer') !== true) return is(e, 'integer'); break;
    case 'odd': { const i = is(e, 'integer'); return i !== true ? i : not(is(e, 'even')); }
  }
  switch (e.kind) {
    case 'rat':
      switch (p) {
        case 'positive': return e.p > 0n;
        case 'negative': return e.p < 0n;
        case 'zero': return e.p === 0n;
        case 'integer': return e.q === 1n;
        case 'even': return e.q === 1n && (e.p & 1n) === 0n;
        case 'imaginary': return false;
        default: return true;
      }
    case 'float':
      switch (p) {
        case 'positive': return B.sgn(e.v) > 0;
        case 'negative': return B.sgn(e.v) < 0;
        case 'zero': return B.isZero(e.v);
        case 'integer': case 'rational': case 'even': return undefined;
        case 'imaginary': return false;
        default: return true;
      }
    case 'const':
      if (e === I) return p === 'imaginary' || p === 'finite';
      if (isInfinite(e) || e === nan) return e === nan ? undefined : false;
      return p === 'positive' || p === 'real' || p === 'finite' ? true : p === 'rational' && (e === EulerGamma || e === Catalan) ? undefined : false;
    case 'func': {
      const d = defs.get(e.name), r = d?.is?.(e.args, p);
      if (r !== undefined) return r;
      if (p === 'rational' && is(e, 'integer')) return true;
      if (p === 'real' && d?.is && (d.is(e.args, 'positive') || d.is(e.args, 'negative') || d.is(e.args, 'nonnegative') || d.is(e.args, 'integer'))) return true;
      if (p === 'finite' && is(e, 'real')) return true;
      if (p === 'zero' && (d?.is?.(e.args, 'positive') || d?.is?.(e.args, 'negative'))) return false;
      break;
    }
    case 'add': {
      const a = e.args;
      if (p === 'integer' || p === 'rational' || p === 'finite') { const r = all(a, p); if (r) return true; if (r === false && p === 'integer' && a.filter(x => !is(x, 'integer')).length === 1) return false; return undefined; }
      if (p === 'even') { let odd = 0; for (const x of a) { const t = is(x, 'even'); if (t === undefined) return undefined; if (!t) odd++; } return odd % 2 === 0; }
      if (p === 'real') { if (all(a, 'real')) return true; const nr = a.filter(x => !isReal(x)); return nr.length === 1 && is(nr[0]!, 'imaginary') ? false : numericReal(e); }
      if (p === 'imaginary') return all(a, 'imaginary') || undefined;
      if (p === 'positive' || p === 'negative') {
        const P = p === 'positive' ? isPos : isNeg, N: Prop = p === 'positive' ? 'nonnegative' : 'nonpositive', Q: Prop = p === 'positive' ? 'nonpositive' : 'nonnegative';
        if (a.some(P) && a.every(x => is(x, N))) return true;
        if (a.every(x => is(x, Q))) return false;
      }
      if (p === 'zero') { if (is(e, 'real') && (is(e, 'positive') || is(e, 'negative'))) return false; const g = gaussian(e); if (g) return false; }
      break;
    }
    case 'mul': {
      const a = e.args;
      if (p === 'zero') return a.some(x => is(x, 'zero')) ? true : a.every(x => is(x, 'zero') === false) ? false : undefined;
      if (p === 'finite') return all(a, p) ? true : undefined;
      if (p === 'rational') return all(a, p) ? true : undefined;
      if (p === 'integer') { if (all(a, p)) return true; const [c, r] = coeffMul(e); return c.kind === 'rat' && c.q === 2n && is(r, 'even') ? true : c.kind === 'rat' && c.q !== 1n && a.length === 2 && is(r, 'integer') === false ? undefined : undefined; }
      if (p === 'even') return a.some(x => is(x, 'even')) && a.every(x => is(x, 'integer')) ? true : a.every(x => is(x, 'odd')) ? false : undefined;
      if (p === 'real' || p === 'imaginary') {
        let im = 0;
        for (const x of a) if (isReal(x)) continue; else if (is(x, 'imaginary')) im++; else return numericReal(e, p);
        if (im % 2 === 0) return p === 'real';
        return p === 'imaginary' ? (is(e, 'zero') === false ? true : undefined) : is(e, 'zero') === false ? false : undefined;
      }
      if (p === 'positive' || p === 'negative') {
        let s = 1;
        for (const x of a) if (isPos(x)) continue; else if (isNeg(x)) s = -s; else { s = 0; break; }
        if (s) return (s > 0) === (p === 'positive');
        if (is(e, 'zero') || is(e, 'real') === false) return false;
        if (a.every(x => isNonneg(x)) && p === 'negative') return false;
        if (a.every(x => isNonneg(x) || isNeg(x)) && a.filter(isNeg).length % 2 === (p === 'positive' ? 1 : 0)) return false;
      }
      break;
    }
    case 'pow': {
      const { base: b, exp: x } = e;
      if (p === 'zero') return is(b, 'zero') === false && is(x, 'finite') ? false : is(b, 'zero') && isPos(x) ? true : undefined;
      if (p === 'finite') return is(b, 'finite') && is(x, 'finite') && (is(b, 'zero') === false || isNonneg(x)) ? true : undefined;
      if (p === 'integer') return is(b, 'integer') && is(x, 'integer') && isNonneg(x) ? true : isNumeric(e) && b.kind === 'rat' ? false : undefined;
      if (p === 'rational') return is(b, 'rational') && is(x, 'integer') && (is(b, 'zero') === false || isNonneg(x)) ? true : b.kind === 'rat' && x.kind === 'rat' ? false : undefined;
      if (p === 'even') return is(b, 'even') && isPos(x) ? true : is(b, 'odd') && isNonneg(x) ? false : undefined;
      if (p === 'positive') {
        if (isPos(b) && isReal(x)) return true;
        if (isReal(b) && is(b, 'zero') === false && is(x, 'even')) return true;
        if (isNeg(b) && is(x, 'odd')) return false;
        if (is(e, 'real') === false || is(e, 'zero')) return false;
      }
      if (p === 'negative') return isNeg(b) && is(x, 'odd') ? true : is(e, 'positive') || is(e, 'real') === false || (isNonneg(b) && isReal(x)) || (isReal(b) && is(x, 'even')) ? false : undefined;
      if (p === 'real') {
        if (isPos(b) && isReal(x)) return true;
        if (isNonneg(b) && isNonneg(x)) return true;
        if (isReal(b) && is(x, 'integer') && (is(b, 'zero') === false || isNonneg(x))) return true;
        if (isNeg(b) && x.kind === 'rat' && x.q !== 1n) return false;
        if (is(b, 'imaginary') && is(x, 'integer')) return is(x, 'even');
        if (b === E && is(x, 'imaginary')) { const r = coeffMul(x); return is(div(x, mul(I, pi)), 'rational') && r ? is(div(x, mul(I, pi)), 'integer') : undefined; }
      }
      if (p === 'imaginary') return is(b, 'imaginary') && is(x, 'odd') ? true : isNeg(b) && x.kind === 'rat' && x.q === 2n ? true : is(e, 'real') ? false : undefined;
      break;
    }
  }
  if ((p === 'positive' || p === 'negative' || p === 'zero') && isNumeric(e)) {
    const v = hooks.evalfC(e, 40);
    if (!v) return undefined;
    if (p === 'zero') return B.cisZero(v) ? undefined : false;
    if (!B.isZero(v.im)) return false;
    if (B.isZero(v.re)) return undefined;
    return B.sgn(v.re) > 0 === (p === 'positive');
  }
  if ((p === 'positive' || p === 'negative') && is(e, 'real') === false) return false;
  return undefined;
}
function numericReal(e: Expr, p: 'real' | 'imaginary' = 'real'): Tri {
  if (!isNumeric(e)) return undefined;
  const v = hooks.evalfC(e, 40);
  if (!v) return undefined;
  if (p === 'real') return B.isZero(v.im) ? undefined : B.mag(v.im) > -60 ? false : undefined;
  return B.isZero(v.re) ? undefined : false;
}

// ---------------------------------------------------------------------------
// Traversal
// ---------------------------------------------------------------------------
const binders = new Set(['Integral', 'Sum', 'Product']);
function computeFree(e: Expr): ReadonlyMap<string, Sym> {
  if (e.kind === 'sym') return new Map([[e.key, e]]);
  const m = new Map<string, Sym>();
  if (e.kind === 'func') {
    if (binders.has(e.name)) {
      for (const [k, v] of e.args[0]!.free) m.set(k, v);
      for (const lim of e.args.slice(1)) {
        const v = lim.args[0]!;
        if (lim.args.length > 1) m.delete(v.key);
        for (const b of lim.args.slice(1)) for (const [k, s] of b.free) m.set(k, s);
      }
      return m;
    }
    if (e.name === 'Limit') { for (const [k, v] of e.args[0]!.free) if (k !== e.args[1]!.key) m.set(k, v); for (const [k, v] of e.args[2]!.free) m.set(k, v); return m; }
    if (e.name === 'Subs') { for (const [k, v] of e.args[0]!.free) if (k !== e.args[1]!.key) m.set(k, v); for (const [k, v] of e.args[2]!.free) m.set(k, v); return m; }
    if (e.name === 'CRootOf') return m;
    if (e.name === 'RootSum') { for (const a of [e.args[0]!, e.args[2]!]) for (const [k, v] of a.free) if (k !== e.args[1]!.key) m.set(k, v); return m; }
    if (e.name === 'ImageSet' || e.name === 'ConditionSet') { for (const a of e.args) for (const [k, v] of a.free) if (k !== e.args[0]!.key) m.set(k, v); return m; }
  }
  if (e.args.length === 1) return e.args[0]!.free;
  for (const a of e.args) for (const [k, v] of a.free) m.set(k, v);
  return m;
}
export const freeOf = (e: Expr, x: Expr): boolean => (x.kind === 'sym' ? !e.free.has(x.key) : !has(e, x));
export function has(e: Expr, o: Expr | string): boolean {
  if (typeof o === 'string') return (e.kind === 'func' && e.name === o) || e.args.some(a => has(a, o));
  return same(e, o) || e.args.some(a => has(a, o));
}
export function* preorder(e: Expr): Generator<Expr> { yield e; for (const a of e.args) yield* preorder(a); }
/** Rebuild a node with new arguments, re-running automatic evaluation. */
export function rebuild(e: Expr, args: Expr[]): Expr {
  switch (e.kind) {
    case 'add': return add(...args);
    case 'mul': return mul(...args);
    case 'pow': return pow(args[0]!, args[1]!);
    case 'func': return func(e.name, ...args);
    default: return e;
  }
}
export function mapArgs(e: Expr, f: (a: Expr) => Expr): Expr {
  if (!e.args.length) return e;
  let ch = false;
  const n = e.args.map(a => { const r = f(a); if (r !== a) ch = true; return r; });
  return ch ? rebuild(e, n) : e;
}
/** Bottom-up rewrite. */
export function transform(e: Expr, f: (e: Expr) => Expr): Expr { return f(mapArgs(e, a => transform(a, f))); }
/** Simultaneous exact structural replacement. */
export function xreplace(e: Expr, m: ReadonlyMap<string, Expr>): Expr {
  const h = m.get(e.key);
  return h ?? mapArgs(e, a => xreplace(a, m));
}

// ---------------------------------------------------------------------------
// Substitution
// ---------------------------------------------------------------------------
export function subsAll(e: Expr, pairs: [Expr, Expr][]): Expr {
  if (pairs.length <= 1) return pairs.length ? subs(e, ...pairs[0]!) : e;
  // simultaneous: route through dummies
  const ds = pairs.map(([o]) => dummy('s', o.kind === 'sym' ? o.assumptions : {}));
  pairs.forEach(([o], i) => { e = subs(e, o, ds[i]!); });
  pairs.forEach(([, n], i) => { e = subs(e, ds[i]!, n); });
  return e;
}
export function subs(e: Expr, old: Expr, nw: Expr): Expr {
  if (same(e, old)) return nw;
  if (old.kind === 'sym' && !e.free.has(old.key)) return e;
  switch (e.kind) {
    case 'pow': {
      const b = subs(e.base, old, nw), x = subs(e.exp, old, nw);
      if (old.kind === 'pow' && same(e.base, old.base)) {
        const r = div(e.exp, old.exp);
        if (isInt(r) || (r.kind === 'rat' && (isPos(e.base) || (old.base === E && isReal(old.exp))))) return pow(nw, r);
        if (old.base === E && e.exp.kind === 'add') {
          const hit: Expr[] = [], rest: Expr[] = [];
          for (const t of e.exp.args) { const q = div(t, old.exp); if (isInt(q)) hit.push(pow(nw, q)); else rest.push(t); }
          if (hit.length) return mul(...hit, pow(E, subs(add(...rest), old, nw)));
        }
      }
      if (isFunc(old, 'log') && e.base !== E && same(e.base, old.args[0]!)) return pow(E, mul(x, nw));
      return pow(b, x);
    }
    case 'mul':
      if (old.kind === 'mul') {
        const [oc, or] = coeffMul(old), fs = new Map(e.args.map(a => { const [b, x] = baseExp(a); return [b.key, [b, x] as [Expr, Expr]]; }));
        let n: bigint | undefined;
        for (const f of or.kind === 'mul' ? or.args : [or]) {
          const [b, x] = baseExp(f), h = fs.get(b.key), q = h && div(h[1], x);
          if (!q || !isRat(q)) { n = 0n; break; }
          const t = q.p / q.q;
          n = n === undefined ? t : (n > 0n) !== (t > 0n) ? 0n : babs(t) < babs(n) ? t : n;
        }
        if (n && (oc === one || oc.kind === 'rat')) return mul(subs(mul(e, pow(old, int(-n))), old, nw), pow(nw, int(n)));
      }
      break;
    case 'add':
      if (old.kind === 'add') {
        const terms = new Map(e.args.map(a => { const [c, t] = coeffMul(a); return [t.key, c]; }));
        for (const s of [1, -1]) if (old.args.every(a => { const [c, t] = coeffMul(a), h = terms.get(t.key); return h && ncmp(nmul(c, int(s)), h) === 0; })) return add(...sub(e, mul(int(s), old)).kind === 'add' ? [subs(sub(e, mul(int(s), old)), old, nw)] : [subs(sub(e, mul(int(s), old)), old, nw)], mul(int(s), nw));
      }
      break;
    case 'func':
      if (binders.has(e.name)) {
        const lims = e.args.slice(1), out: Expr[] = [];
        let bound = false;
        for (let i = lims.length - 1; i >= 0; i--) {
          const l = lims[i]!;
          out.unshift(bound ? l : tuple(l.args[0]!, ...l.args.slice(1).map(a => subs(a, old, nw))));
          if (same(l.args[0]!, old)) { if (l.args.length === 1 && !bound) out[0] = tuple(l.args[0]!, nw); bound = true; }
        }
        return new Func(e.name, [bound ? e.args[0]! : subs(e.args[0]!, old, nw), ...out]);
      }
      if ((e.name === 'Limit' || e.name === 'Subs') && same(e.args[1]!, old)) return new Func(e.name, [e.args[0]!, old, subs(e.args[2]!, old, nw), ...e.args.slice(3)]);
      if (e.name === 'Derivative') {
        if (same(e.args[1]!.args[0]!, old) && nw.kind !== 'sym') return new Func('Subs', [e, old, nw]);
        const vars: Expr[] = [];
        for (const v of e.args.slice(1)) for (let i = 0n; i < (v.args[1] as Rat).p; i++) vars.push(subs(v.args[0]!, old, nw));
        if (vars.every(v => v.kind === 'sym')) return diffN(subs(e.args[0]!, old, nw), vars);
        return new Func('Subs', [e, old, nw]);
      }
      if (e.name === 'Piecewise') return func('Piecewise', ...e.args.map(a => tuple(...a.args.map(b => subs(b, old, nw)))));
      break;
  }
  return mapArgs(e, a => subs(a, old, nw));
}

// ---------------------------------------------------------------------------
// Differentiation
// ---------------------------------------------------------------------------
/** diff(e, [x, 2, y]) style repeated derivative. */
export function diffN(e: Expr, vars: Expr[]): Expr {
  if (!vars.length) { const f = [...e.free.values()]; if (f.length !== 1) throw new TypeError('specify the differentiation variable'); vars = f; }
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i]!;
    if (v.kind !== 'sym' && !(v.kind === 'func')) throw new TypeError(`cannot differentiate with respect to ${v}`);
    const n = vars[i + 1];
    let k = 1n;
    if (n && isInt(n)) { k = n.p; i++; }
    for (; k > 0n; k--) e = diff(e, v);
  }
  return e;
}
export function diff(e: Expr, x: Expr): Expr {
  if (same(e, x)) return one;
  if (x.kind !== 'sym') { const d = dummy('f'); return subs(diff(subs(e, x, d), d), d, x); }
  if (!e.free.has(x.key)) return zero;
  switch (e.kind) {
    case 'add': return add(...e.args.map(a => diff(a, x)));
    case 'mul': return add(...e.args.map((a, i) => { const d = diff(a, x); return d === zero ? zero : mul(...e.args.slice(0, i), d, ...e.args.slice(i + 1)); }));
    case 'pow': {
      const { base: b, exp: n } = e, db = diff(b, x), dn = diff(n, x);
      if (dn === zero) return mul(n, pow(b, sub(n, one)), db);
      if (b === E) return mul(e, dn);
      return mul(e, add(mul(dn, func('log', b)), db === zero ? zero : div(mul(n, db), b)));
    }
    case 'func': return diffFunc(e, x);
    default: return zero;
  }
}
function diffFunc(e: Func, x: Sym): Expr {
  switch (e.name) {
    case 'Derivative': return derivative(e.args[0]!, [...e.args.slice(1).flatMap(t => Array<Expr>(Number((t.args[1] as Rat).p)).fill(t.args[0]!)), x]);
    case 'Integral': {
      const [f, lim, ...more] = e.args as [Expr, Expr, ...Expr[]];
      if (more.length) { const outer = more.pop()!; return diffFunc(new Func('Integral', [new Func('Integral', [f, lim, ...more]), outer]), x); }
      const [v, a, b] = lim.args as [Expr, Expr?, Expr?];
      if (!b) return same(v, x) ? (a ? mul(subs(f, v, a), diff(a, x)) : f) : new Func('Integral', [diff(f, x), lim]);
      const inner = f.free.has(x.key) && !same(v, x) ? new Func('Integral', [diff(f, x), lim]) : zero;
      return add(mul(subs(f, v, b), diff(b, x)), neg(mul(subs(f, v, a!), diff(a!, x))), inner);
    }
    case 'Sum': if (e.args.slice(1).every(l => l.args.slice(1).every(b => freeOf(b, x)))) return new Func('Sum', [diff(e.args[0]!, x), ...e.args.slice(1)]); break;
    case 'Piecewise': return func('Piecewise', ...e.args.map(p => tuple(diff(p.args[0]!, x), p.args[1]!)));
    case 'Tuple': case 'List': return new Func(e.name, e.args.map(a => diff(a, x)));
    case 'Subs': if (freeOf(e.args[0]!, x)) return mul(diff(e.args[2]!, x), func('Subs', diff(e.args[0]!, e.args[1]!), e.args[1]!, e.args[2]!)); break;
  }
  if (e.name === 'RootSum' && freeOf(e.args[0]!, x)) return func('RootSum', e.args[0]!, e.args[1]!, diff(e.args[2]!, x));
  if (structural.has(e.name)) return new Func('Derivative', [e, tuple(x, one)]);
  const d = defs.get(e.name), out: Expr[] = [];
  for (let i = 0; i < e.args.length; i++) {
    const a = e.args[i]!, da = diff(a, x);
    if (da === zero) continue;
    let p = d?.diff?.(e.args, i);
    if (!p) {
      if (a.kind === 'sym' && e.args.filter(b => b.free.has(x.key)).length === 1) p = derivative(e, [a]);
      else { const u = dummy(`xi_${i + 1}`); p = new Func('Subs', [derivative(new Func(e.name, e.args.map((b, j) => (j === i ? u : b))), [u]), u, a]); }
    }
    out.push(mul(p, da));
  }
  return add(...out);
}
/** Unevaluated derivative with canonical variable counts. */
export function derivative(f: Expr, vars: Expr[]): Expr {
  if (isFunc(f, 'Derivative')) { vars = [...f.args.slice(1).flatMap(t => Array<Expr>(Number((t.args[1] as Rat).p)).fill(t.args[0]!)), ...vars]; f = f.args[0]!; }
  const m = new Map<string, [Expr, number]>();
  for (const v of vars) { const h = m.get(v.key); if (h) h[1]++; else m.set(v.key, [v, 1]); }
  return new Func('Derivative', [f, ...[...m.values()].sort((a, b) => byKey(a[0], b[0])).map(([v, n]) => tuple(v, int(n)))]);
}

// ---------------------------------------------------------------------------
// Expansion
// ---------------------------------------------------------------------------
export interface ExpandHints {
  mul?: boolean; multinomial?: boolean; powerExp?: boolean; powerBase?: boolean; log?: boolean;
  trig?: boolean; complex?: boolean; func?: boolean;
  /** Ignore assumptions for log and power expansion (SymPy's force=True). */
  force?: boolean; deep?: boolean;
}
export const addTerms = (e: Expr): readonly Expr[] => (e.kind === 'add' ? e.args : [e]);
export const mulFactors = (e: Expr): readonly Expr[] => (e.kind === 'mul' ? e.args : [e]);
/** Distribute products over sums. */
export function distribute(fs: readonly Expr[]): Expr {
  const plain = fs.filter(f => f.kind !== 'add'), sums = fs.filter(f => f.kind === 'add');
  let acc: Expr[] = [mul(...plain)];
  for (const s of sums) {
    const m = new Map<string, [Num, Expr]>();
    for (const a of acc) for (const b of s.args) for (const t of addTerms(mul(a, b))) {
      const [c, r] = coeffMul(t), h = m.get(r.key);
      if (h) h[0] = nadd(h[0], c); else m.set(r.key, [c, r]);
    }
    acc = [...m.values()].filter(([c]) => c !== zero).map(([c, r]) => withCoeff(c, r));
  }
  return add(...acc);
}
function powAdd(b: Add, n: number): Expr {
  if (n === 1) return b;
  if (b.args.length === 2) {
    const [x, y] = b.args as [Expr, Expr], out: Expr[] = [];
    let c = 1n;
    for (let k = 0; k <= n; k++) { out.push(mul(int(c), pow(x, int(n - k)), pow(y, int(k)))); c = (c * BigInt(n - k)) / BigInt(k + 1); }
    return add(...out);
  }
  const h = powAdd(b, n >> 1), sq = distribute([h, h]);
  return n & 1 ? distribute([sq, b]) : sq;
}
export function expand(e: Expr, h: ExpandHints = {}): Expr {
  const o = { mul: true, multinomial: true, powerExp: true, powerBase: true, log: true, deep: true, ...h };
  const memo = new Map<string, Expr>();
  const go = (e: Expr): Expr => {
    if (!e.args.length) return e;
    const m = memo.get(e.key);
    if (m) return m;
    let r = o.deep && !(e.kind === 'func' && (e.name === 'O' || e.name === 'Derivative')) ? mapArgs(e, go) : e;
    r = step(r);
    memo.set(e.key, r);
    return r;
  };
  const step = (e: Expr): Expr => {
    if (e.kind === 'mul') {
      if (!o.mul) return e;
      if (!e.args.some(isAdd)) {
        // powers with a sum in the denominator: expand the denominator product
        const den = e.args.filter(a => isPow(a) && isInt(a.exp) && a.exp.p < 0n && a.base.kind === 'add');
        if (den.length < 2) return e;
        const rest = e.args.filter(a => !den.includes(a));
        return mul(...rest, inv(go(mul(...den.map(d => pow((d as Pow).base, rneg((d as Pow).exp as Rat)))))));
      }
      const num = e.args.filter(a => !(isPow(a) && isInt(a.exp) && a.exp.p < 0n && a.base.kind === 'add')), den = e.args.filter(a => !num.includes(a));
      const d = den.length ? step(mul(...den)) : one, r = distribute([...num, d]);
      return r.kind === 'add' && r.args.some(a => isMul(a) && a.args.some(isAdd)) ? add(...r.args.map(step)) : r;
    }
    if (e.kind === 'pow') {
      const { base: b, exp: x } = e;
      if (o.multinomial && b.kind === 'add' && x.kind === 'rat') {
        if (x.q === 1n && x.p > 0n && x.p < 2000n) return x.p === 1n ? b : go2(powAdd(b, Number(x.p)));
        if (x.q === 1n && x.p < -1n && x.p > -2000n) return inv(powAdd(b, Number(-x.p)));
        if (x.q !== 1n && x.p > x.q) { const w = rfloor(x); return distribute([...addTerms(powAdd(b, Number(w))).length ? [powAdd(b, Number(w))] : [], pow(b, radd(x, int(-w)))]); }
      }
      if (o.powerExp && x.kind === 'add') return mul(...x.args.map(t => pow(b, t)));
      if (o.powerBase && b.kind === 'mul') {
        const out: Expr[] = [], keep: Expr[] = [];
        for (const f of b.args) if (o.force || isNonneg(f)) out.push(pow(f, x)); else keep.push(f);
        if (out.length) return mul(...out, pow(mul(...keep), x));
      }
      return e;
    }
    if (e.kind === 'func') {
      if (o.log && e.name === 'log' && e.args.length === 1) return expandLog(e.args[0]!, o.force ?? false);
      if (o.trig) { const r = hooks.ops.expandTrigNode!(e); if (r !== e) return go(r); }
      if (o.func) { const r = hooks.ops.expandFuncNode!(e); if (r !== e) return go(r); }
    }
    return e;
  };
  const go2 = (r: Expr) => (r.kind === 'add' && r.args.some(a => isMul(a) && a.args.some(isAdd)) ? add(...r.args.map(step)) : r);
  let r = go(e);
  if (o.complex) { const [re, im] = hooks.ops.reIm!(r); r = add(re, mul(I, im)); }
  return r;
}
export function expandLog(a: Expr, force = false): Expr {
  const log = (x: Expr) => func('log', x);
  if (a.kind === 'rat' && a.p > 0n) return a.q === 1n ? log(a) : sub(log(int(a.p)), log(int(a.q)));
  if (a.kind === 'mul') {
    const out: Expr[] = [], keep: Expr[] = [];
    for (const f of a.args) if (force || isPos(f)) out.push(expandLog(f, force)); else keep.push(f);
    if (!out.length) return log(a);
    return add(...out, keep.length ? log(mul(...keep)) : zero);
  }
  if (a.kind === 'pow') {
    if (a.base === E && (isReal(a.exp) || force)) return a.exp;
    if (force || (isPos(a.base) && isReal(a.exp)) || (a.exp.kind === 'rat' && rcmp(a.exp, one) <= 0 && rcmp(a.exp, none) > 0)) return mul(a.exp, expandLog(a.base, force));
  }
  return log(a);
}

/** Split into numerator and denominator without combining sums. */
export function fraction(e: Expr): [Expr, Expr] {
  if (e.kind === 'rat') return [int(e.p), int(e.q)];
  const n: Expr[] = [], d: Expr[] = [];
  for (const f of mulFactors(e)) {
    if (f.kind === 'rat') { n.push(int(f.p)); d.push(int(f.q)); }
    else if (f.kind === 'pow') {
      const [c] = coeffMul(f.exp);
      if (nsgn(c) < 0 && f.exp.kind !== 'add') d.push(pow(f.base, neg(f.exp))); else n.push(f);
    } else n.push(f);
  }
  return [mul(...n), mul(...d)];
}
/** True if the leading coefficient reads as negative, used to normalise odd/even functions. */
export function couldExtractMinus(e: Expr): boolean {
  if (isNum(e)) return nsgn(e) < 0;
  if (e === noo) return true;
  if (e.kind === 'mul') return (e.args.filter(a => a.kind === 'add' && couldExtractMinus(a)).length + (isNum(e.args[0]!) && nsgn(e.args[0]) < 0 ? 1 : 0)) % 2 === 1;
  if (e.kind === 'add') {
    const n = e.args.filter(couldExtractMinus).length, k = e.args.length;
    if (n * 2 !== k) return n * 2 > k;
    // tie: decide on the first term by name
    const first = e.args.map(a => coeffMul(a)).sort((a, b) => byKey(a[1], b[1])).find(a => a[1] !== one);
    return !!first && nsgn(first[0]) < 0;
  }
  return false;
}
export { all as allAre, byKey };
hooks.ops.rebuild = rebuild;
hooks.ops.derivativeFromArgs = (a: Expr[]) => { const vs: Expr[] = []; for (const v of a.slice(1)) { if (isInt(v)) { const l = vs[vs.length - 1]!; for (let i = 1n; i < v.p; i++) vs.push(l); } else if (isFunc(v, 'Tuple')) for (let i = 0n; i < (v.args[1] as Rat).p; i++) vs.push(v.args[0]!); else vs.push(v); } return derivative(a[0]!, vs); };
