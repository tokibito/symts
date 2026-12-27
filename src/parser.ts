/**
 * Expression parser. Unlike SymPy's sympify/parse_expr it never evaluates code,
 * so untrusted input is safe to parse.
 */
import {
  Expr, type ExprLike, E, Func, I, True, add, constants, defs, div, float, func, hooks, int, mul, neg, noo, oo, pi, pow, rat, structural, symbol, type Sym, S, zoo, nan,
} from './core.ts';

export class ParseError extends SyntaxError {
  readonly position: number;
  constructor(msg: string, position: number) { super(`${msg} (at position ${position})`); this.position = position; }
}
type Tok = { t: 'num' | 'id' | 'op' | 'str' | 'end'; v: string; pos: number; gap: boolean };
const ops = ['**', '!!', '<=', '>=', '==', '!=', '<<', '>>', '&&', '||', '+', '-', '*', '/', '^', '!', '(', ')', '[', ']', '{', '}', ',', '<', '>', '=', '&', '|', '~', '.', ';', ':', '%'];
const unicode: Record<string, string> = { '×': '*', '·': '*', '⋅': '*', '÷': '/', '−': '-', '≤': '<=', '≥': '>=', '≠': '!=', 'π': ' pi ', '∞': ' oo ', '（': '(', '）': ')', '，': ',', '＋': '+', '＝': '=', '²': '**2', '³': '**3', '√': ' sqrt ' };
function tokenize(src: string): Tok[] {
  const s = src.replace(/[×·⋅÷−≤≥≠π∞（），＋＝²³√]/g, c => unicode[c]!), out: Tok[] = [];
  let i = 0, gap = false;
  while (i < s.length) {
    const c = s[i]!;
    if (/\s/.test(c)) { i++; gap = true; continue; }
    const rest = s.slice(i), push = (t: Tok['t'], v: string, n = v.length) => { out.push({ t, v, pos: i, gap }); i += n; gap = false; };
    let m: RegExpExecArray | null;
    if ((m = /^(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?(?![\w.]*__)/.exec(rest))) {
      // "2exp(x)" and "2e" are products, "2e5" is a float
      push('num', m[0]);
    } else if ((m = /^[\p{L}_][\p{L}\p{N}_]*/u.exec(rest))) push('id', m[0]);
    else if ((m = /^'([^']*)'|^"([^"]*)"/.exec(rest))) push('str', m[1] ?? m[2]!, m[0].length);
    else {
      const o = ops.find(o => rest.startsWith(o));
      if (!o) throw new ParseError(`unexpected character ${JSON.stringify(c)}`, i);
      push('op', o);
    }
  }
  out.push({ t: 'end', v: '', pos: s.length, gap });
  return out;
}

export interface ParseOptions {
  /** Names to use for symbols, values or functions. */
  locals?: Record<string, unknown>;
  /** Read decimals as exact rationals instead of floats. */
  rational?: boolean;
  /** Allow products such as `2x` or `(a+b)(a-b)` (default true). */
  implicit?: boolean;
  /** Commands callable by name; used by `evaluate`. */
  commands?: Record<string, (args: any[], kw: Record<string, any>) => any>;
}
/** Value produced while parsing: expressions, arrays, strings or command results. */
type Val = any;
const isE = (v: Val): v is Expr => v instanceof Expr;
const aliases: Record<string, string> = { arcsin: 'asin', arccos: 'acos', arctan: 'atan', arcsinh: 'asinh', arccosh: 'acosh', arctanh: 'atanh', abs: 'Abs', max: 'Max', min: 'Min', ceil: 'ceiling', sgn: 'sign', W: 'LambertW', psi: 'polygamma', rf: 'RisingFactorial', ff: 'FallingFactorial', mod: 'Mod' };
const simple: Record<string, (...a: Expr[]) => Expr> = {
  sqrt: x => pow(x, rat(1, 2)), cbrt: x => pow(x, rat(1, 3)), root: (x, n) => pow(x, div(int(1), n!)), exp: x => pow(E, x), ln: x => func('log', x),
  Rational: (p, q) => div(typeof p === 'string' ? S(p) : p, q ?? int(1)), Integer: x => x, Float: (x, d) => x.evalf(d ? Number((d as any).p) : 15), S: x => x, sympify: x => x, log10: x => func('log', x, 10), log2: x => func('log', x, 2),
  Pow: (a, b) => pow(a, b!), Add: (...a) => add(...a), Mul: (...a) => mul(...a),
};

class Parser {
  i = 0;
  readonly toks: Tok[];
  readonly o: ParseOptions;
  constructor(toks: Tok[], o: ParseOptions) { this.toks = toks; this.o = o; }
  get tok() { return this.toks[this.i]!; }
  command(n: string) { const c = this.o.commands; return c && Object.hasOwn(c, n) ? c[n] : undefined; }
  is(v: string) { return this.tok.t === 'op' && this.tok.v === v; }
  eat(v: string): boolean { if (this.is(v)) { this.i++; return true; } return false; }
  expect(v: string) { if (!this.eat(v)) throw new ParseError(this.tok.t === 'end' ? `expected '${v}' but the input ended` : `expected '${v}' but found '${this.tok.v}'`, this.tok.pos); }
  bin(a: Val, b: Val, f: (a: Expr, b: Expr) => Expr, m: string): Val {
    if (isE(a) && isE(b)) return f(a, b);
    for (const [x, y, r] of [[a, b, false], [b, a, true]] as const) if (x && typeof x[m] === 'function' && !Array.isArray(x)) return r && m === 'sub' ? x.neg().add(y) : r && m === 'mul' ? (x.rmul ? x.rmul(y) : x.mul(y)) : x[m](y);
    throw new ParseError('operator applied to incompatible values', this.tok.pos);
  }
  expr(): Val {
    let a = this.and();
    while (this.is('|') || this.is('||') || (this.tok.t === 'id' && this.tok.v === 'or')) { this.i++; a = func('Or', a, this.and()); }
    return a;
  }
  and(): Val {
    let a = this.not();
    while (this.is('&') || this.is('&&') || (this.tok.t === 'id' && this.tok.v === 'and')) { this.i++; a = func('And', a, this.not()); }
    return a;
  }
  not(): Val { if (this.eat('~') || (this.tok.t === 'id' && this.tok.v === 'not' && ++this.i)) return func('Not', this.not()); return this.rel(); }
  rel(): Val {
    const names: Record<string, string> = { '<': 'Lt', '<=': 'Le', '>': 'Gt', '>=': 'Ge', '==': 'Eq', '=': 'Eq', '!=': 'Ne' };
    let a = this.sum(), out: Expr | undefined;
    while (this.tok.t === 'op' && names[this.tok.v]) {
      const n = names[this.tok.v]!; this.i++;
      const b = this.sum(), r = func(n, a, b);
      out = out ? func('And', out, r) : r; a = b;
    }
    return out ?? a;
  }
  sum(): Val {
    let a = this.product();
    for (;;) {
      if (this.eat('+')) a = this.bin(a, this.product(), (x, y) => add(x, y), 'add');
      else if (this.eat('-')) a = this.bin(a, this.product(), (x, y) => add(x, neg(y)), 'sub');
      else return a;
    }
  }
  startsAtom(): boolean {
    const t = this.tok, k = this.toks[this.i - 1]!;
    if (this.o.implicit === false) return false;
    if (t.t === 'id') return !['and', 'or', 'not', 'in', 'if', 'else', 'for'].includes(t.v) && (k.t === 'num' || t.gap || k.v === ')' || k.v === '!');
    if (t.t === 'num') return k.v === ')' || (k.t === 'id' && t.gap);
    return t.v === '(' && t.t === 'op';
  }
  product(): Val {
    let a = this.unary();
    for (;;) {
      if (this.eat('*')) a = this.bin(a, this.unary(), (x, y) => mul(x, y), 'mul');
      else if (this.eat('/')) a = this.bin(a, this.unary(), (x, y) => div(x, y), 'div');
      else if (this.eat('%')) a = this.bin(a, this.unary(), (x, y) => func('Mod', x, y), 'mod');
      else if (this.startsAtom()) a = this.bin(a, this.power(), (x, y) => mul(x, y), 'mul');
      else return a;
    }
  }
  unary(): Val {
    if (this.eat('-')) { const v = this.unary(); return isE(v) ? neg(v) : v.neg(); }
    if (this.eat('+')) return this.unary();
    return this.power();
  }
  power(): Val {
    const b = this.postfix();
    if (this.eat('**') || this.eat('^')) return this.bin(b, this.unary(), pow, 'pow');
    return b;
  }
  postfix(): Val {
    let a = this.atom();
    for (;;) {
      if (this.is('!!')) { this.i++; a = func('factorial2', a); }
      else if (this.is('!')) { this.i++; a = func('factorial', a); }
      else if (this.is('.') && this.toks[this.i + 1]!.t === 'id') {
        const name = this.toks[this.i + 1]!; this.i += 2;
        const cmd = this.command(name.v);
        if (!cmd) throw new ParseError(`unknown method .${name.v}`, name.pos);
        if (this.eat('(')) { const [args, kw] = this.args(')'); a = cmd([a, ...args], kw); } else a = cmd([a], {});
      } else if (this.is('[') && !this.tok.gap && Array.isArray(a)) { this.i++; const k = this.expr(); this.expect(']'); a = a[Number(k.p)]; if (a === undefined) throw new ParseError('index out of range', this.tok.pos); }
      else return a;
    }
  }
  args(close: string): [Val[], Record<string, Val>] {
    const a: Val[] = [], kw: Record<string, Val> = {};
    while (!this.is(close)) {
      const n = this.toks[this.i + 1]!;
      if (this.o.commands && this.tok.t === 'id' && n.t === 'op' && n.v === '=' ) { const k = this.tok.v; this.i += 2; kw[k] = this.expr(); }
      else a.push(this.expr());
      if (!this.eat(',')) break;
    }
    this.expect(close);
    return [a, kw];
  }
  atom(): Val {
    const t = this.tok;
    this.i++;
    if (t.t === 'num') {
      if (/^\d+$/.test(t.v)) return int(BigInt(t.v));
      if (this.o.rational) return decimalToRat(t.v);
      return float(t.v);
    }
    if (t.t === 'str') { if (this.o.commands) return t.v; throw new ParseError('unexpected string literal', t.pos); }
    if (t.t === 'op') {
      if (t.v === '(') {
        const [a] = this.group(')');
        return a;
      }
      if (t.v === '[') { const [a] = this.args(']'); return this.o.commands ? a : new Func('List', a.map(v => S(v))); }
      if (t.v === '{') { const [a] = this.args('}'); return this.o.commands?.FiniteSet ? this.o.commands.FiniteSet(a, {}) : new Func('FiniteSet', a.map(v => S(v))); }
    }
    if (t.t === 'id') return this.name(t);
    throw new ParseError(t.t === 'end' ? 'unexpected end of input' : `unexpected '${t.v}'`, t.pos);
  }
  group(close: string): [Val] {
    if (this.eat(close)) return [this.o.commands ? [] : new Func('Tuple', [])];
    const first = this.expr();
    if (this.eat(close)) return [first];
    const items = [first];
    while (this.eat(',')) { if (this.is(close)) break; items.push(this.expr()); }
    this.expect(close);
    return [this.o.commands ? items : new Func('Tuple', items.map(v => S(v)))];
  }
  name(t: Tok): Val {
    const n = t.v, loc = this.o.locals, own = loc && Object.hasOwn(loc, n) ? loc[n] : undefined;
    const call = this.is('(') && !(own !== undefined && typeof own !== 'function');
    if (!call) {
      if (own !== undefined) return typeof own === 'function' ? own : isE(own) || typeof own === 'object' ? own : S(own as ExprLike);
      if (n === 'true') return True;
      const k = constants.get(n);
      if (k) return k;
      if (n === 'e' ) return symbol('e');
      if (n === 'sqrt' && this.tok.t !== 'end') return simple.sqrt!(this.postfix()); // √2
      return symbol(n);
    }
    // a constant or a one-letter coordinate followed by "(" is a product: pi(x+1)
    if (constants.has(n) && typeof own !== 'function') return constants.get(n)!;
    this.expect('(');
    const [args, kw] = this.args(')');
    if (typeof own === 'function') return own(...args);
    const cmd = this.command(n);
    if (cmd) return cmd(args, kw);
    const bad = args.find(a => !isE(a));
    if (bad !== undefined) args.forEach((a, i) => { if (Array.isArray(a)) args[i] = new Func('Tuple', a.map(x => S(x))); });
    if (args.some(a => !isE(a))) throw new ParseError(`invalid argument for ${n}`, t.pos);
    if (Object.hasOwn(simple, n)) { if (!args.length) throw new ParseError(`${n} needs an argument`, t.pos); return simple[n]!(...args); }
    if (n === 'Function' || n === 'Symbol') return args[0];
    const f = Object.hasOwn(aliases, n) ? aliases[n]! : n;
    if (n === 'psi' && args.length === 1) return func('polygamma', 0, args[0]);
    if (structural.has(f) && !['Eq', 'Ne', 'Lt', 'Le', 'Gt', 'Ge', 'And', 'Or', 'Not', 'Piecewise', 'Tuple', 'AccumBounds', 'FiniteSet'].includes(f)) {
      const fix = f === 'Integral' || f === 'Sum' || f === 'Product' ? args.map((a, i) => (i && a.kind === 'sym' ? new Func('Tuple', [a]) : a)) : f === 'Derivative' ? undefined : f === 'Interval' ? [args[0], args[1], args[2] ?? constants.get('False'), args[3] ?? constants.get('False')] : args;
      if (!fix) return hooks.ops.derivativeFromArgs!(args);
      return new Func(f, fix);
    }
    return func(f, ...args);
  }
}
export function decimalToRat(s: string): Expr {
  const m = /^(\d*)\.?(\d*)(?:[eE]([+-]?\d+))?$/.exec(s)!, k = Number(m[3] ?? 0) - m[2]!.length, n = BigInt((m[1] ?? '') + (m[2] ?? '') || '0');
  return k >= 0 ? int(n * 10n ** BigInt(k)) : rat(n, 10n ** BigInt(-k));
}
/** Parse any value (used by the command evaluator). */
export function parseValue(src: string, o: ParseOptions = {}): any {
  const p = new Parser(tokenize(src), o);
  if (p.toks.length === 1) throw new ParseError('empty expression', 0);
  const items = [p.expr()];
  while (p.eat(',')) items.push(p.expr());
  if (p.tok.t !== 'end') throw new ParseError(p.is(')') ? "unmatched ')'" : `unexpected '${p.tok.v}'`, p.tok.pos);
  return items.length === 1 ? items[0] : o.commands ? items : new Func('Tuple', items);
}
/** Parse a mathematical expression written in SymPy or calculator notation. */
export function parse(src: string, o: ParseOptions = {}): Expr {
  const v = parseValue(src, { ...o, commands: undefined });
  if (!isE(v)) throw new ParseError('not an expression', 0);
  return v;
}
export const sympify = (x: ExprLike): Expr => S(x);
hooks.parse = s => parse(s);
export { I, pi, oo, noo, zoo, nan, type Sym };
