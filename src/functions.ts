/** Elementary and special functions: automatic evaluation, derivatives, numerics and assumptions. */
import * as B from './bigfloat.ts';
import type { BC } from './bigfloat.ts';
import {
  type Expr, type ExprLike, type NamedFunc, dict, type FuncDef, type Prop, type Rat, type Tri, S, Func, Catalan, E, EulerGamma, False, Flt, I, True, add, addTerms, babs, baseExp, bmod, bool, byKey, coeffMul,
  compareNum, couldExtractMinus, defs, diff, digitsToBits, div, exp, func, gaussian, half, iPiCoeff, int, inv, is, isAdd, isFunc, isInfinite, isInt, isMul, isNeg, isNonneg, isNum, isNumeric, isPos, isPow, isRat, isReal, isSym,
  mul, mulFactors, nan, neg, ncmp, nmul, none, noo, nsgn, one, oo, pi, pow, radd, rat, rcmp, rfloor, rmul, rneg, same, sqrt, sub, subs, tuple, two, zero, zoo, hooks, has, transform, expand, Const, Mul,
} from './core.ts';
import { evalfC } from './evalf.ts';

const def = (name: string, d: FuncDef) => { defs.set(name, d); };
const f1 = (name: string) => (x: ExprLike): Expr => func(name, x);
const f2 = (name: string) => (x: ExprLike, y: ExprLike): Expr => func(name, x, y);
const sq = (x: Expr) => pow(x, two);
const isFlt = (e: Expr) => e.kind === 'float' || ((isAdd(e) || isMul(e)) && !e.free.size && e.args.some(a => a.kind === 'float' || (isMul(a) && a.args.some(b => b.kind === 'float'))) && isNumeric(e));
const digitsIn = (e: Expr): number => (e.kind === 'float' ? e.digits : e.args.length ? Math.min(...e.args.map(digitsIn)) : Infinity);
/** Evaluate numerically as soon as an argument is a float. */
function floatEval(name: string, a: readonly Expr[]): Expr | undefined {
  if (!a.some(isFlt) || !a.every(x => isNumeric(x))) return undefined;
  const d = Math.min(...a.map(digitsIn)), v = evalfC(new Func(name, a), digitsToBits(d));
  if (!v) return undefined;
  const re = new Flt(v.re, d);
  return B.isZero(v.im) ? re : add(B.isZero(v.re) ? zero : re, mul(new Flt(v.im, d), I));
}
const num1 = (f: (z: BC, p: number) => BC) => (a: BC[], p: number) => f(a[0]!, p);
const chain = (g: (x: Expr) => Expr) => (a: readonly Expr[], _i: number) => g(a[0]!);
const realFn = (extra?: (x: Expr, p: Prop) => Tri) => (a: readonly Expr[], p: Prop): Tri => {
  const r = extra?.(a[0]!, p);
  if (r !== undefined) return r;
  return p === 'real' && a.every(isReal) ? true : p === 'finite' && a.every(isReal) ? true : undefined;
};
/** Split `x + k*pi/2` into the remainder and integer k. */
function piShift(x: Expr): [Expr, bigint] | undefined {
  if (!isAdd(x)) return undefined;
  for (const t of x.args) {
    const r = piCoeff(t);
    if (r) { const k = rfloor(rmul(r, two)); if (k !== 0n && (r.q <= 2n)) return [sub(x, mul(rat(k, 2n), pi)), k]; }
  }
  return undefined;
}
const piCoeff = (t: Expr): Rat | undefined => {
  if (t === pi) return one;
  return isMul(t) && t.args.length === 2 && isRat(t.args[0]!) && t.args[1] === pi ? t.args[0] : undefined;
};
const iCoeff = (x: Expr): Expr | undefined => {
  if (x === I) return one;
  return isMul(x) && x.args.includes(I) ? div(x, I) : undefined;
};

// ---- trigonometric tables -------------------------------------------------------
const R = (p: number, q = 1) => rat(p, q), s2 = sqrt(2), s3 = sqrt(3), s5 = sqrt(5), s6 = sqrt(6);
const cosTab = new Map<string, Expr>([
  ['0', one], ['1/2', zero], ['1/3', half], ['1/4', div(s2, two)], ['1/6', div(s3, two)],
  ['1/5', add(R(1, 4), div(s5, R(4)))], ['2/5', add(R(-1, 4), div(s5, R(4)))],
  ['1/12', div(add(s2, s6), R(4))], ['5/12', div(sub(s6, s2), R(4))],
  ['1/8', sqrt(add(half, div(s2, R(4))))], ['3/8', sqrt(sub(half, div(s2, R(4))))],
  ['1/10', sqrt(div(add(R(5), s5), R(8)))], ['3/10', sqrt(div(sub(R(5), s5), R(8)))],
].map(([k, v]) => [k as string, expand(v as Expr)]));
const tanTab = new Map<string, Expr>([
  ['0', zero], ['1/4', one], ['1/6', div(s3, R(3))], ['1/3', s3], ['1/8', sub(s2, one)], ['3/8', add(s2, one)], ['1/12', sub(two, s3)], ['5/12', add(two, s3)],
  ['1/5', sqrt(sub(R(5), mul(two, s5)))], ['2/5', sqrt(add(R(5), mul(two, s5)))], ['1/10', sqrt(sub(one, div(mul(two, s5), R(5))))], ['3/10', sqrt(add(one, div(mul(two, s5), R(5))))],
]);
function cosPi(r: Rat): Expr {
  let m = rat(bmod(r.p, 2n * r.q), r.q), s = false;
  if (rcmp(m, one) > 0) m = rat(2n * m.q - m.p, m.q);
  if (rcmp(m, half) > 0) { m = rat(m.q - m.p, m.q); s = true; }
  // express small angles as sines like SymPy does: cos(3pi/7) stays a cosine
  const v = cosTab.get(m.key) ?? new Func('cos', [mul(m, pi)]);
  return s ? neg(v) : v;
}
function sinPi(r: Rat): Expr {
  let m = rat(bmod(r.p, 2n * r.q), r.q), s = false;
  if (rcmp(m, one) >= 0) { m = radd(m, none); s = true; }
  if (rcmp(m, half) > 0) m = rat(m.q - m.p, m.q);
  const v = cosTab.get(radd(half, rneg(m)).key) ?? new Func('sin', [mul(m, pi)]);
  return s ? neg(v) : v;
}
function tanPi(r: Rat): Expr {
  let m = rat(bmod(r.p, r.q), r.q), s = false;
  if (m.key === '1/2') return zoo;
  if (rcmp(m, half) > 0) { m = rat(m.q - m.p, m.q); s = true; }
  const v = tanTab.get(m.key) ?? new Func('tan', [mul(m, pi)]);
  return s ? neg(v) : v;
}
const algTrig = (x: Expr) => div(one, sqrt(add(one, sq(x))));
/** sin/cos of inverse functions. */
const sinOf: Record<string, (x: Expr) => Expr> = dict<(x: Expr) => Expr>({
  asin: x => x, acos: x => sqrt(sub(one, sq(x))), atan: x => mul(x, algTrig(x)), acot: x => div(one, mul(x, sqrt(add(one, inv(sq(x)))))), acsc: x => inv(x), asec: x => sqrt(sub(one, inv(sq(x)))),
});
const cosOf: Record<string, (x: Expr) => Expr> = dict<(x: Expr) => Expr>({
  acos: x => x, asin: x => sqrt(sub(one, sq(x))), atan: algTrig, acot: x => inv(sqrt(add(one, inv(sq(x))))), asec: x => inv(x), acsc: x => sqrt(sub(one, inv(sq(x)))),
});
const osc = () => func('AccumBounds', none, one);

function trigDef(name: string, o: {
  pi: (r: Rat) => Expr; odd: boolean; imag: (y: Expr) => Expr; shift: (y: Expr, k: bigint) => Expr;
  inverse: (n: string, y: Expr) => Expr | undefined; d: (x: Expr) => Expr; ev: (z: BC, p: number) => BC; inf: () => Expr; real?: (x: Expr, p: Prop) => Tri;
}) {
  def(name, {
    nargs: [1],
    eval: ([x]) => {
      x = x!;
      if (x === zero) return o.pi(zero);
      if (x === oo || x === noo) return o.inf();
      if (x === zoo) return nan;
      const r = piCoeff(x);
      if (r) { const v = o.pi(r); return v; }
      if (x.free.size && (name === 'sin' || name === 'cos' || name === 'tan')) {
        const q = div(x, pi); // integer multiples of pi
        if (is(q, 'integer')) return name === 'cos' ? (is(q, 'even') ? one : is(q, 'odd') ? none : pow(none, q)) : zero;
      }
      if (couldExtractMinus(x)) { const v = func(name, neg(x)); return o.odd ? neg(v) : v; }
      const y = iCoeff(x);
      if (y) return o.imag(y);
      const s = piShift(x);
      if (s) return o.shift(s[0], s[1]);
      if (x.kind === 'func' && x.args.length === 1) { const v = o.inverse(x.name, x.args[0]!); if (v) return v; }
      if (isFunc(x, 'atan2')) { const [b, a] = x.args as [Expr, Expr], h = sqrt(add(sq(a), sq(b))); if (name === 'sin') return div(b, h); if (name === 'cos') return div(a, h); if (name === 'tan') return div(b, a); }
      return floatEval(name, [x]);
    },
    diff: chain(o.d), evalf: num1(o.ev), is: realFn(o.real),
  });
}
const kmod4 = (k: bigint) => Number(bmod(k, 4n));
export const sin = f1('sin'), cos = f1('cos'), tan = f1('tan'), cot = f1('cot'), sec = f1('sec'), csc = f1('csc');
export const asin = f1('asin'), acos = f1('acos'), atan = f1('atan'), acot = f1('acot'), asec = f1('asec'), acsc = f1('acsc'), atan2 = f2('atan2');
export const sinh = f1('sinh'), cosh = f1('cosh'), tanh = f1('tanh'), coth = f1('coth'), sech = f1('sech'), csch = f1('csch');
export const asinh = f1('asinh'), acosh = f1('acosh'), atanh = f1('atanh'), acoth = f1('acoth');
export const log = (x: ExprLike, b?: ExprLike): Expr => (b === undefined ? func('log', x) : func('log', x, b));
export const ln = log;

trigDef('sin', { pi: sinPi, odd: true, imag: y => mul(I, sinh(y)), shift: (y, k) => [sin(y), cos(y), neg(sin(y)), neg(cos(y))][kmod4(k)]!, inverse: (n, y) => sinOf[n]?.(y), d: cos, ev: (z, p) => B.csincos(z, p)[0], inf: osc, real: (x, p) => (p === 'finite' && is(x, 'finite') ? true : undefined) });
trigDef('cos', { pi: cosPi, odd: false, imag: cosh, shift: (y, k) => [cos(y), neg(sin(y)), neg(cos(y)), sin(y)][kmod4(k)]!, inverse: (n, y) => cosOf[n]?.(y), d: x => neg(sin(x)), ev: (z, p) => B.csincos(z, p)[1], inf: osc, real: (x, p) => (p === 'finite' && is(x, 'finite') ? true : undefined) });
const ratio = (n: Expr, d: Expr) => div(n, d), allR = () => func('AccumBounds', noo, oo);
trigDef('tan', { pi: tanPi, odd: true, imag: y => mul(I, tanh(y)), shift: (y, k) => (k & 1n ? neg(cot(y)) : tan(y)), inverse: (n, y) => (n === 'atan' ? y : sinOf[n] && ratio(sinOf[n]!(y), cosOf[n]!(y))), d: x => add(one, sq(tan(x))), ev: (z, p) => { const [s, c] = B.csincos(z, p + 10); return B.cdiv(s, c, p); }, inf: allR });
trigDef('cot', { pi: r => { const t = tanPi(r); return t === zoo ? zero : t === zero ? zoo : isFunc(t, 'tan') ? new Func('cot', t.args) : isMul(t) && t.args.some(a => isFunc(a, 'tan')) ? neg(new Func('cot', (t.args.find(a => isFunc(a, 'tan')) as Func).args)) : hooks.ops.radsimp ? hooks.ops.radsimp(inv(t)) : inv(t); }, odd: true, imag: y => neg(mul(I, coth(y))), shift: (y, k) => (k & 1n ? neg(tan(y)) : cot(y)), inverse: (n, y) => (n === 'acot' ? y : sinOf[n] && ratio(cosOf[n]!(y), sinOf[n]!(y))), d: x => sub(none, sq(cot(x))), ev: (z, p) => { const [s, c] = B.csincos(z, p + 10); return B.cdiv(c, s, p); }, inf: allR });
const recip = (name: string, base: 'sin' | 'cos') => (r: Rat) => { const v = (base === 'sin' ? sinPi : cosPi)(r); if (v === zero) return zoo; const t = transform(v, a => (isFunc(a, base) ? new Func(name, a.args) : a)); return has(v, base) ? t : hooks.ops.radsimp ? hooks.ops.radsimp(inv(v)) : inv(v); };
trigDef('sec', { pi: recip('sec', 'cos'), odd: false, imag: sech, shift: (y, k) => [sec(y), neg(csc(y)), neg(sec(y)), csc(y)][kmod4(k)]!, inverse: (n, y) => cosOf[n] && inv(cosOf[n]!(y)), d: x => mul(tan(x), sec(x)), ev: (z, p) => B.cdiv(B.C1, B.csincos(z, p + 10)[1], p), inf: allR });
trigDef('csc', { pi: recip('csc', 'sin'), odd: true, imag: y => neg(mul(I, csch(y))), shift: (y, k) => [csc(y), sec(y), neg(csc(y)), neg(sec(y))][kmod4(k)]!, inverse: (n, y) => sinOf[n] && inv(sinOf[n]!(y)), d: x => neg(mul(cot(x), csc(x))), ev: (z, p) => B.cdiv(B.C1, B.csincos(z, p + 10)[0], p), inf: allR });

// ---- inverse trigonometric --------------------------------------------------------
const inverseSin = new Map<string, Rat>(), inverseTan = new Map<string, Rat>();
for (const [k, v] of cosTab) { const [p, q] = k.split('/'), r = radd(half, rneg(rat(BigInt(p!), BigInt(q ?? 1)))); inverseSin.set(v.key, r); if (v !== zero) inverseSin.set(expand(neg(v)).key, rneg(r)); }
for (const [k, v] of tanTab) { const [p, q] = k.split('/'), r = rat(BigInt(p!), BigInt(q ?? 1)); inverseTan.set(v.key, r); if (v !== zero) inverseTan.set(expand(neg(v)).key, rneg(r)); }
// denominators rationalised differently
inverseTan.set(inv(s3).key, R(1, 6));
/** Reduce a numeric real angle y into (-pi/2, pi/2] + m*pi; returns [y - m*pi, m]. */
function reduceAngle(y: Expr): [Expr, bigint] | undefined {
  if (!isNumeric(y) || !isReal(y)) return undefined;
  const v = evalfC(div(y, pi), 60);
  if (!v) return undefined;
  const m = B.nint(v.re);
  return [sub(y, mul(int(m), pi)), m];
}
def('asin', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    const t = inverseSin.get(x.key);
    if (t) return mul(t, pi);
    if (x === oo) return neg(mul(oo, I));
    if (x === noo) return mul(oo, I);
    if (x === zoo) return zoo;
    if (couldExtractMinus(x)) return neg(asin(neg(x)));
    const y = iCoeff(x);
    if (y) return mul(I, asinh(y));
    if (isFunc(x, 'sin')) { const r = reduceAngle(x.args[0]!); if (r) return r[1] & 1n ? neg(r[0]) : r[0]; }
    if (isFunc(x, 'cos')) { const r = reduceAngle(x.args[0]!); if (r) return sub(div(pi, two), acos(x)); }
    return floatEval('asin', [x]);
  },
  diff: chain(x => inv(sqrt(sub(one, sq(x))))), evalf: num1(B.casin),
  is: ([x], p) => (p === 'real' ? unitRange(x!) : (p === 'positive' || p === 'negative' || p === 'zero') && unitRange(x!) ? is(x!, p) : undefined),
});
const unitRange = (x: Expr): Tri => { if (!isReal(x)) return undefined; const a = compareNum(x, one), b = compareNum(x, none); return a === undefined || b === undefined ? undefined : a <= 0 && b >= 0; };
def('acos', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    const t = inverseSin.get(x.key);
    if (t) return mul(radd(half, rneg(t)), pi);
    if (x === oo) return mul(oo, I);
    if (x === noo) return neg(mul(oo, I));
    if (x === zoo) return zoo;
    if (isNum(x) && nsgn(x) < 0 || (isNumeric(x) && couldExtractMinus(x))) return sub(pi, acos(neg(x)));
    if (isFunc(x, 'cos')) { const r = reduceAngle(x.args[0]!); if (r) { const s = isNeg(r[0]) ? neg(r[0]) : r[0]; return r[1] & 1n ? sub(pi, s) : s; } }
    return floatEval('acos', [x]);
  },
  diff: chain(x => neg(inv(sqrt(sub(one, sq(x)))))), evalf: num1(B.cacos),
  is: ([x], p) => (p === 'real' ? unitRange(x!) : p === 'nonnegative' && unitRange(x!) ? true : undefined),
});
def('atan', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    const t = inverseTan.get(x.key);
    if (t) return mul(t, pi);
    if (x === oo) return div(pi, two);
    if (x === noo) return div(pi, R(-2));
    if (x === zoo) return func('AccumBounds', div(pi, R(-2)), div(pi, two));
    if (couldExtractMinus(x)) return neg(atan(neg(x)));
    const y = iCoeff(x);
    if (y) return mul(I, atanh(y));
    if (isFunc(x, 'tan')) { const r = reduceAngle(x.args[0]!); if (r) return r[0]; }
    return floatEval('atan', [x]);
  },
  diff: chain(x => inv(add(one, sq(x)))), evalf: num1(B.catan),
  is: ([x], p) => (isReal(x!) && (p === 'real' || p === 'finite') ? true : p === 'positive' || p === 'negative' || p === 'zero' || p === 'nonnegative' ? (isReal(x!) ? is(x!, p) : undefined) : undefined),
});
def('acot', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (x === zero) return div(pi, two);
    if (isInfinite(x)) return zero;
    const t = inverseTan.get(x.key);
    if (t) return isNeg(t) ? mul(radd(rneg(half), rneg(t)), pi) : mul(radd(half, rneg(t)), pi);
    if (couldExtractMinus(x)) return neg(acot(neg(x)));
    return floatEval('acot', [x]);
  },
  diff: chain(x => neg(inv(add(one, sq(x))))), evalf: num1((z, p) => (B.cisZero(z) ? B.C(B.ldexp(B.pi(p), -1)) : B.catan(B.cdiv(B.C1, z, p + 10), p))), is: realFn(),
});
for (const [n, m, s] of [['asec', 'acos', 1], ['acsc', 'asin', -1]] as const) def(n, {
  nargs: [1],
  eval: ([x]) => { x = x!; if (x === zero) return zoo; if (isInfinite(x)) return m === 'acos' ? div(pi, two) : zero; if (isNumeric(x)) { const v = func(m, hooks.ops.radsimp ? hooks.ops.radsimp(inv(x)) : inv(x)); if (!has(v, m)) return v; } return floatEval(n, [x]); },
  diff: chain(x => mul(int(s), inv(mul(sq(x), sqrt(sub(one, inv(sq(x)))))))),
  evalf: num1((z, p) => (m === 'acos' ? B.cacos : B.casin)(B.cdiv(B.C1, z, p + 10), p)),
});
def('atan2', {
  nargs: [2],
  eval: ([y, x]) => {
    y = y!; x = x!;
    if (y === zero) return isPos(x) ? zero : isNeg(x) ? pi : x === zero ? nan : undefined;
    if (x === zero) return isPos(y) ? div(pi, two) : isNeg(y) ? div(pi, R(-2)) : undefined;
    if (isPos(x) && isReal(y)) return atan(div(y, x));
    if (isNeg(x) && isPos(y)) return add(atan(div(y, x)), pi);
    if (isNeg(x) && isNeg(y)) return sub(atan(div(y, x)), pi);
    return floatEval('atan2', [y, x]);
  },
  diff: ([y, x], i) => div(i === 0 ? x! : neg(y!), add(sq(x!), sq(y!))),
  evalf: ([y, x], p) => (B.creal(x!) && B.creal(y!) ? B.C(B.atan2(y!.re, x!.re, p)) : undefined), is: realFn(),
});

// ---- hyperbolic -----------------------------------------------------------------------
function hypDef(name: string, o: { at0: Expr; odd: boolean; inf: Expr; imag: (y: Expr) => Expr; inverse?: string; d: (x: Expr) => Expr; ev: (z: BC, p: number) => BC; is?: (x: Expr, p: Prop) => Tri; more?: Record<string, (y: Expr) => Expr> }) {
  def(name, {
    nargs: [1],
    eval: ([x]) => {
      x = x!;
      if (x === zero) return o.at0;
      if (x === oo) return o.inf;
      if (x === noo) return o.odd ? neg(o.inf) : o.inf;
      if (x === zoo) return nan;
      if (couldExtractMinus(x)) { const v = func(name, neg(x)); return o.odd ? neg(v) : v; }
      const y = iCoeff(x);
      if (y) return o.imag(y);
      if (x.kind === 'func' && x.name === o.inverse) return x.args[0]!;
      if (x.kind === 'func' && o.more && Object.hasOwn(o.more, x.name)) return o.more[x.name]!(x.args[0]!);
      return floatEval(name, [x]);
    },
    diff: chain(o.d), evalf: num1(o.ev), is: realFn(o.is),
  });
}
const odd = (x: Expr, p: Prop): Tri => (isReal(x) && ['positive', 'negative', 'zero', 'nonnegative'].includes(p) ? is(x, p) : undefined);
hypDef('sinh', { at0: zero, odd: true, inf: oo, imag: y => mul(I, sin(y)), inverse: 'asinh', d: cosh, ev: (z, p) => B.csinhcosh(z, p)[0], is: odd, more: { acosh: x => mul(sqrt(sub(x, one)), sqrt(add(x, one))), atanh: x => div(x, sqrt(sub(one, sq(x)))) } });
hypDef('cosh', { at0: one, odd: false, inf: oo, imag: cos, inverse: 'acosh', d: sinh, ev: (z, p) => B.csinhcosh(z, p)[1], is: (x, p) => (p === 'positive' && isReal(x) ? true : undefined), more: { asinh: x => sqrt(add(sq(x), one)), atanh: x => inv(sqrt(sub(one, sq(x)))) } });
hypDef('tanh', { at0: zero, odd: true, inf: one, imag: y => mul(I, tan(y)), inverse: 'atanh', d: x => sub(one, sq(tanh(x))), ev: (z, p) => { const [s, c] = B.csinhcosh(z, p + 10); return B.cdiv(s, c, p); }, is: odd, more: { asinh: x => div(x, sqrt(add(one, sq(x)))) } });
hypDef('coth', { at0: zoo, odd: true, inf: one, imag: y => neg(mul(I, cot(y))), inverse: 'acoth', d: x => neg(inv(sq(sinh(x)))), ev: (z, p) => { const [s, c] = B.csinhcosh(z, p + 10); return B.cdiv(c, s, p); }, is: (x, p) => (p === 'zero' ? false : p === 'real' && isReal(x) && is(x, 'zero') !== false ? undefined : odd(x, p)) });
hypDef('sech', { at0: one, odd: false, inf: zero, imag: sec, d: x => neg(mul(tanh(x), sech(x))), ev: (z, p) => B.cdiv(B.C1, B.csinhcosh(z, p + 10)[1], p), is: (x, p) => (p === 'positive' && isReal(x) ? true : undefined) });
hypDef('csch', { at0: zoo, odd: true, inf: zero, imag: y => neg(mul(I, csc(y))), d: x => neg(mul(coth(x), csch(x))), ev: (z, p) => B.cdiv(B.C1, B.csinhcosh(z, p + 10)[0], p), is: (x, p) => (p === 'zero' ? false : odd(x, p)) });
const BL = (a: BC, b: BC, p: number) => B.csub(B.cln(a, p), B.cln(b, p), p);
hypDef('asinh', { at0: zero, odd: true, inf: oo, imag: y => mul(I, asin(y)), inverse: 'sinh_', d: x => inv(sqrt(add(sq(x), one))), ev: (z, p) => { const w = B.casin(B.C(B.neg(z.im), z.re), p + 5); return B.C(w.im, B.neg(w.re)); }, is: odd });
hypDef('atanh', { at0: zero, odd: true, inf: mul(I, div(pi, R(-2))), imag: y => mul(I, atan(y)), d: x => inv(sub(one, sq(x))), ev: (z, p) => { const w = p + 20 + Math.max(0, -B.cmag(z)); return B.cldexp(BL(B.cadd(B.C1, z, w), B.csub(B.C1, z, w), w), -1); }, is: (x, p) => (p === 'real' ? undefined : undefined) });
defs.get('atanh')!.is = ([x], p) => (p === 'real' && unitRange(x!) && !same(x!, one) && !same(x!, none) ? true : undefined);
{ const d = defs.get('atanh')!, old = d.eval!; d.eval = a => (a[0] === one ? oo : a[0] === none ? noo : old(a)); }
def('acosh', {
  nargs: [1],
  eval: ([x]) => { x = x!; if (x === one) return zero; if (x === oo || x === noo) return x === oo ? oo : oo; if (isNumeric(x) && !isFlt(x)) { const a = acos(x); if (!has(a, 'acos') && !has(a, 'asin') && isReal(a)) return mul(a, I); } return floatEval('acosh', [x]); },
  diff: chain(x => inv(mul(sqrt(sub(x, one)), sqrt(add(x, one))))),
  evalf: num1((z, p) => { const w = p + 20; return B.cln(B.cadd(z, B.cmul(B.csqrt(B.csub(z, B.C1, w), w), B.csqrt(B.cadd(z, B.C1, w), w), w), w), p); }),
  is: ([x], p) => { const c = isReal(x!) ? compareNum(x!, one) : undefined; return c !== undefined && c >= 0 && (p === 'real' || p === 'nonnegative') ? true : undefined; },
});
def('acoth', { nargs: [1], eval: ([x]) => (isInfinite(x!) ? zero : x === zero ? mul(I, div(pi, two)) : x === one ? oo : x === none ? noo : couldExtractMinus(x!) ? neg(acoth(neg(x!))) : floatEval('acoth', [x!])), diff: chain(x => inv(sub(one, sq(x)))), evalf: num1((z, p) => defs.get('atanh')!.evalf!([B.cdiv(B.C1, z, p + 20)], p)!) });

// ---- exp / log / powers -----------------------------------------------------------------
def('log', {
  nargs: [1, 2],
  eval: ([x, b]) => {
    x = x!;
    if (b) return same(x, b) ? one : isInt(x) && isInt(b) && x.p > 0n && b.p > 1n && x.p % b.p === 0n ? intLog(x, b) : div(log(x), log(b));
    if (x === one) return zero;
    if (x === zero) return zoo;
    if (x === E) return one;
    if (x === oo || x === noo) return oo;
    if (x === zoo) return zoo;
    if (x === I) return mul(half, I, pi);
    if (isRat(x)) { if (x.p < 0n) return add(log(neg(x)), mul(I, pi)); if (x.p === 1n) return neg(log(int(x.q))); return undefined; }
    if (isPow(x)) {
      if (x.base === E) {
        if (isReal(x.exp)) return x.exp;
        const r = iPiCoeff(x.exp);
        if (r) return x.exp;
        if (isNumeric(x.exp)) { const v = evalfC(x.exp, 60); if (v && B.cmp(B.fabs(v.im), B.pi(60)) < 0) return x.exp; }
      }
      if (isRat(x.base) && isRat(x.exp) && x.base.p > 0n) return mul(x.exp, log(x.base));
      if (x.base === none && isRat(x.exp)) return mul(x.exp, I, pi);
    }
    if (isMul(x) && x.args.includes(I)) { const y = div(x, I); if (isPos(y)) return add(log(y), mul(half, I, pi)); if (isNeg(y)) return add(log(neg(y)), mul(R(-1, 2), I, pi)); }
    if (isAdd(x) && isNumeric(x) && x.args.every(t => mulFactors(t).includes(I))) return log(new Mul([I, expand(neg(mul(I, x)))]));
    if (!isFlt(x) && isNeg(x)) return add(log(neg(x)), mul(I, pi));
    return floatEval('log', [x]);
  },
  diff: ([x]) => inv(x!), evalf: ([z], p) => B.cln(z!, p),
  is: ([x], p) => {
    if (p === 'finite') return is(x!, 'zero') === false && is(x!, 'finite') ? true : undefined;
    if (p === 'real') return isPos(x!) ? true : undefined;
    if ((p === 'positive' || p === 'negative' || p === 'zero' || p === 'nonnegative') && isPos(x!)) { const d = sub(x!, one); return is(d, p); }
    return undefined;
  },
});
function intLog(x: Rat, b: Rat): Expr {
  let n = x.p, k = 0n;
  while (n % b.p === 0n) { n /= b.p; k++; }
  return n === 1n ? int(k) : add(int(k), div(log(int(n)), log(b)));
}

// ---- complex parts --------------------------------------------------------------------------
export const Abs = f1('Abs'), sign = f1('sign'), re = f1('re'), im = f1('im'), conjugate = f1('conjugate'), arg = f1('arg');
def('Abs', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (isInfinite(x)) return oo;
    if (isNonneg(x)) return x;
    if (is(x, 'nonpositive')) return neg(x);
    if (isMul(x)) {
      const out: Expr[] = [], keep: Expr[] = [];
      for (const f of x.args) if (f === I) continue; else if (isNonneg(f) || is(f, 'nonpositive') || isNumeric(f)) out.push(Abs(f)); else keep.push(f);
      if (keep.length < x.args.length) return mul(...out, keep.length ? Abs(mul(...keep)) : one);
    }
    if (isPow(x)) {
      if (x.base === E) return exp(re(x.exp));
      if (isReal(x.exp) && (isNumeric(x) || isReal(x.base) && isInt(x.exp))) return pow(Abs(x.base), x.exp);
    }
    if (isFunc(x, 'Abs')) return x;
    if (isFunc(x, 'sign') && is(x.args[0]!, 'zero') === false) return one;
    if (isFunc(x, 'conjugate')) return Abs(x.args[0]!);
    const g = gaussian(x);
    if (g) return sqrt(radd(rmul(g[0], g[0]), rmul(g[1], g[1])));
    if (x.kind === 'const') return x === I ? one : undefined;
    if (isAdd(x) && isNumeric(x) && !isFlt(x) && is(x, 'real') === false) { const [a, b] = reIm(x); if (!has(a, 're') && !has(b, 'im')) return sqrt(add(sq(a), sq(b))); }
    if (isAdd(x) && couldExtractMinus(x)) return Abs(neg(x));
    return floatEval('Abs', [x]);
  },
  // calculus treats the variable as real (see docs/DESIGN.md)
  diff: ([x]) => sign(x!), evalf: ([z], p) => B.C(B.cabs(z!, p)),
  is: ([x], p) => (p === 'nonnegative' || (p === 'real' && is(x!, 'finite') !== false) ? true : p === 'positive' ? (is(x!, 'zero') === false ? true : is(x!, 'zero') ? false : undefined) : p === 'negative' ? false : p === 'zero' || p === 'integer' || p === 'rational' || p === 'even' ? (p !== 'zero' && !isReal(x!) ? undefined : is(x!, p)) : undefined),
});
def('sign', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (is(x, 'zero')) return zero;
    if (isPos(x)) return one;
    if (isNeg(x)) return none;
    if (x === I) return I;
    if (isMul(x)) {
      const keep: Expr[] = []; let c: Expr = one;
      for (const f of x.args) if (isPos(f)) continue; else if (isNeg(f)) c = neg(c); else if (f === I) c = mul(c, I); else keep.push(f);
      if (keep.length < x.args.length) return mul(c, keep.length ? sign(mul(...keep)) : one);
    }
    if (isFunc(x, 'sign')) return x;
    if (isPow(x) && isReal(x.base) && isInt(x.exp) && (x.exp.p & 1n)) return sign(x.base);
    return undefined;
  },
  diff: ([x]) => mul(two, func('DiracDelta', x!)),
  evalf: ([z], p) => (B.cisZero(z!) ? B.C0 : B.creal(z!) ? B.cint(B.sgn(z!.re)) : B.cdiv(z!, B.C(B.cabs(z!, p + 5)), p)),
  is: ([x], p) => (isReal(x!) ? (p === 'integer' ? true : ['positive', 'negative', 'zero', 'nonnegative'].includes(p) ? is(x!, p) : undefined) : p === 'zero' ? is(x!, 'zero') : p === 'finite' ? true : undefined),
});
/** Real and imaginary parts; unknown symbols contribute re(x), im(x). */
export function reIm(e: Expr): [Expr, Expr] {
  if (isReal(e)) return [e, zero];
  if (e === I) return [zero, one];
  if (is(e, 'imaginary')) return [zero, expand(neg(mul(I, e)))];
  if (isAdd(e)) { const ps = e.args.map(reIm); return [add(...ps.map(p => p[0])), add(...ps.map(p => p[1]))]; }
  if (isMul(e)) {
    let a: Expr = one, b: Expr = zero;
    for (const f of e.args) { const [c, d] = reIm(f); [a, b] = [expand(sub(mul(a, c), mul(b, d))), expand(add(mul(a, d), mul(b, c)))]; }
    return [a, b];
  }
  if (isPow(e)) {
    if (e.base === E) { const [a, b] = reIm(e.exp); return [mul(exp(a), cos(b)), mul(exp(a), sin(b))]; }
    if (isInt(e.exp) && babs(e.exp.p) <= 64n) {
      const [a, b] = reIm(e.base);
      if (b === zero && !isReal(a)) return [new Func('re', [e]), new Func('im', [e])];
      let n = Number(babs(e.exp.p)), x: Expr = one, y: Expr = zero;
      while (n--) [x, y] = [expand(sub(mul(x, a), mul(y, b))), expand(add(mul(x, b), mul(y, a)))];
      if (e.exp.p > 0n) return [x, y];
      const d = pow(add(sq(a), sq(b)), e.exp);
      return [mul(x, d), neg(mul(y, d))];
    }
    if (isReal(e.exp)) {
      const [a, b] = reIm(e.base), r2 = add(sq(a), sq(b)), m = pow(r2, div(e.exp, two));
      if (e.exp.kind === 'rat' && e.exp.q === 2n && e.exp.p === 1n && isNumeric(e)) {
        const r = sqrt(r2), s = isNeg(b) ? none : one;
        return [sqrt(div(add(r, a), two)), mul(s, sqrt(div(sub(r, a), two)))];
      }
      const t = mul(e.exp, arg2(a, b));
      return [mul(m, cos(t)), mul(m, sin(t))];
    }
    const [a, b] = reIm(mul(e.exp, log(e.base)));
    if (!has(a, 're') || !isFunc(a)) return [mul(exp(a), cos(b)), mul(exp(a), sin(b))];
  }
  if (e.kind === 'func' && e.args.length === 1 && defs.has(e.name)) {
    const [a, b] = reIm(e.args[0]!);
    if (isReal(a) && isReal(b)) switch (e.name) {
      case 'sin': return [mul(sin(a), cosh(b)), mul(cos(a), sinh(b))];
      case 'cos': return [mul(cos(a), cosh(b)), neg(mul(sin(a), sinh(b)))];
      case 'sinh': return [mul(sinh(a), cos(b)), mul(cosh(a), sin(b))];
      case 'cosh': return [mul(cosh(a), cos(b)), mul(sinh(a), sin(b))];
      case 'tan': { const d = add(cos(mul(two, a)), cosh(mul(two, b))); return [div(sin(mul(two, a)), d), div(sinh(mul(two, b)), d)]; }
      case 'tanh': { const d = add(cosh(mul(two, a)), cos(mul(two, b))); return [div(sinh(mul(two, a)), d), div(sin(mul(two, b)), d)]; }
      case 'log': return [div(log(add(sq(a), sq(b))), two), arg2(a, b)];
      case 'conjugate': return [a, neg(b)];
    }
  }
  if (isFunc(e, 'conjugate')) { const [a, b] = reIm(e.args[0]!); return [a, neg(b)]; }
  return [new Func('re', [e]), new Func('im', [e])];
}
const arg2 = (a: Expr, b: Expr) => atan2(b, a);
hooks.ops.reIm = reIm;
for (const [n, k] of [['re', 0], ['im', 1]] as const) def(n, {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (x === zoo) return nan;
    if (isInfinite(x)) return k ? zero : x;
    if (isReal(x)) return k ? zero : x;
    if (isAdd(x)) return add(...x.args.map(a => func(n, a)));
    if (isMul(x)) {
      const r = x.args.filter(isReal), o = x.args.filter(a => !isReal(a));
      if (r.length) return mul(...r, func(n, mul(...o)));
      if (o.includes(I)) { const y = div(x, I); return k ? re(y) : neg(im(y)); }
    }
    if (isFunc(x, 'conjugate')) return k ? neg(im(x.args[0]!)) : re(x.args[0]!);
    if (isNumeric(x) || isPow(x) || isMul(x) || (x.kind === 'func' && x.args.every(a => a.kind !== 'sym'))) { const r = reIm(x)[k]; if (!isFunc(r, n)) return r; }
    return undefined;
  },
  evalf: ([z]) => B.C(k ? z!.im : z!.re), is: (_a, p) => (p === 'real' ? true : undefined),
  diff: k ? undefined : undefined,
});
def('conjugate', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (isReal(x) || x === oo || x === noo || x === zoo) return x;
    if (x === I || is(x, 'imaginary')) return neg(x);
    if (isAdd(x)) return add(...x.args.map(conjugate));
    if (isMul(x)) return mul(...x.args.map(conjugate));
    if (isPow(x) && (isInt(x.exp) || x.base === E)) return pow(conjugate(x.base), conjugate(x.exp));
    if (isPow(x) && isReal(x.exp) && isNumeric(x.base) && is(x.base, 'real') === false) return pow(conjugate(x.base), x.exp);
    if (isPow(x) && x.base === none && isRat(x.exp)) return neg(pow(none, radd(one, rneg(x.exp))));
    if (isFunc(x, 'conjugate')) return x.args[0]!;
    if (x.kind === 'func' && ['sin', 'cos', 'tan', 'sinh', 'cosh', 'tanh', 'gamma', 'erf'].includes(x.name)) return func(x.name, conjugate(x.args[0]!));
    return undefined;
  },
  evalf: ([z]) => B.cconj(z!),
});
def('arg', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (isPos(x)) return zero;
    if (isNeg(x)) return pi;
    if (x === zero) return nan;
    if (isMul(x)) { const o = x.args.filter(f => !isPos(f)); if (o.length < x.args.length) return arg(mul(...o)); }
    if (isPow(x) && x.base === E) { const r = iPiCoeff(x.exp); if (r && rcmp(r, one) <= 0 && rcmp(r, none) > 0) return mul(r, pi); }
    if (isNumeric(x)) { const [a, b] = reIm(x), r = atan2(b, a); if (!has(r, 'atan2')) return r; }
    return undefined;
  },
  evalf: ([z], p) => B.C(B.carg(z!, p)), is: (_a, p) => (p === 'real' ? true : undefined),
});

// ---- rounding ---------------------------------------------------------------------------------
export const floor = f1('floor'), ceiling = f1('ceiling'), frac = f1('frac'), Mod = f2('Mod');
/** Exact floor of a real numeric expression, verified around integers. */
export function floorNumeric(x: Expr): bigint | undefined {
  if (isRat(x)) return rfloor(x);
  if (x.kind === 'float') return B.floor(x.v);
  if (!isNumeric(x)) return undefined;
  let v = evalfC(x, 60);
  if (!v || !B.isZero(v.im)) return undefined;
  if (B.mag(v.re) > 50) v = evalfC(x, B.mag(v.re) + 20);
  if (!v) return undefined;
  const n = B.nint(v.re), d = evalfC(sub(x, int(n)), 30);
  if (!d) return undefined;
  if (B.isZero(d.re)) return n; // numerically an integer at every tested precision
  return B.sgn(d.re) < 0 ? n - 1n : n;
}
for (const [n, s] of [['floor', 1], ['ceiling', -1]] as const) def(n, {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (is(x, 'integer') || isInfinite(x)) return x;
    if (isFunc(x, 'floor') || isFunc(x, 'ceiling')) return x;
    const v = floorNumeric(s > 0 ? x : neg(x));
    if (v !== undefined) return int(s > 0 ? v : -v);
    if (isNumeric(x) && !isReal(x)) { const [a, b] = reIm(x); if (b !== zero && !has(b, 'im')) return add(func(n, a), mul(I, func(n, b))); }
    if (isAdd(x)) {
      const i = x.args.filter(a => is(a, 'integer'));
      if (i.length) return add(...i, func(n, sub(x, add(...i))));
    }
    if (couldExtractMinus(x) && !isAdd(x)) return neg(func(s > 0 ? 'ceiling' : 'floor', neg(x)));
    return undefined;
  },
  diff: () => zero,
  evalf: ([z]) => { const g = (a: B.BF) => B.fromInt(s > 0 ? B.floor(a) : -B.floor(B.neg(a))); return B.C(g(z!.re), g(z!.im)); },
  is: ([x], p) => (isReal(x!) ? (p === 'integer' ? true : p === 'nonnegative' && isNonneg(x!) ? true : undefined) : undefined),
});
def('frac', { nargs: [1], eval: ([x]) => { const f = floor(x!); return has(f, 'floor') || has(f, 'ceiling') ? undefined : sub(x!, f); }, diff: () => one, evalf: ([z], p) => B.C(B.sub(z!.re, B.fromInt(B.floor(z!.re)), p)), is: ([x], p) => (isReal(x!) && (p === 'real' || p === 'nonnegative') ? true : undefined) });
def('Mod', {
  nargs: [2],
  eval: ([a, n]) => {
    a = a!; n = n!;
    if (n === zero || isInfinite(a)) return nan;
    if (a === zero || same(a, n)) return zero;
    if (isRat(a) && isRat(n)) return sub(a, mul(n, int(rfloor(div(a, n) as Rat))));
    if (isNumeric(a) && isNumeric(n)) { const f = floorNumeric(div(a, n)); if (f !== undefined) return sub(a, mul(n, int(f))); }
    if (n === oo) return isNonneg(a) ? a : undefined;
    const q = div(a, n);
    if (is(q, 'integer')) return zero;
    if (isFunc(a, 'Mod') && is(div(a.args[1]!, n), 'integer')) return Mod(a.args[0]!, n);
    if (isAdd(a)) {
      const keep: Expr[] = [];
      let ch = false;
      for (const t of a.args) {
        if (is(div(t, n), 'integer')) { ch = true; continue; }
        if (isRat(t) && isRat(n)) { const r = Mod(t, n); if (!same(r, t)) ch = true; keep.push(r); } else keep.push(t);
      }
      if (ch) return Mod(add(...keep), n);
    }
    return undefined;
  },
  diff: ([a, n], i) => (i === 0 ? one : neg(floor(div(a!, n!)))),
  evalf: ([a, n], p) => B.C(B.sub(a!.re, B.mul(n!.re, B.fromInt(B.floor(B.div(a!.re, n!.re, p + 60))), p + 60), p)),
  is: ([a, n], p) => (p === 'integer' && is(a!, 'integer') && is(n!, 'integer') ? true : p === 'nonnegative' && isPos(n!) && isReal(a!) ? true : p === 'real' && isReal(a!) && isReal(n!) ? true : undefined),
});
export const Max = (...a: ExprLike[]) => func('Max', ...a), Min = (...a: ExprLike[]) => func('Min', ...a);
for (const [n, s] of [['Max', 1], ['Min', -1]] as const) def(n, {
  eval: a => {
    let xs = a.flatMap(x => (isFunc(x, n) ? [...x.args] : [x]));
    const top = s > 0 ? oo : noo, bot = s > 0 ? noo : oo;
    if (xs.some(x => x === top)) return top;
    xs = xs.filter(x => x !== bot);
    const keep: Expr[] = [];
    for (const x of xs) {
      let drop = false;
      for (let i = keep.length - 1; i >= 0; i--) { const c = compareNum(x, keep[i]!); if (c === undefined) continue; if (c * s <= 0) { drop = true; break; } keep.splice(i, 1); }
      if (!drop) keep.push(x);
    }
    if (!keep.length) return bot;
    return keep.length === 1 ? keep[0]! : new Func(n, keep.sort(byKey));
  },
  diff: (a, i) => { const o = a.filter((_, j) => j !== i), rest = func(n, ...o); return func('Heaviside', s > 0 ? sub(a[i]!, rest) : sub(rest, a[i]!)); },
  evalf: a => a.reduce((x, y) => (B.cmp(x.re, y.re) * s >= 0 ? x : y)),
  is: (a, p) => (p === 'real' || p === 'integer' || p === 'finite' ? (a.every(x => is(x, p)) ? true : undefined) : p === (s > 0 ? 'positive' : 'negative') ? (a.some(x => is(x, p)) ? true : a.every(x => is(x, p) === false) ? false : undefined) : p === (s > 0 ? 'negative' : 'positive') ? (a.every(x => is(x, p)) ? true : a.some(x => is(x, p) === false) ? false : undefined) : p === 'nonnegative' && (s > 0 ? a.some(isNonneg) : a.every(isNonneg)) ? true : undefined),
});
export const Heaviside = f1('Heaviside'), DiracDelta = f1('DiracDelta'), KroneckerDelta = f2('KroneckerDelta');
def('Heaviside', { nargs: [1, 2], eval: ([x, h]) => (is(x!, 'zero') ? (h ?? half) : isPos(x!) ? one : isNeg(x!) ? zero : undefined), diff: (a, i) => (i ? undefined : DiracDelta(a[0]!)), evalf: ([z]) => (B.sgn(z!.re) > 0 ? B.C1 : B.sgn(z!.re) < 0 ? B.C0 : B.C({ m: 1n, e: -1 })), is: (_, p) => (p === 'real' || p === 'nonnegative' ? true : undefined) });
def('DiracDelta', { nargs: [1, 2], eval: ([x]) => (is(x!, 'zero') === false && isReal(x!) ? zero : couldExtractMinus(x!) ? DiracDelta(neg(x!)) : undefined), diff: ([x, k]) => func('DiracDelta', x!, k ? add(k, one) : one), is: (_, p) => (p === 'real' ? true : undefined) });
def('KroneckerDelta', { nargs: [2], eval: ([a, b]) => { const d = sub(a!, b!); return is(d, 'zero') ? one : is(d, 'zero') === false ? zero : undefined; }, is: (_, p) => (p === 'integer' || p === 'nonnegative' ? true : undefined) });

// ---- combinatorial functions --------------------------------------------------------------------
export const factorial = f1('factorial'), gamma = f1('gamma'), loggamma = f1('loggamma'), polygamma = f2('polygamma'), digamma = (x: ExprLike) => polygamma(0, x), beta = f2('beta'),
  binomial = f2('binomial'), factorial2 = f1('factorial2'), subfactorial = f1('subfactorial'), RisingFactorial = f2('RisingFactorial'), FallingFactorial = f2('FallingFactorial'),
  fibonacci = f1('fibonacci'), lucas = f1('lucas'), bernoulli = f1('bernoulli'), euler = f1('euler'), catalan = f1('catalan'), harmonic = (n: ExprLike, m?: ExprLike) => (m === undefined ? func('harmonic', n) : func('harmonic', n, m)), bell = f1('bell');
export function fact(n: bigint): bigint {
  const go = (a: bigint, b: bigint): bigint => { if (b - a < 8n) { let r = a; for (let i = a + 1n; i <= b; i++) r *= i; return r; } const m = (a + b) >> 1n; return go(a, m) * go(m + 1n, b); };
  return n < 2n ? 1n : go(1n, n);
}
export function binom(n: bigint, k: bigint): bigint {
  if (k < 0n) return 0n;
  if (n < 0n) { const r = binom(k - n - 1n, k); return k & 1n ? -r : r; }
  if (k > n) return 0n;
  if (k > n - k) k = n - k;
  let r = 1n;
  for (let i = 1n; i <= k; i++) r = (r * (n - k + i)) / i;
  return r;
}
const psi = (x: Expr) => polygamma(zero, x);
def('factorial', {
  nargs: [1],
  eval: ([n]) => { n = n!; if (isInt(n)) return n.p < 0n ? zoo : n.p < 5000n ? int(fact(n.p)) : undefined; if (n === oo) return oo; if (isRat(n)) return gamma(add(n, one)); return is(n, 'integer') && isNeg(n) ? zoo : floatEval('factorial', [n]); },
  diff: ([n]) => mul(gamma(add(n!, one)), psi(add(n!, one))), evalf: ([z], p) => B.cgamma(B.cadd(z!, B.C1, p + 20), p),
  is: ([n], p) => (is(n!, 'integer') && isNonneg(n!) && (p === 'integer' || p === 'positive') ? true : isNonneg(n!) && p === 'positive' ? true : undefined),
});
def('gamma', {
  nargs: [1],
  eval: ([x]) => {
    x = x!;
    if (x === oo) return oo;
    if (isInt(x)) return x.p <= 0n ? zoo : x.p < 5000n ? int(fact(x.p - 1n)) : undefined;
    if (isRat(x) && x.q === 2n && babs(x.p) < 2000n) {
      let c: Rat = one, a = x;
      while (a.p > 1n) { a = radd(a, none); c = rmul(c, a); }
      while (a.p < 0n) { c = rat(c.p * a.q, c.q * a.p); a = radd(a, one); }
      return mul(c, sqrt(pi));
    }
    return is(x, 'integer') && is(x, 'nonpositive') ? zoo : floatEval('gamma', [x]);
  },
  diff: ([x]) => mul(gamma(x!), psi(x!)), evalf: num1(B.cgamma),
  is: ([x], p) => (isPos(x!) && (p === 'positive' || (p === 'integer' && is(x!, 'integer'))) ? true : p === 'real' && isReal(x!) && (is(x!, 'integer') === false || isPos(x!)) ? true : undefined),
});
def('loggamma', { nargs: [1], eval: ([x]) => (x === oo ? oo : isInt(x!) ? (x.p <= 0n ? oo : x.p < 5000n ? log(int(fact(x.p - 1n))) : undefined) : isRat(x!) && x.q === 2n && x.p > 0n ? expand(log(gamma(x))) : floatEval('loggamma', [x!])), diff: ([x]) => psi(x!), evalf: num1(B.cloggamma) });
def('polygamma', {
  nargs: [2],
  eval: ([n, x]) => {
    n = n!; x = x!;
    if (n === none) return loggamma(x);
    if (x === oo) return n === zero ? oo : isPos(n) ? zero : undefined;
    if (isInt(x) && x.p <= 0n) return zoo;
    if (isInt(n) && n.p >= 0n && isRat(x) && babs(x.p) < 400n) {
      if (x.q === 1n) {
        if (n.p === 0n) return sub(harm(x.p - 1n, 1), EulerGamma);
        const k = Number(n.p) + 1, f = int(fact(n.p));
        if (k < 40) return mul(n.p & 1n ? one : none, f, sub(zeta(int(k)), harm(x.p - 1n, k)));
      }
      if (x.q === 2n && x.p > 0n) {
        const m = (x.p - 1n) / 2n; let s: Rat = zero;
        const k = Number(n.p) + 1;
        for (let i = 0n; i < m; i++) s = radd(s, rat(2n ** BigInt(k), (2n * i + 1n) ** BigInt(k)));
        if (n.p === 0n) return add(s, neg(EulerGamma), mul(R(-2), log(two)));
        if (k < 40) return mul(n.p & 1n ? one : none, int(fact(n.p)), sub(mul(int(2n ** BigInt(k) - 1n), zeta(int(k))), s));
      }
      if (n.p === 0n && (x.q === 3n || x.q === 4n) && x.p > 0n) {
        // Gauss' digamma theorem for thirds and quarters
        const m = x.p / x.q, r = x.p % x.q; let s: Rat = zero;
        for (let i = 0n; i < m; i++) s = radd(s, rat(x.q, r + x.q * i));
        const c = mul(div(pi, two), x.q === 3n ? div(one, s3) : one);
        return add(s, neg(EulerGamma), r === 1n ? neg(c) : c, x.q === 3n ? mul(R(-3, 2), log(int(3))) : mul(R(-3), log(two)));
      }
      if (n.p === 1n && x.q === 4n && x.p > 0n) {
        const m = x.p / 4n, r = x.p % 4n; let s: Rat = zero;
        for (let i = 0n; i < m; i++) s = radd(s, rat(16n, (r + 4n * i) ** 2n));
        return add(sq(pi), mul(R(r === 1n ? 8 : -8), Catalan), rneg(s));
      }
    }
    return floatEval('polygamma', [n, x]);
  },
  diff: ([n, x], i) => (i === 1 ? polygamma(add(n!, one), x!) : undefined),
  evalf: ([n, z], p) => (B.creal(n!) && B.isInt(n!.re) && B.sgn(n!.re) >= 0 ? B.cpolygamma(Number(B.floor(n!.re)), z!, p) : undefined),
  is: ([n, x], p) => (p === 'real' && is(n!, 'integer') && isPos(x!) ? true : p === 'positive' && is(n!, 'odd') && isPos(x!) ? true : undefined),
});
defs.set('digamma', { nargs: [1], eval: ([x]) => psi(x!) });
defs.set('trigamma', { nargs: [1], eval: ([x]) => polygamma(one, x!) });
def('beta', { nargs: [2], eval: ([a, b]) => (isRat(a!) && isRat(b!) ? div(mul(gamma(a), gamma(b)), gamma(add(a, b))) : floatEval('beta', [a!, b!])), diff: (a, i) => mul(beta(a[0]!, a[1]!), sub(psi(a[i]!), psi(add(a[0]!, a[1]!)))), evalf: ([a, b], p) => B.cdiv(B.cmul(B.cgamma(a!, p + 20), B.cgamma(b!, p + 20), p + 20), B.cgamma(B.cadd(a!, b!, p + 20), p + 20), p) });
def('binomial', {
  nargs: [2],
  eval: ([n, k]) => {
    n = n!; k = k!;
    if (k === zero) return one;
    if (k === one) return n;
    if (isInt(k)) {
      if (k.p < 0n) return zero;
      if (isInt(n) && k.p < 20000n) return int(binom(n.p, k.p));
      if (isRat(n)) { let r: Rat = one; for (let i = 0n; i < k.p; i++) r = rat(r.p * (n.p - i * n.q), r.q * n.q * (i + 1n)); return r; }
    }
    if (same(n, k) && isNonneg(n)) return one;
    if (is(n, 'integer') && isNonneg(n)) {
      const d = sub(n, k);
      if (d === one) return n;
      if (is(d, 'integer') && isNeg(d)) return zero;
    }
    return floatEval('binomial', [n, k]);
  },
  diff: ([n, k], i) => mul(binomial(n!, k!), i === 0 ? sub(psi(add(n!, one)), psi(add(n!, neg(k!), one))) : sub(psi(add(n!, neg(k!), one)), psi(add(k!, one)))),
  evalf: ([n, k], p) => {
    const w = p + 30, isI = (z: BC) => B.creal(z) && B.isInt(z.re);
    if (isI(k!)) { const m = B.floor(k!.re); if (m < 0n) return B.C0; if (m < 5000n) { let r = B.C1; for (let i = 0n; i < m; i++) r = B.cdiv(B.cmul(r, B.csub(n!, B.cint(i), w + 60), w), B.cint(i + 1n), w); return r; } }
    const d = B.cadd(B.csub(n!, k!, w), B.C1, w);
    if (isI(d) && B.sgn(d.re) <= 0) return B.C0;
    return B.cdiv(B.cgamma(B.cadd(n!, B.C1, w), w), B.cmul(B.cgamma(B.cadd(k!, B.C1, w), w), B.cgamma(d, w), w), p);
  },
  is: ([n, k], p) => (p === 'integer' && is(n!, 'integer') && is(k!, 'integer') ? true : p === 'nonnegative' && isNonneg(n!) && is(n!, 'integer') && is(k!, 'integer') ? true : undefined),
});
def('RisingFactorial', { nargs: [2], eval: ([x, k]) => { x = x!; k = k!; if (k === zero) return one; if (isInt(k) && babs(k.p) < 200n) { let r: Expr = one; if (k.p > 0n) for (let i = 0n; i < k.p; i++) r = mul(r, add(x, int(i))); else for (let i = 1n; i <= -k.p; i++) r = div(r, sub(x, int(i))); return r; } if (same(x, one)) return factorial(k); return undefined; }, evalf: ([x, k], p) => B.cdiv(B.cgamma(B.cadd(x!, k!, p + 20), p + 20), B.cgamma(x!, p + 20), p), diff: ([x, k], i) => (i ? mul(func('RisingFactorial', x!, k!), psi(add(x!, k!))) : mul(func('RisingFactorial', x!, k!), sub(psi(add(x!, k!)), psi(x!)))) });
def('FallingFactorial', { nargs: [2], eval: ([x, k]) => { x = x!; k = k!; if (k === zero) return one; if (isInt(k) && k.p > 0n && k.p < 200n) { let r: Expr = one; for (let i = 0n; i < k.p; i++) r = mul(r, sub(x, int(i))); return r; } if (same(x, k)) return factorial(x); return undefined; }, evalf: ([x, k], p) => { const w = p + 20, a = B.cadd(x!, B.C1, w); return B.cdiv(B.cgamma(a, w), B.cgamma(B.csub(a, k!, w), w), p); } });
def('factorial2', { nargs: [1], eval: ([n]) => { if (!isInt(n!)) return undefined; if (n.p < 0n) { if (!(n.p & 1n)) throw new RangeError('factorial2 of a negative even integer'); let r: Rat = one; for (let i = n.p + 2n; i <= 1n; i += 2n) r = rat(r.p, r.q * i); return r; } let r = 1n; for (let i = n.p; i > 1n; i -= 2n) r *= i; return int(r); }, is: ([n], p) => (is(n!, 'integer') && isNonneg(n!) && (p === 'integer' || p === 'positive') ? true : undefined) });
def('subfactorial', { nargs: [1], eval: ([n]) => { if (!isInt(n!) || n.p < 0n) return undefined; let a = 1n, b = 0n; if (n.p === 0n) return one; for (let i = 2n; i <= n.p; i++) [a, b] = [b, (i - 1n) * (a + b)]; return int(b); } });
function fibPair(n: bigint): [bigint, bigint] { if (n === 0n) return [0n, 1n]; const [a, b] = fibPair(n >> 1n), c = a * (2n * b - a), d = a * a + b * b; return n & 1n ? [d, c + d] : [c, d]; }
export const fib = (n: bigint): bigint => (n < 0n ? (n & 1n ? fibPair(-n)[0] : -fibPair(-n)[0]) : fibPair(n)[0]);
const phiE = (n: BC, p: number, luc: boolean) => { const w = p + 30, s5 = B.sqrt(B.fromInt(5), w), phi = B.C(B.ldexp(B.add(B.ONE, s5, w), -1)), a = B.cpow(phi, n, w), b = B.cmul(B.csincos(B.cmul(B.C(B.pi(w)), n, w), w)[1], B.cpow(phi, B.cneg(n), w), w); return luc ? B.cadd(a, b, p) : B.cdiv(B.csub(a, b, w), B.C(s5), p); };
def('fibonacci', { nargs: [1, 2], eval: ([n, x]) => { if (!isInt(n!)) return n === oo ? oo : undefined; if (!x) return int(fib(n.p)); let a: Expr = zero, b: Expr = one; for (let i = 0n; i < n.p; i++) [a, b] = [b, expand(add(mul(x, b), a))]; return a; }, evalf: ([n], p) => phiE(n!, p, false), is: ([n], p) => (p === 'integer' && is(n!, 'integer') ? true : undefined) });
def('lucas', { nargs: [1], eval: ([n]) => (isInt(n!) ? int(2n * fib(n.p + 1n) - fib(n.p)) : undefined), evalf: ([n], p) => phiE(n!, p, true), is: ([n], p) => (p === 'integer' && is(n!, 'integer') ? true : undefined) });
export function bernoulliNumber(n: number): Rat { if (n === 1) return half; if (n & 1) return zero; const [p, q] = B.bernoulli2(n / 2); return rat(p, q); }
/** Bernoulli polynomial B_n(x) with the classical convention B_1(x) = x - 1/2. */
export function bernoulliPoly(n: number, x: Expr): Expr {
  const out: Expr[] = [];
  for (let k = 0; k <= n; k++) out.push(mul(int(binom(BigInt(n), BigInt(k))), k === 1 ? R(-1, 2) : bernoulliNumber(k), pow(x, int(n - k))));
  return add(...out);
}
def('bernoulli', { nargs: [1, 2], eval: ([n, x]) => (isInt(n!) && n.p >= 0n && n.p < 2000n ? (x ? bernoulliPoly(Number(n.p), x) : bernoulliNumber(Number(n.p))) : undefined) });
def('euler', { nargs: [1], eval: ([n]) => { if (!isInt(n!) || n.p < 0n || n.p > 500n) return undefined; if (n.p & 1n) return zero; const e: bigint[] = [1n]; for (let m = 1n; m <= n.p / 2n; m++) { let s = 0n; for (let k = 0n; k < m; k++) s -= binom(2n * m, 2n * k) * e[Number(k)]!; e.push(s); } return int(e[e.length - 1]!); } });
def('catalan', { nargs: [1], eval: ([n]) => (isInt(n!) && n.p >= 0n ? int(binom(2n * n.p, n.p) / (n.p + 1n)) : isRat(n!) ? div(mul(pow(int(4), n), gamma(add(n, half))), mul(sqrt(pi), gamma(add(n, two)))) : undefined), evalf: ([n], p) => { const w = p + 20; return B.cdiv(B.cmul(B.cpow(B.cint(4), n!, w), B.cgamma(B.cadd(n!, B.C({ m: 1n, e: -1 }), w), w), w), B.cmul(B.C(B.sqrt(B.pi(w), w)), B.cgamma(B.cadd(n!, B.cint(2), w), w), w), p); } });
def('bell', { nargs: [1], eval: ([n]) => { if (!isInt(n!) || n.p < 0n || n.p > 1000n) return undefined; let row = [1n]; for (let i = 0n; i < n.p; i++) { const r = [row[row.length - 1]!]; for (const v of row) r.push(r[r.length - 1]! + v); row = r; } return int(row[0]!); } });
function harm(n: bigint, m: number): Rat {
  const go = (a: bigint, b: bigint): [bigint, bigint] => { if (a === b) return [1n, a ** BigInt(m)]; const c = (a + b) >> 1n, [p, q] = go(a, c), [r, s] = go(c + 1n, b); return [p * s + r * q, q * s]; };
  if (n < 1n) return zero;
  const [p, q] = go(1n, n);
  return rat(p, q);
}
def('harmonic', {
  nargs: [1, 2],
  eval: ([n, m0]) => {
    n = n!; const m: Expr = m0 ?? one;
    if (m === zero) return n;
    if (n === zero) return zero;
    if (isInt(n) && isInt(m) && n.p < 3000n) return n.p < 0n ? (m.p > 0n ? zoo : undefined) : m.p > 0n ? harm(n.p, Number(m.p)) : undefined;
    if (n === oo) return isInt(m) && m.p > 1n ? zeta(m) : m === one ? oo : undefined;
    if (isRat(n) && m === one) { const v = psi(add(n, one)); if (!has(v, 'polygamma')) return add(v, EulerGamma); }
    return undefined;
  },
  diff: ([n, m], i) => { m ??= one; return i ? undefined : m === one ? polygamma(one, add(n!, one)) : isInt(m) ? mul(m, sub(zeta(add(m, one)), harmonic(n!, add(m, one)))) : undefined; },
  evalf: ([n, m], p) => { const w = p + 20, x = B.cadd(n!, B.C1, w); return !m || (B.creal(m) && B.cmp(m.re, B.ONE) === 0) ? B.cadd(B.cpolygamma(0, x, w), B.C(B.euler(w)), p) : B.csub(B.czeta(m, w), B.chzeta(m, x, w), p); },
  is: ([n], p) => (isNonneg(n!) && (p === 'real' || p === 'nonnegative') ? true : undefined),
});

// ---- special functions ---------------------------------------------------------------------------
export const erf = f1('erf'), erfc = f1('erfc'), erfi = f1('erfi'), zeta = (s: ExprLike, a?: ExprLike) => (a === undefined ? func('zeta', s) : func('zeta', s, a)), LambertW = (x: ExprLike, k?: ExprLike) => (k === undefined ? func('LambertW', x) : func('LambertW', x, k)),
  Ei = f1('Ei'), li = f1('li'), Si = f1('Si'), Ci = f1('Ci'), Shi = f1('Shi'), Chi = f1('Chi'), fresnels = f1('fresnels'), fresnelc = f1('fresnelc'), besselj = f2('besselj'), bessely = f2('bessely'), besseli = f2('besseli'), besselk = f2('besselk'),
  elliptic_k = f1('elliptic_k'), elliptic_e = f1('elliptic_e'), polylog = f2('polylog'), uppergamma = f2('uppergamma'), lowergamma = f2('lowergamma'), dirichlet_eta = f1('dirichlet_eta');
const gauss = (x: Expr, s = -1) => div(mul(two, exp(mul(int(s), sq(x)))), sqrt(pi));
def('erf', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? one : x === noo ? none : couldExtractMinus(x!) ? neg(erf(neg(x!))) : iCoeff(x!) ? mul(I, erfi(iCoeff(x!)!)) : floatEval('erf', [x!])), diff: chain(x => gauss(x)), evalf: num1(B.cerf), is: realFn(odd) });
def('erfc', { nargs: [1], eval: ([x]) => (x === zero ? one : x === oo ? zero : x === noo ? two : couldExtractMinus(x!) ? sub(two, erfc(neg(x!))) : floatEval('erfc', [x!])), diff: chain(x => neg(gauss(x))), evalf: num1(B.cerfc), is: realFn((x, p) => (isReal(x) && p === 'positive' ? true : undefined)) });
def('erfi', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? oo : x === noo ? noo : couldExtractMinus(x!) ? neg(erfi(neg(x!))) : iCoeff(x!) ? mul(I, erf(iCoeff(x!)!)) : floatEval('erfi', [x!])), diff: chain(x => gauss(x, 1)), evalf: num1((z, p) => { const r = B.cerf(B.C(B.neg(z.im), z.re), p); return B.C(r.im, B.neg(r.re)); }), is: realFn(odd) });
def('zeta', {
  nargs: [1, 2],
  eval: ([s, a0]) => {
    s = s!;
    const a = a0 === one ? undefined : a0;
    if (s === one) return zoo;
    if (s === oo) return a ? undefined : one;
    if (isInt(s)) {
      if (s.p <= 0n) { const n = Number(-s.p) + 1; return !a ? (s.p === 0n ? R(-1, 2) : div(bernoulliNumber(n), int(-n))) : div(expand(bernoulliPoly(n, a)), int(-n)); }
      if (!a && !(s.p & 1n) && s.p < 400n) { const n = Number(s.p); return mul(rat(babs(bernoulliNumber(n).p) * 2n ** (s.p - 1n), bernoulliNumber(n).q * fact(s.p)), pow(pi, s)); }
      if (a && isInt(a) && a.p > 0n && a.p < 2000n) return sub(zeta(s), harm(a.p - 1n, Number(s.p)));
      if (a && isRat(a) && a.q !== 1n && a.p < 0n && a.p > -200n * a.q) return add(pow(a, neg(s)), zeta(s, add(a, one)));
      if (a && isRat(a) && a.q === 2n && a.p > 0n) return mul(s.p & 1n ? none : one, inv(int(fact(s.p - 1n))), polygamma(sub(s, one), a));
    }
    return floatEval('zeta', a ? [s, a] : [s]) ?? (a ? undefined : isInt(s) ? undefined : undefined);
  },
  diff: ([s, a], i) => (i === 1 ? neg(mul(s!, zeta(add(s!, one), a!))) : undefined),
  evalf: ([s, a], p) => (a ? B.chzeta(s!, a, p) : B.czeta(s!, p)),
  is: ([s, a], p) => (!a && isReal(s!) && (compareNum(s!, one) ?? 0) > 0 && (p === 'positive' || p === 'real') ? true : undefined),
});
def('dirichlet_eta', { nargs: [1], eval: ([s]) => (s === one ? log(two) : isInt(s!) ? mul(sub(one, pow(two, sub(one, s))), zeta(s)) : undefined), evalf: ([s], p) => B.cmul(B.csub(B.C1, B.cpow(B.cint(2), B.csub(B.C1, s!, p + 20), p + 20), p + 20), B.czeta(s!, p + 20), p) });
def('LambertW', {
  nargs: [1, 2],
  eval: ([x, k]) => {
    x = x!;
    if (k === zero) return LambertW(x);
    if (!k) {
      if (x === zero) return zero;
      if (x === E) return one;
      if (same(x, neg(inv(E)))) return none;
      if (x === oo) return oo;
      if (same(x, mul(R(-1, 2), log(two)))) return neg(log(two));
      if (same(x, div(pi, R(-2)))) return mul(half, I, pi);
      // W(y e^y) = y for real y >= -1
      if (isMul(x)) { const ex = x.args.find(a => isPow(a) && a.base === E); if (ex && isPow(ex)) { const y = div(x, ex); if (same(y, ex.exp) && isReal(y) && (compareNum(y, none) ?? -1) >= 0) return y; } }
      // W(c log b) with b^b form, e.g. W(2 log 2) = log 2
      const [c, t] = coeffMul(x);
      if (isFunc(t, 'log') && isInt(t.args[0]!) && isRat(c) && isPos(c)) { const n = t.args[0].p; for (const [b] of small(n)) { const e = b[1]; if (rcmp(rmul(c, int(e)), int(b[0])) === 0) return log(int(b[0])); } }
    } else if (k === none) { if (same(x, neg(inv(E)))) return none; if (same(x, mul(R(-1, 2), log(two)))) return neg(mul(two, log(two))); }
    return floatEval('LambertW', k ? [x, k] : [x]);
  },
  diff: ([x, k], i) => { const w = k ? LambertW(x!, k) : LambertW(x!); return i ? undefined : div(w, mul(x!, add(one, w))); },
  evalf: ([z, k], p) => B.clambertw(z!, k ? Number(B.floor(k.re)) : 0, p),
  is: ([x, k], p) => { const e = neg(inv(E)), ge = isReal(x!) ? compareNum(x!, e) : undefined; if (!k) return ge !== undefined && ge >= 0 && p === 'real' ? true : p === 'positive' && isPos(x!) ? true : undefined; return k === none && ge !== undefined && ge >= 0 && isNeg(x!) && p === 'real' ? true : undefined; },
});
/** All [b, e] with b^e = n. */
function small(n: bigint): [[bigint, number]][] { const r: [[bigint, number]][] = [[[n, 1]]]; for (let e = 2; e < B.bitLength(n); e++) { const b = BigInt(Math.round(Number(n) ** (1 / e))); if (b > 1n && b ** BigInt(e) === n) r.push([[b, e]]); } return r; }
const bfLog = (z: BC, p: number) => B.cln(z, p);
def('Ei', { nargs: [1], eval: ([x]) => (x === zero ? noo : x === oo ? oo : x === noo ? zero : floatEval('Ei', [x!])), diff: chain(x => div(exp(x), x)), evalf: num1((z, p) => { const w = p + 20, l = bfLog(z, w); return B.cadd(B.cadd(B.C(B.euler(w)), B.creal(z) ? B.C(l.re) : l, w), B.cein(z, w), p); }), is: ([x], p) => (p === 'real' && isReal(x!) && is(x!, 'zero') === false ? true : undefined) });
def('li', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === one ? noo : x === oo ? oo : floatEval('li', [x!])), diff: chain(x => inv(log(x))), evalf: num1((z, p) => defs.get('Ei')!.evalf!([B.cln(z, p + 20)], p)!) });
def('Si', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? div(pi, two) : x === noo ? div(pi, R(-2)) : couldExtractMinus(x!) ? neg(Si(neg(x!))) : floatEval('Si', [x!])), diff: chain(x => div(sin(x), x)), evalf: num1(B.cSi), is: realFn(odd) });
def('Shi', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? oo : x === noo ? noo : couldExtractMinus(x!) ? neg(Shi(neg(x!))) : floatEval('Shi', [x!])), diff: chain(x => div(sinh(x), x)), evalf: num1((z, p) => { const r = B.cSi(B.C(B.neg(z.im), z.re), p); return B.C(r.im, B.neg(r.re)); }), is: realFn(odd) });
def('Ci', { nargs: [1], eval: ([x]) => (x === zero ? zoo : x === oo ? zero : x === noo ? mul(I, pi) : floatEval('Ci', [x!])), diff: chain(x => div(cos(x), x)), evalf: num1((z, p) => { const w = p + 20; return B.cadd(B.cadd(B.C(B.euler(w)), bfLog(z, w), w), B.cCi0(z, w), p); }), is: ([x], p) => (p === 'real' && isPos(x!) ? true : undefined) });
def('Chi', { nargs: [1], eval: ([x]) => (x === zero ? zoo : x === oo ? oo : floatEval('Chi', [x!])), diff: chain(x => div(cosh(x), x)), evalf: num1((z, p) => { const w = p + 20; return B.cadd(B.cadd(B.C(B.euler(w)), bfLog(z, w), w), B.cCi0(B.C(B.neg(z.im), z.re), w), p); }) });
def('fresnels', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? half : x === noo ? neg(half) : couldExtractMinus(x!) ? neg(fresnels(neg(x!))) : floatEval('fresnels', [x!])), diff: chain(x => sin(mul(half, pi, sq(x)))), evalf: num1((z, p) => B.cfresnel(z, 1, p)), is: realFn(odd) });
def('fresnelc', { nargs: [1], eval: ([x]) => (x === zero ? zero : x === oo ? half : x === noo ? neg(half) : couldExtractMinus(x!) ? neg(fresnelc(neg(x!))) : floatEval('fresnelc', [x!])), diff: chain(x => cos(mul(half, pi, sq(x)))), evalf: num1((z, p) => B.cfresnel(z, 0, p)), is: realFn(odd) });
const besselD = (n: string, a: number, b: number) => ([v, x]: readonly Expr[], i: number) => (i === 1 ? div(add(mul(int(a), func(n, sub(v!, one), x!)), mul(int(b), func(n, add(v!, one), x!))), two) : undefined);
const nuInt = (v: BC) => B.creal(v) && B.isInt(v.re);
def('besselj', { nargs: [2], eval: ([v, x]) => (x === zero ? (v === zero ? one : isPos(v!) ? zero : undefined) : isInfinite(x!) ? zero : isInt(v!) && v.p < 0n ? mul(v.p & 1n ? none : one, besselj(neg(v), x!)) : isInt(v!) && couldExtractMinus(x!) ? mul(v.p & 1n ? none : one, besselj(v, neg(x!))) : floatEval('besselj', [v!, x!])), diff: besselD('besselj', 1, -1), evalf: ([v, x], p) => B.cbessel(v!, x!, -1, p), is: ([v, x], p) => (p === 'real' && is(v!, 'integer') && isReal(x!) ? true : undefined) });
def('besseli', { nargs: [2], eval: ([v, x]) => (x === zero ? (v === zero ? one : isPos(v!) ? zero : undefined) : x === oo ? oo : isInt(v!) && v.p < 0n ? besseli(neg(v), x!) : isInt(v!) && couldExtractMinus(x!) ? mul(v.p & 1n ? none : one, besseli(v, neg(x!))) : floatEval('besseli', [v!, x!])), diff: besselD('besseli', 1, 1), evalf: ([v, x], p) => B.cbessel(v!, x!, 1, p) });
/** Second-kind functions: for integer order use a tiny offset with matching extra precision. */
const second = (z: BC, v: BC, p: number, f: (v: BC, w: number) => BC): BC => {
  if (!nuInt(v)) return f(v, p + 30);
  const h: BC = B.C({ m: 1n, e: -(p + 20) }), w = 3 * p + 80;
  void z;
  return B.cldexp(B.cadd(f(B.cadd(v, h, w), w), f(B.csub(v, h, w), w), w), -1);
};
def('bessely', { nargs: [2], eval: ([v, x]) => (x === zero ? (v === zero ? noo : zoo) : x === oo ? zero : isInt(v!) && v.p < 0n ? mul(v.p & 1n ? none : one, bessely(neg(v), x!)) : floatEval('bessely', [v!, x!])), diff: besselD('bessely', 1, -1), evalf: ([v, x], p) => second(x!, v!, p, (v, w) => { const [s, c] = B.csincos(B.cmul(v, B.C(B.pi(w)), w), w); return B.cdiv(B.csub(B.cmul(B.cbessel(v, x!, -1, w), c, w), B.cbessel(B.cneg(v), x!, -1, w), w), s, w); }) });
def('besselk', { nargs: [2], eval: ([v, x]) => (x === zero ? oo : x === oo ? zero : isRat(v!) && v.p < 0n ? besselk(neg(v), x!) : floatEval('besselk', [v!, x!])), diff: besselD('besselk', -1, -1), evalf: ([v, x], p) => second(x!, v!, p, (v, w) => { const s = B.csincos(B.cmul(v, B.C(B.pi(w)), w), w)[0], w2 = w + Math.ceil(3 * Math.abs(B.toNumber(x!.re))); return B.cdiv(B.cmul(B.C(B.ldexp(B.pi(w), -1)), B.csub(B.cbessel(B.cneg(v), x!, 1, w2), B.cbessel(v, x!, 1, w2), w2), w), s, w); }) });
def('elliptic_k', { nargs: [1], eval: ([m]) => (m === zero ? div(pi, two) : m === one ? zoo : isInfinite(m!) ? zero : m === half ? div(mul(R(8), pow(pi, R(3, 2))), sq(gamma(R(-1, 4)))) : floatEval('elliptic_k', [m!])), diff: chain(m => div(sub(elliptic_e(m), mul(sub(one, m), elliptic_k(m))), mul(two, m, sub(one, m)))), evalf: num1((z, p) => B.cellip(z, p)[0]) });
def('elliptic_e', { nargs: [1], eval: ([m]) => (m === zero ? div(pi, two) : m === one ? one : floatEval('elliptic_e', [m!])), diff: chain(m => div(sub(elliptic_e(m), elliptic_k(m)), mul(two, m))), evalf: num1((z, p) => (B.creal(z) && B.cmp(z.re, B.ONE) === 0 ? B.C1 : B.cellip(z, p)[1])) });
def('polylog', {
  nargs: [2],
  eval: ([s, z]) => {
    s = s!; z = z!;
    if (z === zero) return zero;
    if (z === one) return zeta(s);
    if (z === none) return neg(dirichlet_eta(s));
    if (s === one) return neg(log(sub(one, z)));
    if (s === two && z === half) return sub(div(sq(pi), int(12)), div(sq(log(two)), two));
    if (isInt(s) && s.p <= 0n && s.p > -30n) { const t = isSym(z) ? z : undefined; let r = div(t ?? z, sub(one, t ?? z)); if (!t) return undefined; for (let i = s.p; i < 0n; i++) r = mul(t, diff(r, t)); return hooks.ops.factor!(hooks.ops.together!(r)); }
    return floatEval('polylog', [s, z]);
  },
  diff: ([s, z], i) => (i === 1 ? div(polylog(sub(s!, one), z!), z!) : undefined),
  evalf: ([s, z], p) => {
    const a = B.toNumber(B.cabs(z!, 53)), w = p + 30;
    if (a <= 0.75) { let r = B.C0, t = z!; for (let k = 1; k < 1e5; k++) { const u = B.cdiv(t, B.cpow(B.cint(k), s!, w), w); r = B.cadd(r, u, w); if (B.cmag(t) < -w - Math.max(0, -B.toNumber(s!.re)) * 20) break; t = B.cmul(t, z!, w); } return r; }
    if (B.creal(s!) && B.isInt(s!.re) && B.sgn(s!.re) > 0) {
      const n = Number(B.floor(s!.re));
      if (a < 1.34 || n > 1) {
        const mu = B.cln(z!, w);
        if (B.toNumber(B.cabs(mu, 53)) < 6) { // expansion about z = 1
          let r = B.C0, t = B.C1, H = B.ZERO;
          for (let k = 1; k < n; k++) H = B.add(H, B.fromRat(1n, BigInt(k), w), w);
          for (let k = 0, quiet = 0; k < 40 * w; k++) {
            if (k === n - 1) { if (!B.cisZero(mu)) r = B.cadd(r, B.cmul(t, B.csub(B.C(H), B.cln(B.cneg(mu), w), w), w), w); }
            else if (n - k > 0) r = B.cadd(r, B.cmul(t, B.czeta(B.cint(n - k), w), w), w);
            else if (n === k || (k - n) % 2) { const m = k - n + 1, b = m === 1 ? rat(-1, 2) : rat(-bernoulliNumber(m).p, bernoulliNumber(m).q * BigInt(m)); r = B.cadd(r, B.cmul(t, B.C(B.fromRat(b.p, b.q, w)), w), w); }
            t = B.cdiv(B.cmul(t, mu, w), B.cint(k + 1), w);
            // zeta(n-k)/k! decays like (2 pi)^-k, so stop on the size of the actual term
            if (k > n && B.cmag(mu) > -Infinity ? k * Math.log2(B.toNumber(B.cabs(mu, 53)) / 6.2831) < -w : B.cisZero(mu)) { if (++quiet > 2) break; }
          }
          // on the cut take the limit from below, as mpmath does
          return B.creal(z!) && a > 1 ? B.C(r.re, B.neg(B.fabs(r.im))) : r;
        }
        // inversion for large |z|
        const li2 = defs.get('polylog')!.evalf!([s!, B.cdiv(B.C1, z!, w)], w)!, tp = B.C(B.ZERO, B.ldexp(B.pi(w), 1)), l = B.cln(B.cneg(z!), w);
        let r = B.C0;
        const x = B.cadd(B.cdiv(l, tp, w), B.C({ m: 1n, e: -1 }), w);
        for (let k = 0; k <= n; k++) { const b = k === 1 ? R(-1, 2) : bernoulliNumber(k); r = B.cadd(r, B.cmul(B.C(B.fromRat(b.p * binom(BigInt(n), BigInt(k)), b.q, w)), B.cpowi(x, BigInt(n - k), w), w), w); }
        r = B.cdiv(B.cmul(r, B.cpowi(tp, BigInt(n), w), w), B.cint(-fact(BigInt(n))), w);
        return B.cadd(r, n & 1 ? li2 : B.cneg(li2), p);
      }
    }
    return undefined;
  },
  is: ([s, z], p) => (p === 'real' && isReal(s!) && isReal(z!) && (compareNum(z!, one) ?? 1) <= 0 ? true : undefined),
});
const lowerEv = (s: BC, z: BC, p: number): BC => { const w = p + 40 + Math.ceil(3 * Math.abs(B.toNumber(z.re))); let t = B.cdiv(B.cpow(z, s, w), s, w), r = t; for (let k = 1; k < 1e5; k++) { t = B.cdiv(B.cmul(t, z, w), B.cadd(s, B.cint(k), w), w); r = B.cadd(r, t, w); if (B.cmag(t) < -w) break; } return B.cmul(r, B.cexp(B.cneg(z), w), p); };
def('lowergamma', { nargs: [2], eval: ([s, x]) => (x === zero ? zero : x === oo ? gamma(s!) : isInt(s!) && s.p > 0n && s.p < 60n ? sub(gamma(s), uppergamma(s, x!)) : same(s!, half) ? mul(sqrt(pi), erf(sqrt(x!))) : floatEval('lowergamma', [s!, x!])), diff: ([s, x], i) => (i === 1 ? mul(exp(neg(x!)), pow(x!, sub(s!, one))) : undefined), evalf: ([s, x], p) => lowerEv(s!, x!, p) });
def('uppergamma', { nargs: [2], eval: ([s, x]) => { s = s!; x = x!; if (x === zero) return isPos(s) ? gamma(s) : undefined; if (x === oo) return zero; if (isInt(s) && s.p > 0n && s.p < 60n) { const n = s.p, t: Expr[] = []; for (let k = 0n; k < n; k++) t.push(mul(rat(fact(n - 1n), fact(k)), pow(x, int(k)))); return expand(mul(exp(neg(x)), add(...t))); } if (same(s, half)) return mul(sqrt(pi), erfc(sqrt(x))); return floatEval('uppergamma', [s, x]); }, diff: ([s, x], i) => (i === 1 ? neg(mul(exp(neg(x!)), pow(x!, sub(s!, one)))) : undefined), evalf: ([s, x], p) => { if (B.creal(s!) && B.isInt(s!.re) && B.sgn(s!.re) <= 0) { const h = B.C({ m: 1n, e: -(p + 20) }), w = 3 * p + 80, g = (s: BC) => B.csub(B.cgamma(s, w), lowerEv(s, x!, w), w); return B.cldexp(B.cadd(g(B.cadd(s!, h, w)), g(B.csub(s!, h, w)), w), -1); } const w = p + 40 + Math.ceil(3 * Math.abs(B.toNumber(x!.re))); return B.csub(B.cgamma(s!, w), lowerEv(s!, x!, w), p); } });
// orthogonal polynomials
type Rec = (n: Expr, x: Expr, a: Expr, b: Expr) => Expr;
const ortho = (name: string, p1: (x: Expr) => Expr, rec: Rec, d: (n: Expr, x: Expr) => Expr) => def(name, {
  nargs: [2],
  eval: ([n, x]) => { if (!isInt(n!) || n.p < 0n || n.p > 300n) return undefined; if (n.p === 0n) return one; const t = x!; let a: Expr = one, b = p1(t); for (let i = 1n; i < n.p; i++) [a, b] = [b, expand(rec(int(i), t, a, b))]; return b; },
  diff: ([n, x], i) => (i ? d(n!, x!) : undefined),
});
const F = (n: string) => (a: Expr, b: Expr) => func(n, a, b);
ortho('legendre', x => x, (n, x, a, b) => div(sub(mul(add(mul(two, n), one), x, b), mul(n, a)), add(n, one)), (n, x) => div(mul(n, sub(mul(x, F('legendre')(n, x)), F('legendre')(sub(n, one), x))), sub(sq(x), one)));
ortho('chebyshevt', x => x, (_, x, a, b) => sub(mul(two, x, b), a), (n, x) => mul(n, F('chebyshevu')(sub(n, one), x)));
ortho('chebyshevu', x => mul(two, x), (_, x, a, b) => sub(mul(two, x, b), a), (n, x) => div(sub(mul(add(n, one), F('chebyshevt')(add(n, one), x)), mul(x, F('chebyshevu')(n, x))), sub(sq(x), one)));
ortho('hermite', x => mul(two, x), (n, x, a, b) => sub(mul(two, x, b), mul(two, n, a)), (n, x) => mul(two, n, F('hermite')(sub(n, one), x)));
ortho('laguerre', x => sub(one, x), (n, x, a, b) => div(sub(mul(sub(add(mul(two, n), one), x), b), mul(n, a)), add(n, one)), (n, x) => div(mul(n, sub(F('laguerre')(n, x), F('laguerre')(sub(n, one), x))), x));

// ---- accumulation bounds -----------------------------------------------------------------------------
def('AccumBounds', { nargs: [2], eval: ([a, b]) => (same(a!, b!) ? a : undefined) });

// ---- relations and logic --------------------------------------------------------------------------------
export const Eq = f2('Eq'), Ne = f2('Ne'), Lt = f2('Lt'), Le = f2('Le'), Gt = f2('Gt'), Ge = f2('Ge');
export const And = (...a: ExprLike[]) => func('And', ...a), Or = (...a: ExprLike[]) => func('Or', ...a), Not = f1('Not');
export const isRel = (e: Expr): e is NamedFunc => e.kind === 'func' && ['Eq', 'Ne', 'Lt', 'Le', 'Gt', 'Ge'].includes(e.name);
export const negated: Record<string, string> = { Eq: 'Ne', Ne: 'Eq', Lt: 'Ge', Ge: 'Lt', Gt: 'Le', Le: 'Gt' };
export const reversed: Record<string, string> = { Eq: 'Eq', Ne: 'Ne', Lt: 'Gt', Gt: 'Lt', Le: 'Ge', Ge: 'Le' };
const eqEval = (a: Expr, b: Expr): boolean | undefined => {
  if (same(a, b)) return a === nan ? false : true;
  if (isInfinite(a) || isInfinite(b)) { if (isInfinite(a) && isInfinite(b)) return false; if (is(isInfinite(a) ? b : a, 'finite')) return false; return undefined; }
  if (a.kind === 'const' && b.kind === 'const' && !isNumeric(a) && !isNumeric(b)) return false;
  const d = sub(a, b), z = is(d, 'zero');
  if (z !== undefined) return z;
  if (isNumeric(d)) { const v = evalfC(d, 40); if (v && !B.cisZero(v)) return false; if (v && hooks.ops.simplify && hooks.ops.simplify(d) === zero) return true; }
  return undefined;
};
def('Eq', { nargs: [2], eval: ([a, b]) => { const r = eqEval(a!, b!); return r === undefined ? undefined : bool(r); } });
def('Ne', { nargs: [2], eval: ([a, b]) => { const r = eqEval(a!, b!); return r === undefined ? undefined : bool(!r); } });
for (const [n, f] of [['Lt', (s: number) => s < 0], ['Le', (s: number) => s <= 0], ['Gt', (s: number) => s > 0], ['Ge', (s: number) => s >= 0]] as const) def(n, {
  nargs: [2],
  eval: ([a, b]) => {
    a = a!; b = b!;
    for (const z of [a, b]) if (z === I || z === zoo || (isNumeric(z) && is(z, 'real') === false)) throw new TypeError(`Invalid comparison of non-real ${z}`);
    const s = compareNum(a, b);
    if (s !== undefined) return bool(f(s));
    if (isInfinite(a) || isInfinite(b)) return undefined;
    const d = sub(a, b);
    if (n === 'Lt' || n === 'Ge') { if (isNonneg(d)) return bool(n === 'Ge'); }
    if (n === 'Gt' || n === 'Le') { if (is(d, 'nonpositive')) return bool(n === 'Le'); }
    return undefined;
  },
});
for (const [n, unit, dom] of [['And', True, False], ['Or', False, True]] as const) def(n, {
  eval: a => {
    const m = new Map<string, Expr>();
    for (const x of a.flatMap(x => (isFunc(x, n) ? [...x.args] : [x]))) { if (x === dom) return dom; if (x !== unit) m.set(x.key, x); }
    for (const x of m.values()) if (m.has(Not(x).key)) return dom;
    if (!m.size) return unit;
    const v = [...m.values()];
    return v.length === 1 ? v[0]! : new Func(n, v.sort(byKey));
  },
});
def('Not', { nargs: [1], eval: ([x]) => (x === True ? False : x === False ? True : isFunc(x!, 'Not') ? x.args[0]! : isRel(x!) ? func(negated[x.name]!, ...x.args) : isFunc(x!, 'And') ? Or(...x.args.map(Not)) : isFunc(x!, 'Or') ? And(...x.args.map(Not)) : undefined) });
def('Xor', { eval: a => { const m = new Map<string, Expr>(); let f = false; for (const x of a) { if (x === True) f = !f; else if (x !== False) { if (m.has(x.key)) m.delete(x.key); else m.set(x.key, x); } } const v = [...m.values()].sort(byKey); if (!v.length) return bool(f); const r = v.length === 1 ? v[0]! : new Func('Xor', v); return f ? Not(r) : v.length === 1 ? r : undefined; } });
def('Implies', { nargs: [2], eval: ([a, b]) => Or(Not(a!), b!) });
def('Equivalent', { nargs: [2], eval: ([a, b]) => Or(And(a!, b!), And(Not(a!), Not(b!))) });

/** Piecewise(Tuple(expr, cond), ...) */
export const Piecewise = (...ps: [ExprLike, ExprLike | boolean][]): Expr => func('Piecewise', ...ps.map(([e, c]) => tuple(S(e), typeof c === 'boolean' ? bool(c) : S(c))));
def('Piecewise', {
  eval: a => {
    const out: Expr[] = [];
    for (const p of a) {
      const [e, c] = p.args as [Expr, Expr];
      if (c === False) continue;
      const last = out[out.length - 1];
      if (last && same(last.args[0]!, e)) { out[out.length - 1] = tuple(e, Or(last.args[1]!, c)); if (c === True) break; continue; }
      if (isFunc(e, 'Piecewise') && c === True) { out.push(...e.args); break; }
      out.push(p);
      if (c === True) break;
    }
    if (!out.length) return nan;
    if (out[0]!.args[1] === True) return out[0]!.args[0]!;
    return new Func('Piecewise', out);
  },
  is: (a, p) => { const r = a.map(t => is(t.args[0]!, p)); return r.every(x => x === true) ? true : r.every(x => x === false) ? false : undefined; },
});
def('Subs', { nargs: [3], eval: ([e, v, p]) => { const r = has(e!, 'Derivative') && p!.kind !== 'sym' ? undefined : subs(e!, v!, p!); return r; } });

// ---- function specific expansion ---------------------------------------------------------------------------
hooks.ops.expandTrigNode = (e: Func): Expr => {
  const x = e.args[0];
  if (!x || e.args.length !== 1 || !x.free.size) return e;
  const lim = e.name.startsWith('tan') || e.name === 'cot' ? 6n : 40n; // quotients swell much faster
  const split = (): [Expr, Expr] | undefined => {
    // the expansion grows exponentially: leave long sums and large multiples alone
    if (isAdd(x)) return x.args.length > 6 || x.args.some(t => { const [c] = coeffMul(t); return t.free.size > 0 && isInt(c) && babs(c.p) > (lim < 12n ? lim : 12n); }) ? undefined : [x.args[0]!, add(...x.args.slice(1))];
    const [c, r] = coeffMul(x);
    if (isInt(c) && c.p > 1n && c.p <= lim) return [mul(int(c.p - 1n), r), r];
    return undefined;
  };
  const s = split();
  if (!s) return e;
  if (!isAdd(x) && (e.name === 'sinh' || e.name === 'cosh')) { // multiple angles through Chebyshev polynomials
    const [n, r] = coeffMul(x), c = tuple(r), T = (k: string, m: Expr) => subs(func(k, m, c), c, cosh(r));
    return e.name === 'cosh' ? T('chebyshevt', n) : mul(sinh(r), T('chebyshevu', sub(n, one)));
  }
  const [a, b] = s, X = (n: string, y: Expr) => hooks.ops.expandTrigNode!(func(n, y));
  switch (e.name) {
    case 'sin': return expand(add(mul(X('sin', a), X('cos', b)), mul(X('cos', a), X('sin', b))));
    case 'cos': { const [c, r] = coeffMul(x); if (isInt(c) && !isAdd(x)) return subs(func('chebyshevt', c, r.kind === 'sym' ? r : tuple(r)), r.kind === 'sym' ? r : tuple(r), cos(r)); return expand(sub(mul(X('cos', a), X('cos', b)), mul(X('sin', a), X('sin', b)))); }
    case 'tan': { const p = X('tan', a), q = X('tan', b); return hooks.ops.cancel!(div(add(p, q), sub(one, mul(p, q)))); }
    case 'cot': { const p = X('cot', a), q = X('cot', b); return hooks.ops.cancel!(div(sub(mul(p, q), one), add(p, q))); }
    case 'sinh': return expand(add(mul(X('sinh', a), X('cosh', b)), mul(X('cosh', a), X('sinh', b))));
    case 'cosh': return expand(add(mul(X('cosh', a), X('cosh', b)), mul(X('sinh', a), X('sinh', b))));
    case 'tanh': { const p = X('tanh', a), q = X('tanh', b); return hooks.ops.cancel!(div(add(p, q), add(one, mul(p, q)))); }
  }
  return e;
};
hooks.ops.expandFuncNode = (e: Func): Expr => {
  const x = e.args[0]!;
  const shift = (y: Expr): [Expr, bigint] | undefined => { if (!isAdd(y) || !isInt(y.args[0]!)) return undefined; const n = y.args[0].p; return babs(n) <= 50n ? [sub(y, int(n)), n] : undefined; };
  const prod = (b: Expr, n: bigint): Expr => { let r: Expr = one; if (n > 0n) for (let i = 0n; i < n; i++) r = mul(r, add(b, int(i))); else for (let i = 1n; i <= -n; i++) r = div(r, sub(b, int(i))); return r; };
  switch (e.name) {
    case 'gamma': { const s = shift(x); return s ? mul(gamma(s[0]), prod(s[0], s[1])) : e; }
    case 'factorial': { const s = shift(x); return s ? mul(factorial(s[0]), prod(add(s[0], one), s[1])) : e; }
    case 'polygamma': { const s = shift(e.args[1]!); if (!s || !isInt(x)) return e; const n = x.p, c = int((n & 1n ? -1n : 1n) * fact(n)); let r = polygamma(x, s[0]); for (let i = 0n; i < s[1]; i++) r = add(r, mul(c, pow(add(s[0], int(i)), int(-n - 1n)))); for (let i = 1n; i <= -s[1]; i++) r = sub(r, mul(c, pow(sub(s[0], int(i)), int(-n - 1n)))); return r; }
    case 'harmonic': { const s = shift(x); if (!s) return e; const m = e.args[1] ?? one; let r = harmonic(s[0], ...(e.args[1] ? [m] as const : [])); for (let i = 1n; i <= s[1]; i++) r = add(r, pow(add(s[0], int(i)), neg(m))); for (let i = 0n; i < -s[1]; i++) r = sub(r, pow(sub(s[0], int(i)), neg(m))); return r; }
    case 'binomial': { const k = e.args[1]!; if (isInt(k) && k.p > 0n && k.p < 100n) return div(func('FallingFactorial', x, k), int(fact(k.p))); return e; }
    case 'beta': return div(mul(gamma(x), gamma(e.args[1]!)), gamma(add(x, e.args[1]!)));
  }
  return e;
};
export { ncmp, nmul, addTerms, baseExp, mulFactors, Const, Mul };
