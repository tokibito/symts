/** Randomised checks: transformations must not change the value of an expression. */
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { type Expr, N, cancel, diff, expand, factor, float, int, integrate, isZeroExpr, lambdify, logcombine, nan, oo, parse, powsimp, radsimp, rat, simplify, symbol, together, tuple, zoo } from '../src/index.ts';
import { samplePoint, zeroAt } from '../src/evalf.ts';
import { quadSplit } from '../src/numeric.ts';

let sd = 20240601;
const R = () => { sd = (Math.imul(sd, 1664525) + 1013904223) >>> 0; return sd / 4294967296; }, ri = (a: number, b: number) => a + Math.floor(R() * (b - a + 1));
const x = symbol('x'), y = symbol('y'), fns = ['sin', 'cos', 'exp', 'log', 'sqrt', 'tan', 'sinh', 'cosh', 'atan', 'Abs'];
function gen(d: number): Expr {
  const r = R();
  if (d <= 0 || r < 0.2) return r < 0.09 ? int(ri(-3, 4)) : R() < 0.6 ? x : R() < 0.7 ? y : rat(ri(-3, 3), ri(1, 4));
  if (r < 0.45) return gen(d - 1).add(gen(d - 1));
  if (r < 0.7) return gen(d - 1).mul(gen(d - 1));
  if (r < 0.8) return gen(d - 1).pow(ri(-2, 3));
  return parse(`${fns[ri(0, fns.length - 1)]}(u)`, { locals: { u: gen(d - 1) } });
}
const ops: [string, (e: Expr) => Expr][] = [['simplify', simplify], ['expand', e => expand(e)], ['expand trig', e => expand(e, { trig: true })], ['factor', e => factor(e)], ['cancel', e => cancel(e)], ['together', e => together(e)], ['powsimp', e => powsimp(e)], ['radsimp', e => radsimp(e)], ['logcombine', e => logcombine(e)], ['print/parse', e => parse(String(e))]];
test('algebraic transformations preserve the value on the complex plane', () => {
  for (let i = 0; i < 600; i++) {
    const e = gen(3); if ([nan, zoo, oo].some(k => e.has(k))) continue;
    for (const [name, f] of ops) { const g = f(e), d = e.sub(g); for (let k = 0; k < 3; k++) assert.notEqual(zeroAt(d, samplePoint(tuple(e, g))), false, `${name}: ${e} -> ${g}`); }
  }
});
test('integrate inverts diff', () => {
  for (const s of ['x*exp(x)*sin(x)', 'x**3/(x**4+1)', '1/(x**3+1)', '1/(x**4+x**2+1)', 'x**2*atan(x)', 'log(x)**2*x', 'sqrt(x**2+1)*x**2', '1/(x*sqrt(x**2+4))', 'sin(x)**4*cos(x)**3', '1/(3+5*cos(x))', 'exp(x)/(1+exp(2*x))', 'sqrt(1+sqrt(x))', 'x*asin(x)', 'tan(x)**3', 'exp(-x**2)*x**2', 'sin(x)/x**3', '(x**3+1)/(x**2*(x**2+4)**2)', 'sqrt(tan(x))', 'x/(exp(x)+1)', 'cosh(x)*x**2'])
    { const f = parse(s), F = integrate(f, x); assert.ok(!F.has('Integral'), `${s} not integrated`); assert.notEqual(isZeroExpr(diff(F, x).sub(f), true), false, `d/dx ${F} != ${s}`); }
});
test('definite integrals agree with quadrature', () => {
  const A = ['x', 'sin(x)', 'exp(-x)', '1/(x+2)', 'sqrt(x+1)', '1/(x**2+1)', 'log(x+3)', 'atan(x)', '1/(2+cos(x))', 'Abs(sin(x))', 'Max(x,1/2)', 'sign(x-1)', 'x**3', 'tan(x)']; let done = 0;
  for (const p of A) for (const q of A.slice(0, 5)) { const f = parse(`${p}*${q}`), r = integrate(f, [x, 0, 3]), h = lambdify(x, f); if (r.has('Integral')) continue; const w = r.toNumber(), [v, e] = quadSplit(h, 0, 3, [0.5, 1, Math.PI / 2]); if (!Number.isFinite(w)) { assert.ok(e > 1e-6 || !Number.isFinite(v) || p === 'tan(x)', `${f}: ${r} vs ${v}`); continue; } if (e < 1e-6) { assert.ok(Math.abs(w - v) < 1e-6 * (1 + Math.abs(v)), `${f}: ${r} = ${w}, quadrature ${v}`); done++; } }
  assert.ok(done > 45, `only ${done} integrals evaluated`);
});
test('false identities are rejected', () => { for (const s of ['log(x)+log(y)-log(x*y)', 'sqrt(x**2)-x', 'x+sqrt(x**2)', 'log(exp(x))-x', 'atan(tan(x))-x', 'sqrt(x*y)-sqrt(x)*sqrt(y)', 'acos(cos(x))-x', 'Heaviside(x)', 'sqrt(exp(x))-exp(x/2)']) assert.notEqual(simplify(s), int(0), s); });
test('vanishing on part of the integers is not zero', () => { const L = { n: symbol('n', { integer: true }), k: symbol('k', { integer: true }) }; for (let i = 0; i < 40; i++) assert.notEqual(isZeroExpr(parse('binomial(n,n-k)', { locals: L })), true); });
test('float arithmetic keeps its precision', () => { assert.equal(String(float('0.1').add(float('0.2'))), '0.300000000000000'); assert.equal(String(N('pi', 50)), '3.1415926535897932384626433832795028841971693993751'); assert.equal(String(N('sin(10**30)', 20)), '-0.090116901912138058030'); });
