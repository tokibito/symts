/** Inputs for which SymPy 1.14.0 gives a wrong, malformed or missing result (docs/SYMPY_DIFFERENCES.md). */
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { evaluate, format, isZeroExpr, lambdify, type Expr } from '../src/index.ts';
import { quadSplit } from '../src/numeric.ts';

const ev = (s: string) => evaluate(s) as Expr;
const is = (s: string, want: string) => { const g = ev(s); assert.ok(isZeroExpr(g.sub(ev(want))), `${s}: got ${g}, want ${want}`); };
/** Closed form agrees with an independent numerical integration. */
function integral(f: string, a: string, b: string, want: string) {
  const r = ev(`integrate(${f}, (x, ${a}, ${b}))`), lo = ev(a).toNumber(), hi = ev(b).toNumber();
  assert.ok(!r.has('Integral'), `${f} was not integrated`);
  assert.ok(isZeroExpr(r.sub(ev(want))), `${f}: got ${r}, want ${want}`);
  const [v] = quadSplit(lambdify('x', ev(f)), lo, hi, Array.from({ length: 200 }, (_, i) => lo + ((hi - lo) * i) / 200));
  assert.ok(Math.abs(r.toNumber() - v) < 1e-6, `${f}: ${r} is not ${v}`);
}
test('definite integrals of |f| over several sign changes (SymPy: 2 + 2*sqrt(2))', () => integral('Abs(sin(x)+cos(x))', '-pi', 'pi', '4*sqrt(2)'));
test('sqrt(cos(x)**2) over a full period (SymPy: 2)', () => integral('sqrt(cos(x)**2)', '-pi', 'pi', '4'));
test('Max(sin(x), 0) over a full period (SymPy: 0)', () => integral('Max(sin(x),0)', '-pi', 'pi', '2'));
test('step functions are integrated', () => { integral('floor(x)', '0', '3', '3'); integral('Mod(x,1)', '0', '3', '3/2'); integral('acos(cos(x))', '-pi', '3*pi', '2*pi**2'); });
test('integrands SymPy leaves unevaluated', () => { integral('sqrt(1+cos(x))', '0', '2*pi', '4*sqrt(2)'); integral('sqrt(1-sin(x))', '0', 'pi', '4*sqrt(2)-4'); is('integrate(sqrt(tan(x)), (x, 0, pi/2))', 'pi/sqrt(2)'); });
test('jumps of the antiderivative are compensated', () => { integral('1/(1+sin(x)**2)', '0', '2*pi', 'sqrt(2)*pi'); integral('1/(2+sin(x))', '0', '4*pi', '4*pi/sqrt(3)'); });
test('divergent integrals are reported', () => { assert.equal(format(ev('integrate(1/x**2,(x,-1,1))')), 'oo'); assert.equal(format(ev('integrate(1/x,(x,-1,1))')), 'nan'); assert.equal(format(ev('integrate(1/(x**3+x+3),(x,-3,3))')), 'nan'); });
test('a pole inside a symbolic summation range is not ignored', () => {
  const r = evaluate('summation(1/((k-2)*(k-3)),(k,1,n))') as Expr; // SymPy: -1/2 - 1/(n - 2) for every n
  assert.equal(format(r.subs('n', 5)), 'zoo'); assert.equal(format(r.subs('n', 1)), '1/2');
});
test('oscillating limits (SymPy: oo*sign(AccumBounds(-1, 1)) / exception)', () => { assert.equal(format(ev('limit(exp(x)*sin(x),x,oo)')), 'AccumBounds(-oo, oo)'); assert.equal(format(ev('limit((-1)**x/x,x,oo)')), '0'); });
test('absolute value equations with ordinary symbols (SymPy: NotImplementedError)', () => { assert.equal(format(evaluate('solve(Abs(x)-1,x)')), '[-1, 1]'); assert.equal(format(evaluate('solveset(Abs(x-1)+Abs(x+1)-2,x)')), 'Interval(-1, 1)'); });
test('identities are not reported as unsolvable (SymPy: [])', () => { assert.throws(() => evaluate('solve(sqrt(x**2)-x,x)'), /whole region/); assert.throws(() => evaluate('solve(x/x-1,x)'), /every value/); });
test('removable singularities and poles are excluded', () => { assert.equal(format(evaluate('solve((x**2-1)/(x-1),x)')), '[-1]'); });
test('nested radicals are simplified by simplify', () => is('simplify(sqrt(5+2*sqrt(6)))', 'sqrt(2)+sqrt(3)'));
test('infinite products', () => { assert.equal(format(ev('product(1-1/k**2,(k,2,oo))')), '1/2'); assert.equal(format(ev('product(1+1/k,(k,1,oo))')), 'oo'); });
test('derivatives of Abs, sign and floor', () => { assert.equal(format(ev('diff(Abs(x),x)')), 'sign(x)'); assert.equal(format(ev('diff(floor(x),x)')), '0'); });
test('three real roots are given in real form', () => { const r = evaluate('solve(x**3-3*x+1,x)') as Expr[]; assert.equal(r.length, 3); for (const z of r) assert.ok(!z.has(evaluate('I') as Expr) && Number.isFinite(z.toNumber())); });
test('parsing never runs code', () => { for (const s of ['__import__("os").system("x")', 'process.exit(1)', 'constructor.constructor("return 1")()', 'x.__proto__']) assert.throws(() => evaluate(s)); for (const n of ['toString', 'constructor', 'hasOwnProperty', '__proto__']) { assert.equal(String(evaluate(`${n}(x)`)), `${n}(x)`); assert.equal(String(evaluate(`sin(${n}(x))`)), `sin(${n}(x))`); evaluate(`latex(${n}(x))`); } });
