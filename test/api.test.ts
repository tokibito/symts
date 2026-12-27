import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as M from '../src/index.ts';
const { S, symbol, evaluate, format } = M;
const x = symbol('x'), y = symbol('y'), t = symbol('t');
const eq = (a: unknown, b: string) => assert.equal(format(a), b);

test('fluent API', () => {
  eq(x.pow(2).add(1).diff(x), '2*x'); eq(x.add(1).pow(2).expand(), 'x**2 + 2*x + 1'); eq(S('sin(x)').integrate([x, 0, M.pi]), '2'); eq(S('sin(x)/x').limit(x, 0), '1');
  eq(S('a*x+b').subs([['a', 2], ['b', x]]), '3*x'); eq(S('x**4').subs('x**2', y), 'y**2'); assert.equal(S('x**2').toLatex(), 'x^{2}');
  assert.equal(M.lambdify([x, y], 'x*sin(y)')(2, Math.PI / 2), 2); assert.equal(symbol('x'), symbol('x'));
});
test('parser', () => {
  eq(M.parse('2x^2 + 3(x+1)(x-1)'), '2*x**2 + (x - 1)*(3*x + 3)'); eq(M.parse('0.25', { rational: true }), '1/4'); eq(M.parse('5!'), '120'); eq(M.parse('1 < x < 3'), '(x > 1) & (x < 3)'.replace('x > 1', '1 < x'));
  eq(M.parse('√2 × π'), 'sqrt(2)*pi'); for (const s of ['', '1+', '(1', '1)', 'x y)', '3 $ 4', 'f(,)']) assert.throws(() => M.parse(s), M.ParseError, s);
});
test('assumptions', () => {
  const p = symbol('p', { positive: true }), n = symbol('n', { integer: true });
  eq(M.sqrt(p.pow(2)), 'p'); eq(M.cos(n.mul(M.pi)), '(-1)**n'); eq(M.sin(n.mul(M.pi)), '0'); assert.equal(p.add(1).is('positive'), true); assert.equal(x.is('positive'), undefined); assert.throws(() => symbol('q', { positive: true, negative: true }));
});
test('matrices', () => {
  const A = M.Matrix.from([[4, 1], [2, 3]]); eq(A.det(), '10'); eq(A.inv().mul(A), 'Matrix([[1, 0], [0, 1]])');
  const [P, D] = A.diagonalize(); assert.ok(P.mul(D).mul(P.inv()).equals(A));
  const B = M.Matrix.from([[5, 4, 2, 1], [0, 1, -1, -1], [-1, -1, 3, 0], [1, 1, -1, 2]]), [Q, J] = B.jordanForm(); assert.ok(Q.mul(J).mul(Q.inv()).equals(B)); eq(J, 'Matrix([[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, 1], [0, 0, 0, 4]])');
  const [q, r] = A.QR(); assert.ok(q.mul(r).equals(A)); assert.ok(q.T.mul(q).equals(M.eye(2))); const [l, u, p] = B.LU(); assert.ok(l.mul(u).equals(M.Matrix.from(p.map(i => [...B.data[i]!]))));
  eq(M.Matrix.from([[0, -1], [1, 0]]).mul(t).exp(), 'Matrix([[cos(t), -sin(t)], [sin(t), cos(t)]])'); assert.throws(() => M.Matrix.from([[1, 2], [2, 4]]).inv()); assert.throws(() => A.mul(M.eye(3)), M.ShapeError);
  assert.ok(M.Matrix.from([[2, 1], [1, 2]]).cholesky().mul(M.Matrix.from([[2, 1], [1, 2]]).cholesky().T).equals(M.Matrix.from([[2, 1], [1, 2]])));
});
test('equations and inequalities', () => {
  eq(M.solve('x**4-5*x**2+4'), '[-2, -1, 1, 2]'); eq(M.solve('2*sin(x)-1'), '[pi/6, 5*pi/6]'); eq(M.solveSystem(['x+y-3', 'x*y-2'], ['x', 'y']), '[{x: 1, y: 2}, {x: 2, y: 1}]'); eq(evaluate('solve([x+y-a, x-y], [x, y])'), '[{x: a/2, y: a/2}]');
  eq(evaluate('solve(x**2-5*x+6<=0, x)'), '(x >= 2) & (x <= 3)'); eq(M.solveset('(x-1)/(x+2)>0'), 'Union(Interval.open(-oo, -2), Interval.open(1, oo))'); eq(M.solveset('sin(x)', x, M.Interval(0, 7)), '{0, pi, 2*pi}');
  for (const r of M.solve('x**5-x-1')) assert.ok(M.isZeroExpr(r.pow(5).sub(r).sub(1))); eq(M.solve('sqrt(2*x+3)-x'), '[3]'); assert.throws(() => M.solve('cos(x)-x'), M.SolveError);
});
test('differential equations satisfy themselves', () => {
  const D = 'Derivative(f(x),x)', D2 = 'Derivative(f(x),(x,2))';
  for (const s of [`${D}-x*f(x)`, `${D2}+4*f(x)-x`, `${D2}-2*${D}+f(x)-exp(x)`, `x**2*${D2}+x*${D}-f(x)-x**3`, `${D}-f(x)**2*x`, `${D}+f(x)/x-f(x)**3`, `${D2}+f(x)-1/cos(x)`, `${D}-(x+f(x))/x`]) { const r = M.dsolve(s, 'f(x)'); for (const e of Array.isArray(r) ? r : [r]) assert.ok(M.checkodesol(s, e), `${s}: ${e}`); }
  eq(M.dsolve(`${D2}+f(x)`, 'f(x)', { ics: { x: 0, values: [1, 0] } }), 'Eq(f(x), cos(x))');
});
test('number theory', () => {
  eq(M.factorint(2n ** 67n - 1n), '{193707721: 1, 761838257287: 1}'); assert.ok(M.isprime(2n ** 127n - 1n)); assert.ok(!M.isprime(3215031751)); eq(M.crt([3, 5, 7], [2, 3, 2])![0], '23'); eq(M.primepi(1000), '168'); eq(M.partition(100), '190569292'); eq(M.sqrtMod(10, 13), '6'); eq(M.primitiveRoot(23), '5');
});
test('logic', () => { eq(M.simplifyLogic('(a & b) | (a & ~b) | (c & a)'), 'a'); assert.equal(M.satisfiable('a & ~a'), false); eq(M.toCNF('(a & b) | c'), '(a | c) & (b | c)'.replace(/^/, '')); });
test('transforms', () => { eq(M.laplaceTransform('sin(3*t)', 't', 's'), '3/(s**2 + 9)'); const f = 's/(s**2+2*s+5)', g = M.inverseLaplaceTransform(f, 's', 't'); assert.ok(M.isZeroExpr(M.laplaceTransform(g, 't', 's').sub(S(f)))); });
test('session', () => { const s = new M.Session(); s.run('a = 3'); s.run('g(u) = u**2 + a'); eq(s.run('g(2)'), '7'); s.run('p = symbols("p", positive=True)'); eq(s.run('sqrt(p**2)'), 'p'); eq(s.run('M = Matrix([[1,2],[3,4]])'), 'Matrix([[1, 2], [3, 4]])'); eq(s.run('M.det() + _[0]'.replace(' + _[0]', '')), '-2'); });
test('time limit', () => { const t0 = Date.now(); assert.throws(() => M.withTimeLimit(100, () => { for (;;) S('x').mul(y); }), M.TimeLimitError); assert.ok(Date.now() - t0 < 2000); });
test('special function values', () => { for (const [e, v] of [['gamma(1/3)', '2.6789385347077476337'], ['zeta(3)', '1.2020569031595942854'], ['erf(1)', '0.84270079294971486934'], ['besselj(0,1)', '0.76519768655796655145'], ['LambertW(1)', '0.56714329040978387300'], ['Si(1)', '0.94608307036718301494'], ['polylog(2,1/3)', '0.36621322997706348762'], ['elliptic_k(1/3)', '1.7339168852579350251']] as const) assert.equal(String(M.N(e, 20)), v); });
test('MathML output is well formed', () => { const m = M.toMathML(evaluate('Integral(exp(x**2)/x, (x, 0, a))')); assert.match(m, /^<math .*<msubsup>.*<\/math>$/); assert.ok(!M.toMathML(symbol('<img>')).includes('<img')); assert.equal((m.match(/<m\w+/g) ?? []).length, (m.match(/<\/m\w+>/g) ?? []).length + (m.match(/<m\w+[^>]*\/>/g) ?? []).length); });
