/** symts: SymPy-compatible symbolic mathematics for TypeScript. */
export { withTimeLimit, TimeLimitError, Expr, Rat, Flt, Const, Sym, Add, Mul, Pow, Func, S, symbol, symbols, dummy, int, rat, float, add, sub, mul, div, neg, pow, sqrt, cbrt, root, exp, func, pi, E, I, oo, zoo, nan, EulerGamma, Catalan, GoldenRatio, True, False, EmptySet, Reals, Integers, Complexes, Naturals, Naturals0, Rationals, expand, fraction, preorder, tuple } from './core.ts';
export type { ExprLike, Assumptions, Prop, Tri, ExpandHints, FuncDef } from './core.ts';
import { derivative, diffN, S, type Expr, type ExprLike } from './core.ts';
/** diff(f, x), diff(f, x, 2), diff(f, x, y) */
export const diff = (f: ExprLike, ...v: ExprLike[]): Expr => diffN(S(f), v.map(S));
/** Unevaluated derivative. */
export const Derivative = (f: ExprLike, ...v: ExprLike[]): Expr => derivative(S(f), v.map(S));
export { N, isZeroExpr } from './evalf.ts';
export { sin, cos, tan, cot, sec, csc, asin, acos, atan, acot, asec, acsc, atan2, sinh, cosh, tanh, coth, sech, csch, asinh, acosh, atanh, acoth, log, ln, Abs, sign, re, im, conjugate, arg, floor, ceiling, frac, Mod, Max, Min, Heaviside, DiracDelta, KroneckerDelta, factorial, gamma, loggamma, polygamma, digamma, beta, binomial, factorial2, subfactorial, RisingFactorial, FallingFactorial, fibonacci, lucas, bernoulli, euler, catalan, harmonic, bell, erf, erfc, erfi, zeta, LambertW, Ei, li, Si, Ci, Shi, Chi, fresnels, fresnelc, besselj, bessely, besseli, besselk, elliptic_k, elliptic_e, polylog, uppergamma, lowergamma, dirichlet_eta, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Not, Piecewise } from './functions.ts';
export { str, latex } from './printer.ts';
export { parse, sympify, ParseError } from './parser.ts';
export type { ParseOptions } from './parser.ts';
export { factor, factorList, sqfList, cancel, together, apart, collect, gcd, lcm, degree, allCoeffs, pdiv, quo, rem, resultant, discriminant, groebner, asFrac, NotPolynomial } from './polys.ts';
export { polyRoots, nroots, realRoots } from './roots.ts';
export { simplify, trigsimp, powsimp, logcombine, expandLogs, radsimp, sqrtdenest, gammasimp, nsimplify, rewrite, countOps } from './simplify.ts';
export { limit, series, residue, Order, removeO, LimitError, NoSeries } from './series.ts';
export { integrate, Integral, integrationSettings } from './integrate.ts';
export type { Limits } from './integrate.ts';
export { lambdify, nsolve } from './numeric.ts';
export { summation, Sum, product, Product, isConvergent } from './sums.ts';
export { solve, solveSystem, linsolve, solveset, solveInequality, reduceInequalities, rsolveCoeffs, SolveError } from './solve.ts';
export type { Solution, Family } from './solve.ts';
export { Interval, FiniteSet, Union, Intersection, Complement, contains, measure, asRelational } from './sets.ts';
export { Matrix, ShapeError, eye, zeros, ones, diag, hessian, jacobian, wronskian, gramSchmidt } from './matrices.ts';
export { dsolve, checkodesol, dsolveSystem, OdeError } from './dsolve.ts';
export type { OdeOptions } from './dsolve.ts';
export { laplaceTransform, inverseLaplaceTransform, fourierSeries } from './transforms.ts';
export { isprime, nextprime, prevprime, prime, primepi, primerange, factorint, primefactors, divisors, divisorCount, divisorSigma, totient, mobius, igcd, ilcm, igcdex, modInverse, powerMod, jacobiSymbol, crt, nOrder, primitiveRoot, sqrtMod, continuedFraction, partition, stirling } from './ntheory.ts';
export { simplifyLogic, toCNF, toDNF, satisfiable, truthTable } from './logic.ts';
export { evaluate, Session, format, toLatex, commands } from './engine.ts';
export { toMathML } from './mathml.ts';
export type { Value, EvaluateOptions } from './engine.ts';
