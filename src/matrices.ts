/** Dense matrices with exact expression entries. */
import * as B from './bigfloat.ts';
import {
  type Expr, type ExprLike, type Rat, type Sym, S, I, add, addTerms, compareNum, diffN, div, dummy, exp, expand, func, hooks, int, inv, is, isInfinite, isInt, isNeg, isNumeric, isRat, mul, neg, one, pow, same, sqrt, sub, subs, two, zero, half,
} from './core.ts';
import { evalfC, isZeroExpr } from './evalf.ts';
import { Abs, conjugate, factorial } from './functions.ts';
import { type UP, asFrac, cancel, factor, uExpr } from './polys.ts';
import { numericRoots, polyRoots } from './roots.ts';
import { norm, rref } from './linalg.ts';
import { countOps, radsimp, simplify, sqrtdenest } from './simplify.ts';
import { latex, str } from './printer.ts';

export class ShapeError extends RangeError {}
const ex = (e: Expr) => expand(e, { log: false, powerBase: false });
const clean = (e: Expr): Expr => { if (isRat(e) || !e.args.length) return e; if (isNumeric(e)) { const r = sqrtdenest(radsimp(ex(e))); return isZeroExpr(r) ? zero : r; } const c = cancel(e); return countOps(c) <= countOps(e) ? c : ex(e); };
export class Matrix {
  readonly rows: number;
  readonly cols: number;
  readonly data: readonly (readonly Expr[])[];
  constructor(d: readonly (readonly ExprLike[])[], cols?: number) {
    this.data = d.map(r => r.map(S)); this.rows = d.length; this.cols = d[0]?.length ?? cols ?? 0;
    if (this.data.some(r => r.length !== this.cols)) throw new ShapeError('rows have different lengths');
  }
  static from(d: readonly ExprLike[] | readonly (readonly ExprLike[])[]): Matrix { return Array.isArray(d[0]) ? new Matrix(d as ExprLike[][]) : new Matrix((d as ExprLike[]).map(x => [x])); }
  static build(r: number, c: number, f: (i: number, j: number) => ExprLike): Matrix { return new Matrix(Array.from({ length: r }, (_, i) => Array.from({ length: c }, (_, j) => f(i, j))), c); }
  static eye(n: number): Matrix { return Matrix.build(n, n, (i, j) => (i === j ? one : zero)); }
  static zeros(r: number, c = r): Matrix { return Matrix.build(r, c, () => zero); }
  static ones(r: number, c = r): Matrix { return Matrix.build(r, c, () => one); }
  static diag(...d: (ExprLike | Matrix)[]): Matrix { const b = d.map(x => (x instanceof Matrix ? x : new Matrix([[x]]))), n = b.reduce((s, m) => s + m.rows, 0), c = b.reduce((s, m) => s + m.cols, 0), r = Array.from({ length: n }, () => Array<Expr>(c).fill(zero)); let i = 0, j = 0; for (const m of b) { m.data.forEach((row, p) => row.forEach((x, q) => { r[i + p]![j + q] = x; })); i += m.rows; j += m.cols; } return new Matrix(r, c); }
  static hstack(...m: Matrix[]): Matrix { if (m.some(x => x.rows !== m[0]!.rows)) throw new ShapeError('row counts differ'); return new Matrix(m[0]!.data.map((_, i) => m.flatMap(x => [...x.data[i]!]))); }
  static vstack(...m: Matrix[]): Matrix { return new Matrix(m.flatMap(x => x.data.map(r => [...r]))); }
  get shape(): [number, number] { return [this.rows, this.cols]; }
  get isSquare() { return this.rows === this.cols; }
  at(i: number, j: number): Expr { const r = this.data[i < 0 ? i + this.rows : i]?.[j < 0 ? j + this.cols : j]; if (!r) throw new RangeError('matrix index out of range'); return r; }
  get(k: ExprLike, j?: ExprLike): Expr { const a = Number((S(k) as Rat).p); return j === undefined ? this.at(Math.floor(a / this.cols), a % this.cols) : this.at(a, Number((S(j) as Rat).p)); }
  row(i: number): Matrix { return new Matrix([this.data[i]!]); }
  col(j: number): Matrix { return new Matrix(this.data.map(r => [r[j]!])); }
  map(f: (e: Expr, i: number, j: number) => ExprLike): Matrix { return new Matrix(this.data.map((r, i) => r.map((x, j) => f(x, i, j))), this.cols); }
  flat(): Expr[] { return this.data.flat(); }
  private zip(o: Matrix, f: (a: Expr, b: Expr) => Expr): Matrix { if (!(o instanceof Matrix) || o.rows !== this.rows || o.cols !== this.cols) throw new ShapeError(`shapes ${this.shape} and ${o.shape} do not match`); return this.map((x, i, j) => f(x, o.data[i]![j]!)); }
  add(o: Matrix): Matrix { return this.zip(o, (a, b) => add(a, b)); }
  sub(o: Matrix): Matrix { return this.zip(o, sub); }
  neg(): Matrix { return this.map(neg); }
  mul(o: Matrix | ExprLike): Matrix {
    if (!(o instanceof Matrix)) { const k = S(o); return this.map(x => mul(k, x)); }
    if (this.cols !== o.rows) throw new ShapeError(`cannot multiply ${this.rows}x${this.cols} by ${o.rows}x${o.cols}`);
    return Matrix.build(this.rows, o.cols, (i, j) => add(...this.data[i]!.map((x, k) => mul(x, o.data[k]![j]!))));
  }
  rmul(k: ExprLike): Matrix { return this.mul(k); }
  div(k: ExprLike | Matrix): Matrix { return k instanceof Matrix ? this.mul(k.inv()) : this.mul(inv(S(k))); }
  private sq() { if (!this.isSquare) throw new ShapeError('matrix must be square'); }
  /** Integer, rational or symbolic power. */
  pow(n0: ExprLike): Matrix {
    this.sq(); const n = S(n0);
    if (!isInt(n)) return this.apply(z => pow(z, n), (z, k) => { let c: Expr = one; for (let i = 0; i < k; i++) c = div(mul(c, sub(n, int(i))), int(i + 1)); return mul(c, pow(z, sub(n, int(k)))); });
    let k = n.p < 0n ? -n.p : n.p, b: Matrix = n.p < 0n ? this.inv() : this, r = Matrix.eye(this.rows);
    while (k) { if (k & 1n) r = r.mul(b).map(ex); k >>= 1n; if (k) b = b.mul(b).map(ex); }
    return r;
  }
  get T(): Matrix { return this.transpose(); }
  transpose(): Matrix { return Matrix.build(this.cols, this.rows, (i, j) => this.data[j]![i]!); }
  get H(): Matrix { return this.transpose().map(conjugate); }
  trace(): Expr { this.sq(); return add(...this.data.map((r, i) => r[i]!)); }
  /** Determinant: fraction-free elimination, or cofactors for small symbolic matrices. */
  det(): Expr {
    this.sq(); const n = this.rows;
    if (n === 0) return one;
    if (n === 1) return this.data[0]![0]!;
    const rational = this.flat().every(isRat);
    if (!rational && n <= 4) { const go = (rows: number[], c: number): Expr => (rows.length === 1 ? this.data[rows[0]!]![c]! : add(...rows.map((r, i) => { const x = this.data[r]![c]!; return x === zero ? zero : mul(int(i % 2 ? -1 : 1), x, go(rows.filter(q => q !== r), c + 1)); }))); return ex(go(Array.from({ length: n }, (_, i) => i), 0)); }
    const a = this.data.map(r => r.map(norm)); let sg = 1, prev: Expr = one;
    for (let k = 0; k < n - 1; k++) {
      if (a[k]![k] === zero) { const p = a.findIndex((r, i) => i > k && r[k] !== zero); if (p < 0) return zero; [a[k], a[p]] = [a[p]!, a[k]!]; sg = -sg; }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) a[i]![j] = norm(div(sub(mul(a[i]![j]!, a[k]![k]!), mul(a[i]![k]!, a[k]![j]!)), prev));
      prev = a[k]![k]!;
    }
    return mul(int(sg), a[n - 1]![n - 1]!);
  }
  minor(i: number, j: number): Expr { return this.submatrix(i, j).det(); }
  submatrix(i: number, j: number): Matrix { return new Matrix(this.data.filter((_, r) => r !== i).map(r => r.filter((_, c) => c !== j)), this.cols - 1); }
  cofactorMatrix(): Matrix { this.sq(); return this.map((_, i, j) => mul(int((i + j) % 2 ? -1 : 1), this.minor(i, j))); }
  adjugate(): Matrix { return this.cofactorMatrix().transpose(); }
  inv(): Matrix {
    this.sq(); const n = this.rows, [r, p] = rref(this.data.map((row, i) => [...row, ...Matrix.eye(n).data[i]!]), n);
    if (p.length < n) throw new RangeError('matrix is not invertible');
    return new Matrix(r.map(row => row.slice(n)), n);
  }
  /** [reduced row echelon form, pivot columns] */
  rref(): [Matrix, number[]] { const [r, p] = rref(this.data.map(x => [...x])); return [new Matrix(r, this.cols), p]; }
  rank(): number { return this.rref()[1].length; }
  nullspace(): Matrix[] { const [r, p] = this.rref(); return Array.from({ length: this.cols }, (_, j) => j).filter(j => !p.includes(j)).map(f => Matrix.build(this.cols, 1, i => { if (i === f) return one; const k = p.indexOf(i); return k < 0 ? zero : clean(neg(r.data[k]![f]!)); })); }
  columnspace(): Matrix[] { return this.rref()[1].map(j => this.col(j)); }
  rowspace(): Matrix[] { const [r, p] = this.rref(); return p.map((_, i) => r.row(i)); }
  /** Solve A x = b; the unique solution, or an error for singular systems. */
  solve(b: Matrix): Matrix { const n = this.cols, [r, p] = rref(this.data.map((row, i) => [...row, ...b.data[i]!]), n); if (r.slice(p.length).some(row => row.slice(n).some(x => x !== zero))) throw new RangeError('the system has no solution'); if (p.length < n) throw new RangeError('the solution is not unique; use nullspace() or linsolve'); return new Matrix(r.slice(0, n).map(row => row.slice(n))); }
  leastSquares(b: Matrix): Matrix { return this.H.mul(this).solve(this.H.mul(b)).map(clean); }
  /** Coefficients of det(x*1 - A), lowest degree first (Faddeev-LeVerrier). */
  charpolyCoeffs(): UP { this.sq(); const n = this.rows, c: UP = Array(n + 1).fill(zero); c[n] = one; let M = Matrix.zeros(n); for (let k = 1; k <= n; k++) { M = this.mul(M).add(Matrix.eye(n).mul(c[n - k + 1]!)).map(norm); c[n - k] = norm(div(neg(this.mul(M).trace()), int(k))); } return c; }
  charpoly(x: ExprLike = 'lambda'): Expr { return uExpr(this.charpolyCoeffs(), S(x)); }
  /** [eigenvalue, algebraic multiplicity] pairs. */
  eigenvals(): [Expr, number][] {
    if (this.flat().some(e => e.kind === 'float')) { const c = this.charpolyCoeffs().map(a => evalfC(a, 100)!); return numericRoots(c, 60).map(z => [add(hooks.ops.mkFloat!(z.re, 15), B.isZero(z.im) ? zero : mul(hooks.ops.mkFloat!(z.im, 15), I)), 1]); }
    const n = this.rows; if (this.data.every((r, i) => r.every((x, j) => j >= i || x === zero)) || this.data.every((r, i) => r.every((x, j) => j <= i || x === zero))) { const out: [Expr, number][] = []; for (let i = 0; i < n; i++) { const d = this.data[i]![i]!, h = out.find(t => same(t[0], d)); if (h) h[1]++; else out.push([d, 1]); } return out; }
    const r = polyRoots(this.charpolyCoeffs(), { implicit: true, x: dummy('x') }); if (!r.complete) throw new RangeError('eigenvalues have no closed form; convert to floats with evalf()'); return r.roots;
  }
  /** [eigenvalue, multiplicity, basis of the eigenspace] triples. */
  eigenvects(): [Expr, number, Matrix[]][] {
    return this.eigenvals().map(([v, m]) => {
      const A = this.sub(Matrix.eye(this.rows).mul(v));
      if (v.kind === 'float' || this.flat().some(e => e.kind === 'float')) return [v, m, [inverseIteration(this, v)]];
      const ns = A.map(e => (isNumeric(e) ? e : cancel(e))).nullspace(); if (!ns.length) throw new RangeError(`could not determine the eigenvectors for ${v}`); return [v, m, ns];
    });
  }
  isDiagonalizable(): boolean { return this.eigenvects().every(([, m, v]) => v.length === m); }
  /** [P, D] with A = P D P^-1. */
  diagonalize(): [Matrix, Matrix] { const e = this.eigenvects(); if (e.some(([, m, v]) => v.length !== m)) throw new RangeError('matrix is not diagonalizable'); return [Matrix.hstack(...e.flatMap(t => t[2])), Matrix.diag(...e.flatMap(([v, , b]) => b.map(() => v)))]; }
  /** [P, J] with A = P J P^-1 and J in Jordan normal form. */
  jordanForm(): [Matrix, Matrix] {
    this.sq(); const n = this.rows, P: Matrix[] = [], blocks: Matrix[] = [];
    for (const [v, m] of this.eigenvals()) {
      const A = this.sub(Matrix.eye(n).mul(v)).map(norm), pw = [Matrix.eye(n), A]; const dim = [0, A.nullspace().length];
      while (dim[dim.length - 1]! < m) { pw.push(pw[pw.length - 1]!.mul(A).map(norm)); const d = pw[pw.length - 1]!.nullspace().length; if (d === dim[dim.length - 1]) throw new RangeError('Jordan chain computation failed'); dim.push(d); }
      const heads: [Matrix, number][] = [];
      for (let k = dim.length - 1; k >= 1; k--) {
        const need = 2 * dim[k]! - dim[k - 1]! - (dim[k + 1] ?? dim[k]!); if (!need) continue;
        let span = [...(k > 1 ? pw[k - 1]!.nullspace() : []), ...heads.filter(h => h[1] > k).map(([h, s]) => pw[s - k]!.mul(h).map(norm))], cnt = 0;
        for (const w of pw[k]!.nullspace()) { if (cnt === need) break; const t = [...span, w]; if (Matrix.hstack(...t).rank() === t.length) { span = t; heads.push([w, k]); cnt++; } }
      }
      for (const [h, k] of heads) { for (let i = k - 1; i >= 0; i--) P.push(pw[i]!.mul(h).map(norm)); blocks.push(Matrix.build(k, k, (i, j) => (i === j ? v : j === i + 1 ? one : zero))); }
    }
    return [Matrix.hstack(...P), Matrix.diag(...blocks)];
  }
  /** f(A) through the Jordan form; dk(z, k) is the k-th Taylor coefficient of f at z. */
  apply(f: (z: Expr) => Expr, dk: (z: Expr, k: number) => Expr): Matrix {
    const [P, J] = this.jordanForm(), n = this.rows;
    const F = Matrix.build(n, n, (i, j) => { if (j < i) return zero; for (let k = i; k < j; k++) if (J.at(k, k + 1) !== one) return zero; return j === i ? f(J.at(i, i)) : dk(J.at(i, i), j - i); });
    return P.mul(F).mul(P.inv()).map(e => { const s = simplify(e); return countOps(s) <= countOps(e) ? s : e; });
  }
  exp(): Matrix { return this.apply(exp, (z, k) => div(exp(z), factorial(k))); }
  log(): Matrix { return this.apply(z => func('log', z), (z, k) => div(int(k % 2 ? 1 : -1), mul(int(k), pow(z, int(k))))); }
  dot(o: Matrix): Expr { const a = this.flat(), b = o.flat(); if (a.length !== b.length) throw new ShapeError('dimensions do not match'); return add(...a.map((x, i) => mul(x, b[i]!))); }
  cross(o: Matrix): Matrix { const [a, b, c] = this.flat(), [d, e, f] = o.flat(); if (this.flat().length !== 3 || o.flat().length !== 3) throw new ShapeError('cross product needs 3-vectors'); const r = [sub(mul(b!, f!), mul(c!, e!)), sub(mul(c!, d!), mul(a!, f!)), sub(mul(a!, e!), mul(b!, d!))]; return this.rows === 1 ? new Matrix([r]) : Matrix.from(r); }
  /** Euclidean (Frobenius) norm, or p-norm / oo-norm of a vector. */
  norm(p: ExprLike = 2): Expr { const k = S(p); if (isInfinite(k)) return func('Max', ...this.flat().map(x => Abs(x))); return k === two ? sqrt(add(...this.flat().map(x => (is(x, 'real') || !isNumeric(x) && is(x, 'real') !== false && false ? pow(x, two) : pow(Abs(x), two))))) : pow(add(...this.flat().map(x => pow(Abs(x), k))), inv(k)); }
  normalized(): Matrix { return this.div(this.norm()).map(clean); }
  /** [L, U, row permutation] with P A = L U. */
  LU(): [Matrix, Matrix, number[]] { const n = this.rows, u = this.data.map(r => r.map(norm)), l = Array.from({ length: n }, () => Array<Expr>(n).fill(zero)), p = Array.from({ length: n }, (_, i) => i); let r = 0; for (let c = 0; c < this.cols && r < n; c++) { const k = u.findIndex((x, i) => i >= r && x[c] !== zero); if (k < 0) continue; if (k !== r) { [u[r], u[k]] = [u[k]!, u[r]!]; [l[r], l[k]] = [l[k]!, l[r]!]; [p[r], p[k]] = [p[k]!, p[r]!]; } for (let i = r + 1; i < n; i++) { const f = norm(div(u[i]![c]!, u[r]![c]!)); l[i]![r] = f; u[i] = u[i]!.map((x, j) => (j < c ? x : norm(sub(x, mul(f, u[r]![j]!))))); } r++; } return [new Matrix(l).map((x, i, j) => (i === j ? one : x)), new Matrix(u), p]; }
  /** [Q, R] with orthonormal columns in Q (Gram-Schmidt). */
  QR(): [Matrix, Matrix] { const q: Matrix[] = [], R = Matrix.zeros(this.cols).data.map(r => [...r]); for (let j = 0; j < this.cols; j++) { let v = this.col(j); q.forEach((u, i) => { const c = clean(u.map(conjugate).dot(this.col(j))); R[i]![j] = c; v = v.sub(u.mul(c)).map(clean); }); const n = clean(v.norm()); if (n === zero) throw new RangeError('columns are linearly dependent'); R[q.length]![j] = n; q.push(v.div(n).map(clean)); } return [Matrix.hstack(...q), new Matrix(R)]; }
  /** Lower triangular L with A = L L^H for positive definite A. */
  cholesky(): Matrix { this.sq(); if (!this.equals(this.H)) throw new RangeError('matrix must be Hermitian'); const n = this.rows, L = Matrix.zeros(n).data.map(r => [...r]); for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) { const s = add(...Array.from({ length: j }, (_, k) => mul(L[i]![k]!, conjugate(L[j]![k]!)))), t = clean(sub(this.at(i, j), s)); if (i === j) { if (isNeg(t) || t === zero) throw new RangeError('matrix must be positive definite'); L[i]![i] = sqrt(t); } else L[i]![j] = clean(div(t, L[j]![j]!)); } return new Matrix(L); }
  singularValues(): Expr[] { return this.H.mul(this).eigenvals().flatMap(([v, m]) => Array<Expr>(m).fill(sqrtdenest(sqrt(v)))).sort((a, b) => compareNum(b, a) ?? 0); }
  isSymmetric(): boolean { return this.equals(this.transpose()); }
  isPositiveDefinite(): boolean | undefined { if (!this.isSquare || !this.equals(this.H)) return false; for (let k = 1; k <= this.rows; k++) { const d = new Matrix(this.data.slice(0, k).map(r => r.slice(0, k))).det(), p = is(d, 'positive'); if (p !== true) return p; } return true; }
  diff(...v: ExprLike[]): Matrix { return this.map(e => diffN(e, v.map(S))); }
  jacobian(vars: ExprLike[]): Matrix { return Matrix.build(this.flat().length, vars.length, (i, j) => diffN(this.flat()[i]!, [S(vars[j]!)])); }
  integrate(...l: any[]): Matrix { return this.map(e => hooks.ops.integrate!(e, ...l)); }
  subs(a: ExprLike, b: ExprLike): Matrix { return this.map(e => subs(e, S(a), S(b))); }
  expand(): Matrix { return this.map(e => ex(e)); }
  simplify(): Matrix { return this.map(simplify); }
  evalf(d = 15): Matrix { return this.map(e => e.evalf(d)); }
  equals(o: Matrix): boolean { return this.rows === o.rows && this.cols === o.cols && this.flat().every((x, i) => { const y = o.flat()[i]!; return same(x, y) || isZeroExpr(sub(x, y)) === true; }); }
  toNumbers(): number[][] { return this.data.map(r => r.map(x => x.toNumber())); }
  toString(): string { return `Matrix([${this.data.map(r => `[${r.map(x => str(x, 1)).join(', ')}]`).join(', ')}])`; }
  toLatex(): string { return `\\left[\\begin{matrix}${this.data.map(r => r.map(latex).join(' & ')).join('\\\\')}\\end{matrix}\\right]`; }
}
function inverseIteration(A: Matrix, v: Expr): Matrix {
  const n = A.rows, z = evalfC(v, 100)!, p = 110, M = A.data.map((r, i) => r.map((x, j) => { const t = evalfC(x, 100)!; return i === j ? B.csub(t, B.cadd(z, B.C({ m: 1n, e: -70 }), p), p) : t; }));
  let w = Array.from({ length: n }, (_, i) => B.C(B.fromNumber(1 + i * 0.137)));
  for (let it = 0; it < 4; it++) { const a = M.map((r, i) => [...r, w[i]!]); for (let c = 0; c < n; c++) { let k = c; for (let i = c; i < n; i++) if (B.cmp(B.cabs(a[i]![c]!, 60), B.cabs(a[k]![c]!, 60)) > 0) k = i; [a[c], a[k]] = [a[k]!, a[c]!]; for (let i = 0; i < n; i++) if (i !== c) { const f = B.cdiv(a[i]![c]!, a[c]![c]!, p); for (let j = c; j <= n; j++) a[i]![j] = B.csub(a[i]![j]!, B.cmul(f, a[c]![j]!, p), p); } } w = a.map((r, i) => B.cdiv(r[n]!, r[i]!, p)); const s = B.C(B.sqrt(w.reduce((t, x) => B.add(t, B.add(B.mul(x.re, x.re, p), B.mul(x.im, x.im, p), p), p), B.ZERO), p)); w = w.map(x => B.cdiv(x, s, p)); }
  return new Matrix(w.map(x => [add(hooks.ops.mkFloat!(x.re, 15), B.mag(x.im) < -45 ? zero : mul(hooks.ops.mkFloat!(x.im, 15), I))]));
}
export const eye = Matrix.eye, zeros = Matrix.zeros, ones = Matrix.ones, diag = Matrix.diag;
export const hessian = (f: ExprLike, vars: ExprLike[]): Matrix => Matrix.build(vars.length, vars.length, (i, j) => diffN(S(f), [S(vars[i]!), S(vars[j]!)]));
export const jacobian = (fs: ExprLike[], vars: ExprLike[]): Matrix => Matrix.from(fs).jacobian(vars);
export const wronskian = (fs: ExprLike[], x: ExprLike): Expr => simplify(Matrix.build(fs.length, fs.length, (i, j) => diffN(S(fs[j]!), i ? [S(x), int(i)] : [S(x), zero])).det());
export function gramSchmidt(vs: Matrix[], normalize = false): Matrix[] { const out: Matrix[] = []; for (const v of vs) { let w = v; for (const u of out) w = w.sub(u.mul(div(u.map(conjugate).dot(v), u.map(conjugate).dot(u)))).map(clean); if (w.flat().every(e => e === zero)) throw new RangeError('vectors are linearly dependent'); out.push(w); } return normalize ? out.map(v => v.normalized()) : out; }
export { addTerms, asFrac, factor, half, type Sym };
