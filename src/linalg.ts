/** Exact Gaussian elimination over expression fields. */
import { type Expr, add, div, inv, isNumeric, isRat, mul, neg, one, sub, zero } from './core.ts';
import { cnorm } from './polys.ts';
import { isZeroExpr } from './evalf.ts';

const isZ = (e: Expr) => e === zero || (!isRat(e) && isNumeric(e) && isZeroExpr(e) === true);
export const norm = (e: Expr): Expr => { const r = cnorm(e); return isZ(r) ? zero : r; };
/** Reduced row echelon form; returns the matrix and its pivot columns. */
export function rref(m: Expr[][], cols = m[0]?.length ?? 0): [Expr[][], number[]] {
  const a = m.map(r => r.map(norm)), piv: number[] = [];
  let r = 0;
  for (let c = 0; c < cols && r < a.length; c++) {
    // prefer simple pivots
    let p = -1; for (let i = r; i < a.length; i++) if (a[i]![c] !== zero && (p < 0 || (isRat(a[i]![c]!) && !isRat(a[p]![c]!)))) p = i;
    if (p < 0) continue;
    [a[r], a[p]] = [a[p]!, a[r]!];
    const k = inv(a[r]![c]!);
    if (a[r]![c] !== one) a[r] = a[r]!.map((x, j) => (j < c ? zero : j === c ? one : norm(mul(x, k))));
    for (let i = 0; i < a.length; i++) { const f = a[i]![c]!; if (i !== r && f !== zero) a[i] = a[i]!.map((x, j) => (j < c ? x : j === c ? zero : a[r]![j] === zero ? x : norm(sub(x, mul(f, a[r]![j]!))))); }
    piv.push(c); r++;
  }
  return [a, piv];
}
/** One solution of A x = b with free unknowns set to zero, or undefined. */
export function solveLinear(A: Expr[][], b: Expr[]): Expr[] | undefined {
  const n = A[0]?.length ?? 0, [r, piv] = rref(A.map((row, i) => [...row, b[i]!]), n);
  for (let i = piv.length; i < r.length; i++) if (r[i]![n] !== zero) return undefined;
  const x: Expr[] = Array(n).fill(zero);
  piv.forEach((c, i) => { x[c] = r[i]![n]!; });
  return x;
}
export { add, div, neg };
