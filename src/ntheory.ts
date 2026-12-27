/** Number theory on BigInt based integers. */
import { type Expr, type ExprLike, type Rat, S, babs, bgcd, bmod, int, iroot, isInt, isRat, rat, rfloor, rdiv, rsub, sqrt, add, zero } from './core.ts';
import { isqrt } from './bigfloat.ts';
import { fact } from './functions.ts';
import { modInv } from './polys.ts';

type I = ExprLike;
const Z = (x: I): bigint => { const e = S(x); if (!isInt(e)) throw new TypeError(`${e} is not an integer`); return e.p; };
export function powmod(b: bigint, e: bigint, m: bigint): bigint { if (m === 1n) return 0n; if (e < 0n) { b = modInv(b, m); e = -e; } let r = 1n; b = bmod(b, m); while (e) { if (e & 1n) r = (r * b) % m; e >>= 1n; b = (b * b) % m; } return r; }
const small = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n];
const sprp = (n: bigint, a: bigint): boolean => { let d = n - 1n, s = 0; while (!(d & 1n)) { d >>= 1n; s++; } let x = powmod(a, d, n); if (x === 1n || x === n - 1n) return true; for (let i = 1; i < s; i++) { x = (x * x) % n; if (x === n - 1n) return true; } return false; };
function jacobi(a: bigint, n: bigint): number { a = bmod(a, n); let r = 1; while (a) { while (!(a & 1n)) { a >>= 1n; const k = n & 7n; if (k === 3n || k === 5n) r = -r; } [a, n] = [n, a]; if ((a & 3n) === 3n && (n & 3n) === 3n) r = -r; a %= n; } return n === 1n ? r : 0; }
/** Strong Lucas test (Selfridge parameters), completing the Baillie-PSW test. */
function lucas(n: bigint): boolean {
  if (isqrt(n) ** 2n === n) return false;
  let D = 5n; for (;;) { const j = jacobi(D, n); if (j === -1) break; if (j === 0 && babs(D) < n && bgcd(D, n) > 1n) return false; D = D > 0n ? -(D + 2n) : -D + 2n; }
  const Q = (1n - D) / 4n; let d = n + 1n, s = 0; while (!(d & 1n)) { d >>= 1n; s++; }
  let U = 1n, V = 1n, q = bmod(Q, n); const h = (x: bigint) => { x = bmod(x, n); return x & 1n ? (x + n) >> 1n : x >> 1n; };
  for (const b of d.toString(2).slice(1)) { U = (U * V) % n; V = bmod(V * V - 2n * q, n); q = (q * q) % n; if (b === '1') { [U, V] = [h(U + V), h(D * U + V)]; q = bmod(q * Q, n); } }
  if (U === 0n || V === 0n) return true;
  for (let i = 1; i < s; i++) { V = bmod(V * V - 2n * q, n); if (V === 0n) return true; q = (q * q) % n; }
  return false;
}
export function isPrimeBig(n: bigint): boolean { if (n < 2n) return false; for (const p of small) { if (n === p) return true; if (n % p === 0n) return false; } if (n < 1849n) return true; if (n < 3317044064679887385961981n) return small.every(a => sprp(n, a)); return sprp(n, 2n) && lucas(n); }
export const isprime = (n: I): boolean => isPrimeBig(Z(n));
export function nextprime(n: I): Expr { let k = Z(n) + 1n; if (k <= 2n) return int(2); if (!(k & 1n)) k++; while (!isPrimeBig(k)) k += 2n; return int(k); }
export function prevprime(n: I): Expr { let k = Z(n) - 1n; if (k < 2n) throw new RangeError('no preceding primes'); if (k === 2n) return int(2); if (!(k & 1n)) k--; while (!isPrimeBig(k)) k -= 2n; return int(k < 3n ? 2 : k); }
/** Primes p with a <= p < b. */
export function primerange(a: I, b?: I): Expr[] { let lo = b === undefined ? 2n : Z(a); const hi = b === undefined ? Z(a) : Z(b), r: Expr[] = []; if (lo < 2n) lo = 2n; for (let p = lo - 1n; ; ) { p = (nextprime(p) as Rat).p; if (p >= hi) return r; r.push(int(p)); } }
export function prime(n: I): Expr { let k = Z(n); if (k < 1n) throw new RangeError('n must be positive'); let p = 2n; while (--k) p = (nextprime(p) as Rat).p; return int(p); }
export const primepi = (n: I): Expr => { const e = S(n), m = isRat(e) ? rfloor(e) : Z(n); if (m < 2n) return zero; const N = Number(m), s = new Uint8Array(N + 1); let c = 0; for (let i = 2; i <= N; i++) { if (s[i]) continue; c++; for (let j = i * i; j <= N; j += i) s[j] = 1; } return int(c); };
function rho(n: bigint): bigint {
  if (!(n & 1n)) return 2n;
  for (let c = 1n; ; c++) {
    let x = 2n, y = 2n, q = 1n, g = 1n, ys = 2n, r = 1n;
    const f = (v: bigint) => (v * v + c) % n;
    while (g === 1n) { x = y; for (let i = 0n; i < r; i++) y = f(y); let k = 0n; while (k < r && g === 1n) { ys = y; for (let i = 0n; i < 128n && i < r - k; i++) { y = f(y); q = (q * babs(x - y)) % n; } g = bgcd(q, n); k += 128n; } r *= 2n; }
    if (g === n) { g = 1n; while (g === 1n) { ys = f(ys); g = bgcd(babs(x - ys), n); } }
    if (g !== n) return g;
  }
}
/** Prime factorisation as sorted [prime, exponent] pairs; -1 marks negative input. */
export function factorPairs(n: bigint): [bigint, number][] {
  if (n === 0n) return [[0n, 1]];
  const m = new Map<bigint, number>(), put = (p: bigint, k = 1) => m.set(p, (m.get(p) ?? 0) + k);
  if (n < 0n) { put(-1n); n = -n; }
  for (let p = 2n; p < 2000n && p * p <= n; p += p === 2n ? 1n : 2n) while (n % p === 0n) { put(p); n /= p; }
  const go = (n: bigint) => { if (n === 1n) return; if (isPrimeBig(n)) { put(n); return; } for (const k of [2, 3, 5]) { const r = iroot(n, k); if (r ** BigInt(k) === n) { for (let i = 0; i < k; i++) go(r); return; } } const d = rho(n); go(d); go(n / d); };
  go(n);
  return [...m].sort((a, b) => (a[0] < b[0] ? -1 : 1));
}
export const factorint = (n: I): Map<Expr, Expr> => new Map(factorPairs(Z(n)).map(([p, k]) => [int(p), int(k)]));
export const primefactors = (n: I): Expr[] => factorPairs(babs(Z(n))).filter(([p]) => p > 1n).map(([p]) => int(p));
export function divisorsBig(n: bigint): bigint[] { n = babs(n); if (!n) return []; let r = [1n]; for (const [p, k] of factorPairs(n)) if (p > 1n) { const b = r.slice(); for (let i = 1, q = p; i <= k; i++, q *= p) r = r.concat(b.map(x => x * q)); } return r.sort((a, b) => (a < b ? -1 : 1)); }
export const divisors = (n: I): Expr[] => divisorsBig(Z(n)).map(int);
export const divisorCount = (n: I): Expr => int(factorPairs(babs(Z(n))).filter(([p]) => p > 1n).reduce((a, [, k]) => a * BigInt(k + 1), 1n));
export const divisorSigma = (n: I, k: I = 1): Expr => { const e = Z(k); return int(divisorsBig(Z(n)).reduce((s, d) => s + d ** e, 0n)); };
export const totient = (n: I): Expr => { let m = Z(n); if (m < 1n) throw new RangeError('n must be positive'); for (const [p] of factorPairs(m)) if (p > 1n) m = (m / p) * (p - 1n); return int(m); };
export const mobius = (n: I): Expr => { const f = factorPairs(Z(n)).filter(([p]) => p > 1n); return int(f.some(([, k]) => k > 1) ? 0 : f.length % 2 ? -1 : 1); };
export const igcd = (...a: I[]): Expr => int(a.map(Z).reduce(bgcd, 0n));
export const ilcm = (...a: I[]): Expr => int(a.map(Z).reduce((x, y) => (x && y ? babs(x * y) / bgcd(x, y) : 0n), 1n));
/** [x, y, g] with a x + b y = g. */
export function igcdex(a: I, b: I): [Expr, Expr, Expr] { let [r0, r1, s0, s1, t0, t1] = [Z(a), Z(b), 1n, 0n, 0n, 1n]; while (r1) { const q = r0 / r1; [r0, r1, s0, s1, t0, t1] = [r1, r0 - q * r1, s1, s0 - q * s1, t1, t0 - q * t1]; } const g = r0 < 0n ? -1n : 1n; return [int(g * s0), int(g * t0), int(g * r0)]; }
export const modInverse = (a: I, m: I): Expr => int(modInv(Z(a), Z(m)));
export const powerMod = (a: I, e: I, m: I): Expr => int(powmod(Z(a), Z(e), Z(m)));
export const jacobiSymbol = (a: I, n: I): Expr => { const m = Z(n); if (m < 1n || !(m & 1n)) throw new RangeError('n must be odd and positive'); return int(jacobi(Z(a), m)); };
/** Chinese remainder theorem; undefined when the congruences are incompatible. */
export function crt(m: I[], r: I[]): [Expr, Expr] | undefined { let [x, M] = [0n, 1n]; for (let i = 0; i < m.length; i++) { const n = Z(m[i]!), a = Z(r[i]!), g = bgcd(M, n); if ((a - x) % g) return undefined; const n1 = n / g; x += M * bmod(((a - x) / g) * (n1 === 1n ? 0n : modInv(M / g, n1)), n1); M *= n1; x = bmod(x, M); } return [int(x), int(M)]; }
export function nOrder(a: I, n: I): Expr { const x = Z(a), m = Z(n); if (bgcd(x, m) !== 1n) throw new RangeError('arguments must be coprime'); let o = (totient(m) as Rat).p; for (const [p, k] of factorPairs(o)) for (let i = 0; i < k && p > 1n; i++) if (powmod(x, o / p, m) === 1n) o /= p; return int(o); }
export function primitiveRoot(p: I): Expr | undefined { const n = Z(p), t = (totient(n) as Rat).p; for (let g = 1n; g < n || n === 1n; g++) if (bgcd(g, n) === 1n && (nOrder(g, n) as Rat).p === t) return int(g); return undefined; }
/** Square root modulo a prime (Tonelli-Shanks). */
export function sqrtMod(a: I, p0: I): Expr | undefined {
  const p = Z(p0), n = bmod(Z(a), p);
  if (!isPrimeBig(p)) { for (let x = 0n; x <= p / 2n && x < 1000000n; x++) if ((x * x) % p === n) return int(x); return undefined; }
  if (p === 2n || n === 0n) return int(n);
  if (powmod(n, (p - 1n) / 2n, p) !== 1n) return undefined;
  let q = p - 1n, s = 0; while (!(q & 1n)) { q >>= 1n; s++; }
  let z = 2n; while (powmod(z, (p - 1n) / 2n, p) === 1n) z++;
  let m = s, c = powmod(z, q, p), t = powmod(n, q, p), r = powmod(n, (q + 1n) / 2n, p);
  while (t !== 1n) { let i = 0, u = t; while (u !== 1n) { u = (u * u) % p; i++; } const b = powmod(c, 1n << BigInt(m - i - 1), p); m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p; }
  return int(r < p - r ? r : p - r);
}
/** Continued fraction of a rational number or a quadratic surd sqrt(n) (periodic part nested). */
export function continuedFraction(e: ExprLike): (Expr | Expr[])[] { let x = S(e); if (isRat(x)) { const r: Expr[] = []; for (;;) { const a = int(rfloor(x as Rat)); r.push(a); const f = rsub(x as Rat, a); if (!f.p) return r; x = rdiv(int(1), f); } } const sq = x.mul(x); if (isInt(sq)) { const n = sq.p, a0 = isqrt(n), per: Expr[] = []; let [m, d, a] = [0n, 1n, a0]; do { m = d * a - m; d = (n - m * m) / d; a = (a0 + m) / d; per.push(int(a)); } while (a !== 2n * a0); return [int(a0), per]; } throw new TypeError('continuedFraction supports rationals and sqrt(n)'); }
export const partition = (n0: I): Expr => { const n = Number(Z(n0)); if (n < 0) return zero; const p = [1n]; for (let i = 1; i <= n; i++) { let s = 0n; for (let k = 1; ; k++) { const g = (k * (3 * k - 1)) / 2; if (g > i) break; const h = g + k, v = p[i - g]! + (h <= i ? p[i - h]! : 0n); s += k & 1 ? v : -v; } p.push(s); } return int(p[n]!); };
/** Stirling numbers of the second (default) or first kind (unsigned). */
export function stirling(n0: I, k0: I, kind: 1 | 2 = 2): Expr { const n = Number(Z(n0)), k = Number(Z(k0)); let r = [1n]; for (let i = 1; i <= n; i++) { const t: bigint[] = [0n]; for (let j = 1; j <= i; j++) t.push((r[j - 1] ?? 0n) + (kind === 2 ? BigInt(j) : BigInt(i - 1)) * (r[j] ?? 0n)); r = t; } return int(r[k] ?? 0n); }
export { fact as factorialBig, sqrt, add, rat };
