/**
 * Polynomials: sparse multivariate polynomials over Z (`MP`), univariate polynomials with
 * expression coefficients (`UP`), GCD, factorisation, rational functions and Groebner bases.
 */
import {
  type Expr, type ExprLike, type Rat, type Sym, S, Func, checkTime, E, I, Pow, add, addTerms, babs, bgcd, bmod, byKey, coeffMul, dummy, expand, hooks, int, inv, isAdd, isFunc, isInt, isMul, isNumeric, isPow, isRat, isSym, mapArgs, mul, mulFactors, neg, none, one, pow, radd, rat, rcmp, rdiv, rfloor, rmul, rneg, same, structural, sub, div, two, zero, freeOf, subs, nan, isNum, has, diff,
} from './core.ts';
import { compareExpr } from './printer.ts';
import { bitLength, isqrt } from './bigfloat.ts';

// ===========================================================================
// Sparse multivariate polynomials over Z
// ===========================================================================
type Mono = readonly number[];
export class MP {
  readonly n: number;
  readonly t: Map<string, [Mono, bigint]>;
  constructor(n: number, t: Map<string, [Mono, bigint]> = new Map()) { this.n = n; this.t = t; }
  static const(n: number, c: bigint): MP { const p = new MP(n); if (c) p.acc(Array(n).fill(0), c); return p; }
  static gen(n: number, i: number, k = 1): MP { const m = Array(n).fill(0); m[i] = k; const p = new MP(n); p.acc(m, 1n); return p; }
  acc(m: Mono, c: bigint) {
    if (!c) return;
    const k = m.join(), h = this.t.get(k);
    if (!h) this.t.set(k, [m, c]);
    else if (h[1] + c === 0n) this.t.delete(k);
    else this.t.set(k, [m, h[1] + c]);
  }
  get isZero() { return this.t.size === 0; }
  get isConst() { return this.t.size === 0 || (this.t.size === 1 && this.lead()[0].every(x => x === 0)); }
  add(o: MP): MP { const r = new MP(this.n, new Map(this.t)); for (const [m, c] of o.t.values()) r.acc(m, c); return r; }
  neg(): MP { return this.scale(-1n); }
  sub(o: MP): MP { const r = new MP(this.n, new Map(this.t)); for (const [m, c] of o.t.values()) r.acc(m, -c); return r; }
  scale(k: bigint): MP { const r = new MP(this.n); if (k) for (const [s, [m, c]] of this.t) r.t.set(s, [m, c * k]); return r; }
  divc(k: bigint): MP { const r = new MP(this.n); for (const [s, [m, c]] of this.t) r.t.set(s, [m, c / k]); return r; }
  mul(o: MP): MP {
    const r = new MP(this.n);
    for (const [m, c] of this.t.values()) for (const [m2, c2] of o.t.values()) r.acc(m.map((x, i) => x + m2[i]!), c * c2);
    return r;
  }
  pow(k: number): MP { let r = MP.const(this.n, 1n), b: MP = this; while (k) { if (k & 1) r = r.mul(b); k >>= 1; if (k) b = b.mul(b); } return r; }
  /** Leading term in lex order. */
  lead(): [Mono, bigint] { let b: [Mono, bigint] | undefined; for (const t of this.t.values()) if (!b || lex(t[0], b[0]) > 0) b = t; return b!; }
  content(): bigint { let g = 0n; for (const [, c] of this.t.values()) { g = bgcd(g, c); if (g === 1n) break; } return g; }
  norm(): bigint { let g = 0n; for (const [, c] of this.t.values()) if (babs(c) > g) g = babs(c); return g; }
  deg(i: number): number { let d = this.isZero ? -1 : 0; for (const [m] of this.t.values()) if (m[i]! > d) d = m[i]!; return d; }
  totalDeg(): number { let d = 0; for (const [m] of this.t.values()) d = Math.max(d, m.reduce((a, b) => a + b, 0)); return d; }
  /** Coefficients with respect to variable i, low to high. */
  coeffs(i: number): MP[] {
    const r = Array.from({ length: this.deg(i) + 1 }, () => new MP(this.n));
    for (const [m, c] of this.t.values()) { const k = m[i]!; r[k]!.acc(m.map((x, j) => (j === i ? 0 : x)), c); }
    return r;
  }
  diff(i: number): MP { const r = new MP(this.n); for (const [m, c] of this.t.values()) if (m[i]) r.acc(m.map((x, j) => (j === i ? x - 1 : x)), c * BigInt(m[i]!)); return r; }
  evalAt(i: number, v: bigint): MP { const r = new MP(this.n); for (const [m, c] of this.t.values()) r.acc(m.map((x, j) => (j === i ? 0 : x)), c * v ** BigInt(m[i]!)); return r; }
  eq(o: MP) { return this.sub(o).isZero; }
  /** Primitive part with positive leading coefficient, and the signed content. */
  prim(): [bigint, MP] { if (this.isZero) return [0n, this]; let c = this.content(); if (this.lead()[1] < 0n) c = -c; return [c, c === 1n ? this : this.divc(c)]; }
}
const lex = (a: Mono, b: Mono): number => { for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i]! - b[i]!; return 0; };
/** Exact quotient or undefined. */
export function mpDiv(f: MP, g: MP): MP | undefined {
  if (g.isZero) return undefined;
  for (let i = 0; i < f.n; i++) if (g.deg(i) > f.deg(i) && !f.isZero) return undefined;
  const q = new MP(f.n), [gm, gc] = g.lead(), r = new MP(f.n, new Map(f.t));
  if (g.t.size === 1) {
    for (const [m, c] of f.t.values()) { if (c % gc || m.some((x, i) => x < gm[i]!)) return undefined; q.acc(m.map((x, i) => x - gm[i]!), c / gc); }
    return q;
  }
  const gt = [...g.t.values()];
  while (!r.isZero) {
    checkTime();
    const [m, c] = r.lead();
    if (c % gc || m.some((x, i) => x < gm[i]!)) return undefined;
    const dm = m.map((x, i) => x - gm[i]!), dc = c / gc;
    q.acc(dm, dc);
    for (const [m2, c2] of gt) r.acc(m2.map((x, i) => x + dm[i]!), -dc * c2);
  }
  return q;
}
function monoContent(f: MP): number[] { let g: number[] | undefined; for (const [m] of f.t.values()) g = g ? g.map((x, i) => Math.min(x, m[i]!)) : [...m]; return g ?? Array(f.n).fill(0); }
export function mpGcd(f: MP, g: MP): MP {
  if (f.isZero) return g.prim()[1].scale(g.content() || 1n);
  if (g.isZero) return f.prim()[1].scale(f.content());
  const c = bgcd(f.content(), g.content());
  if (f.isConst || g.isConst) return MP.const(f.n, c);
  let a = f.prim()[1], b = g.prim()[1];
  const ma = monoContent(a), mb = monoContent(b), mm = ma.map((x, i) => Math.min(x, mb[i]!));
  const strip = (p: MP, m: number[]) => (m.some(x => x) ? new MP(p.n, new Map([...p.t.values()].map(([k, v]) => { const q = k.map((x, i) => x - m[i]!); return [q.join(), [q, v]] as const; }))) : p);
  a = strip(a, ma); b = strip(b, mb);
  const back = new MP(f.n); back.acc(mm, c);
  if (a.isConst || b.isConst) return back;
  const h = heu(a, b) ?? prs(a, b);
  return h.mul(back);
}
function heu(f: MP, g: MP, depth = 0): MP | undefined {
  const cf = f.content(), cg = g.content(), cc = bgcd(cf, cg);
  f = f.divc(cf); g = g.divc(cg);
  let v = -1;
  for (let i = 0; i < f.n; i++) if (f.deg(i) > 0 || g.deg(i) > 0) { v = i; break; }
  if (v < 0) return MP.const(f.n, cc);
  const nf = f.norm(), ng = g.norm();
  let x = 2n * (nf < ng ? nf : ng) + 29n;
  const d = Math.max(f.deg(v), g.deg(v));
  if (bitLength(x) * d > 60000) return undefined;
  for (let k = 0; k < 6; k++) {
    const a = f.evalAt(v, x), b = g.evalAt(v, x);
    if (!a.isZero && !b.isZero) {
      let h = heu(a, b, depth + 1);
      if (!h) return undefined;
      const r = new MP(f.n), hx = x / 2n;
      for (let i = 0; !h.isZero; i++) {
        const nx = new MP(f.n);
        for (const [m, c] of h.t.values()) {
          let q = bmod(c, x); if (q > hx) q -= x;
          r.acc(m.map((y, j) => (j === v ? i : y)), q);
          nx.acc(m, (c - q) / x);
        }
        h = nx;
        if (i > d) break;
      }
      const p = r.prim()[1];
      if (!p.isZero && mpDiv(f, p) && mpDiv(g, p)) return p.scale(cc);
    }
    x = (x * 73794n * isqrt(isqrt(x))) / 27011n;
  }
  return undefined;
}
/** Primitive Euclidean algorithm, used when the heuristic fails. */
function prs(f: MP, g: MP): MP {
  let v = -1;
  for (let i = 0; i < f.n; i++) if (f.deg(i) > 0 && g.deg(i) > 0) { v = i; break; }
  if (v < 0) {
    for (let i = 0; i < f.n; i++) { if (f.deg(i) > 0) return mpGcd(contentIn(f, i), g); if (g.deg(i) > 0) return mpGcd(f, contentIn(g, i)); }
    return MP.const(f.n, 1n);
  }
  const cf = contentIn(f, v), cg = contentIn(g, v), c = mpGcd(cf, cg);
  let a = mpDiv(f, cf)!, b = mpDiv(g, cg)!;
  if (a.deg(v) < b.deg(v)) [a, b] = [b, a];
  while (!b.isZero) { const r = prem(a, b, v); a = b; b = r.isZero ? r : mpDiv(r, contentIn(r, v))!; }
  if (a.deg(v) === 0) return c;
  return a.prim()[1].mul(c);
}
export function contentIn(f: MP, v: number): MP { let g = new MP(f.n); for (const c of f.coeffs(v)) if (!c.isZero) { g = mpGcd(g, c); if (g.isConst && babs(g.content()) === 1n) break; } return g; }
function prem(a: MP, b: MP, v: number): MP {
  const db = b.deg(v), lb = b.coeffs(v)[db]!;
  while (!a.isZero && a.deg(v) >= db) { const da = a.deg(v), la = a.coeffs(v)[da]!; a = a.mul(lb).sub(b.mul(la).mul(MP.gen(a.n, v, da - db))); }
  return a;
}

// ===========================================================================
// Univariate factorisation over Z
// ===========================================================================
type Z = bigint[]; // low to high
const trim = (a: Z): Z => { while (a.length && a[a.length - 1] === 0n) a.pop(); return a; };
const zmod = (a: Z, m: bigint): Z => trim(a.map(x => bmod(x, m)));
const zmul = (a: Z, b: Z, m?: bigint): Z => { if (!a.length || !b.length) return []; const r: Z = Array(a.length + b.length - 1).fill(0n); for (let i = 0; i < a.length; i++) if (a[i]) for (let j = 0; j < b.length; j++) r[i + j]! += a[i]! * b[j]!; return m ? zmod(r, m) : trim(r); };
const zadd = (a: Z, b: Z, m: bigint, s = 1n): Z => { const r: Z = []; for (let i = 0; i < Math.max(a.length, b.length); i++) r.push((a[i] ?? 0n) + s * (b[i] ?? 0n)); return zmod(r, m); };
export function modInv(a: bigint, m: bigint): bigint { let [r0, r1, s0, s1] = [bmod(a, m), m, 1n, 0n]; while (r1) { const q = r0 / r1; [r0, r1, s0, s1] = [r1, r0 - q * r1, s1, s0 - q * s1]; } if (r0 !== 1n) throw new RangeError('not invertible'); return bmod(s0, m); }
function zdivmod(a: Z, b: Z, m: bigint): [Z, Z] {
  const r = a.slice(), q: Z = Array(Math.max(0, a.length - b.length + 1)).fill(0n), li = modInv(b[b.length - 1]!, m);
  for (let i = a.length - b.length; i >= 0; i--) { const c = bmod(r[i + b.length - 1]! * li, m); q[i] = c; if (c) for (let j = 0; j < b.length; j++) r[i + j] = bmod(r[i + j]! - c * b[j]!, m); }
  return [trim(q), trim(r)];
}
const zmonic = (a: Z, m: bigint): Z => { const k = modInv(a[a.length - 1]!, m); return zmod(a.map(x => x * k), m); };
const zgcdp = (a: Z, b: Z, p: bigint): Z => { while (b.length) [a, b] = [b, zdivmod(a, b, p)[1]]; return a.length ? zmonic(a, p) : a; };
function zgcdex(a: Z, b: Z, p: bigint): [Z, Z] { let [r0, r1, s0, s1, t0, t1]: Z[] = [a, b, [1n], [], [], [1n]]; while (r1!.length) { const [q, r] = zdivmod(r0!, r1!, p); [r0, r1, s0, s1, t0, t1] = [r1, r, s1, zadd(s0!, zmul(q, s1!, p), p, -1n), t1, zadd(t0!, zmul(q, t1!, p), p, -1n)]; } const k = modInv(r0![0]!, p); return [zmod(s0!.map(x => x * k), p), zmod(t0!.map(x => x * k), p)]; }
function zpow(b: Z, e: bigint, f: Z, p: bigint): Z { let r: Z = [1n]; b = zdivmod(b, f, p)[1]; while (e) { if (e & 1n) r = zdivmod(zmul(r, b, p), f, p)[1]; e >>= 1n; if (e) b = zdivmod(zmul(b, b, p), f, p)[1]; } return r; }
/** Cantor-Zassenhaus for a monic squarefree polynomial modulo an odd prime. */
function factorMod(f: Z, p: bigint): Z[] {
  const out: Z[] = [];
  let h: Z = [0n, 1n], g = f, seed = 1n;
  const split = (u: Z, d: number) => {
    if (u.length - 1 === d) { out.push(u); return; }
    for (;;) {
      const a: Z = []; for (let i = 0; i < u.length - 1; i++) { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); a.push((seed >> 20n) % p); }
      trim(a); if (a.length < 2) continue;
      const w = zadd(zpow(a, (p ** BigInt(d) - 1n) / 2n, u, p), [1n], p, -1n), k = zgcdp(u, w, p);
      if (k.length > 1 && k.length < u.length) { split(k, d); split(zdivmod(u, k, p)[0], d); return; }
    }
  };
  for (let d = 1; 2 * d <= g.length - 1; d++) {
    h = zpow(h, p, g, p);
    const u = zgcdp(g, zadd(h, [0n, 1n], p, -1n), p);
    if (u.length > 1) { split(u, d); g = zdivmod(g, u, p)[0]; h = g.length > 1 ? zdivmod(h, g, p)[1] : h; }
  }
  if (g.length > 1) out.push(g);
  return out;
}
const primes = [3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n, 43n, 47n, 53n, 59n, 61n, 67n, 71n, 73n, 79n, 83n, 89n, 97n, 101n, 103n, 107n, 109n, 113n, 127n, 131n, 137n, 139n, 149n, 151n, 157n, 163n, 167n, 173n, 179n];
/** Factor a primitive squarefree polynomial over Z. */
function zassenhaus(f: Z): Z[] {
  const n = f.length - 1;
  if (n <= 1) return [f];
  const lc = f[n]!, df = trim(f.map((c, i) => c * BigInt(i)).slice(1));
  let best: { p: bigint; fs: Z[] } | undefined, tried = 0;
  for (const p of primes) {
    if (lc % p === 0n) continue;
    const fp = zmonic(zmod(f, p), p);
    if (zgcdp(fp, zmod(df, p), p).length > 1) continue;
    const fs = factorMod(fp, p);
    if (fs.length === 1) return [f];
    if (!best || fs.length < best.fs.length) best = { p, fs };
    if (++tried >= 4) break;
  }
  if (!best) throw new RangeError('no suitable prime');
  const { p } = best;
  let norm = 0n; for (const c of f) norm += c * c;
  const bound = 2n * (isqrt(norm) + 1n) * (1n << BigInt(n)) * babs(lc);
  let pk = p; while (pk <= bound) pk *= p;
  // linear multifactor Hensel lifting through a binary split
  const lift = (F: Z, fs: Z[]): Z[] => {
    if (fs.length === 1) return [zmonic(F, pk)];
    const k = fs.length >> 1, l = fs.slice(0, k), r = fs.slice(k);
    const L0 = zmod(l.reduce((a, b) => zmul(a, b, p), [bmod(F[F.length - 1]!, p)]), p), R0 = r.reduce((a, b) => zmul(a, b, p));
    let [s, t] = zgcdex(L0, R0, p), a = L0, b = R0, m = p;
    while (m < pk) {
      const m2 = m * m > pk ? pk : m * m, e = zadd(F, zmul(a, b, m2), m2, -1n);
      const [q, rr] = zdivmod(zmul(s, e, m2), b, m2);
      a = zadd(a, zadd(zmul(t, e, m2), zmul(q, a, m2), m2), m2); b = zadd(b, rr, m2);
      const c = zadd(zadd(zmul(s, a, m2), zmul(t, b, m2), m2), [1n], m2, -1n), [c1, d1] = zdivmod(zmul(s, c, m2), b, m2);
      s = zadd(s, d1, m2, -1n); t = zadd(t, zadd(zmul(t, c, m2), zmul(c1, a, m2), m2), m2, -1n);
      m = m2;
    }
    return [...lift(a, l), ...lift(b, r)];
  };
  let mods = lift(zmod(f, pk), best.fs), F = f;
  const out: Z[] = [], hp = pk / 2n, symm = (a: Z) => trim(a.map(x => { x = bmod(x, pk); return x > hp ? x - pk : x; }));
  for (let k = 1; 2 * k <= mods.length;) {
    let found = false;
    if (mods.length > 24 && k > 4) break;
    for (const idx of combos(mods.length, k)) {
      const l = F[F.length - 1]!;
      let g = symm(idx.reduce((a, i) => zmul(a, mods[i]!, pk), [bmod(l, pk)]));
      if (g[0] !== 0n && (l * F[0]!) % g[0]! !== 0n) continue;
      let c = 0n; for (const x of g) c = bgcd(c, x);
      g = g.map(x => x / c);
      const q = zexact(F, g);
      if (q) { out.push(g[g.length - 1]! < 0n ? g.map(x => -x) : g); F = q; mods = mods.filter((_, i) => !idx.includes(i)); found = true; break; }
    }
    if (!found) k++;
  }
  if (F.length > 1) out.push(F[F.length - 1]! < 0n ? F.map(x => -x) : F);
  return out;
}
function* combos(n: number, k: number, from = 0): Generator<number[]> { if (k === 0) { yield []; return; } for (let i = from; i <= n - k; i++) for (const r of combos(n, k - 1, i + 1)) yield [i, ...r]; }
function zexact(a: Z, b: Z): Z | undefined {
  const r = a.slice(), q: Z = Array(a.length - b.length + 1).fill(0n), l = b[b.length - 1]!;
  for (let i = a.length - b.length; i >= 0; i--) { const c = r[i + b.length - 1]!; if (c % l) return undefined; q[i] = c / l; if (c) for (let j = 0; j < b.length; j++) r[i + j]! -= q[i]! * b[j]!; }
  return r.every(x => !x) ? q : undefined;
}

// ===========================================================================
// Multivariate factorisation
// ===========================================================================
const usedVars = (f: MP) => Array.from({ length: f.n }, (_, i) => i).filter(i => f.deg(i) > 0);
function squarefree(f: MP, v: number): [MP, number][] {
  // Yun's algorithm with respect to v; f primitive in v
  const out: [MP, number][] = [];
  const d = f.diff(v);
  let a = mpGcd(f, d), b = mpDiv(f, a)!, c = mpDiv(d, a)!, w = c.sub(b.diff(v));
  for (let i = 1; !b.isConst && b.deg(v) > 0; i++) { a = mpGcd(b, w); if (!a.isConst) out.push([a.prim()[1], i]); b = mpDiv(b, a)!; c = mpDiv(w, a)!; w = c.sub(b.diff(v)); }
  return out;
}
/** Complete factorisation: signed integer content and irreducible factors with multiplicities. */
export function mpFactor(f: MP): [bigint, [MP, number][]] {
  if (f.isZero) return [0n, []];
  const [c, p] = f.prim(), out: [MP, number][] = [];
  const mc = monoContent(p);
  let g = p;
  mc.forEach((k, i) => { if (k) out.push([MP.gen(f.n, i), k]); });
  if (mc.some(k => k)) g = mpDiv(p, new MP(f.n, new Map([[mc.join(), [mc, 1n]]])))!;
  const rec = (g: MP, k: number) => {
    if (g.isConst) return;
    const vs = usedVars(g);
    // split off the content with respect to each variable
    for (const v of vs) { const ct = contentIn(g, v); if (!ct.isConst) { rec(ct.prim()[1], k); rec(mpDiv(g, ct)!.prim()[1], k); return; } }
    const v = vs.reduce((a, b) => (g.deg(b) < g.deg(a) ? b : a));
    for (const [h, m] of squarefree(g, v)) for (const q of irreducible(h)) out.push([q, m * k]);
  };
  rec(g.prim()[1], 1);
  const merged: [MP, number][] = [];
  for (const [q, k] of out) { const h = merged.find(m => m[0].eq(q)); if (h) h[1] += k; else merged.push([q, k]); }
  return [c, merged];
}
function irreducible(f: MP): MP[] {
  const vs = usedVars(f);
  if (vs.length === 1) {
    const v = vs[0]!, z = f.coeffs(v).map(c => (c.isZero ? 0n : c.lead()[1]));
    // f(x^k) -> f(y) shortcut keeps sparse inputs cheap
    return zassenhaus(z).map(q => { const r = new MP(f.n); q.forEach((c, i) => r.acc(MP.gen(f.n, v, i).lead()[0], c)); return r; });
  }
  if (vs.some(v => f.deg(v) === 1)) return [f]; // primitive and linear in some variable
  const td = f.totalDeg();
  if ([...f.t.values()].every(([m]) => m.reduce((a, b) => a + b, 0) === td)) {
    // homogeneous: dehomogenise
    const v = vs[vs.length - 1]!, d = f.evalAt(v, 1n), lost = td - d.totalDeg();
    const fs = mpFactor(d)[1].flatMap(([q, k]) => Array<MP>(k).fill(q)).map(q => { const t = q.totalDeg(), r = new MP(f.n); for (const [m, c] of q.t.values()) r.acc(m.map((x, i) => (i === v ? t - m.reduce((a, b) => a + b, 0) : x)), c); return r; });
    return [...fs, ...Array<MP>(lost).fill(MP.gen(f.n, v))].map(q => q.prim()[1]);
  }
  for (const v of vs) if (f.deg(v) === 2) {
    // quadratic: reducible iff the discriminant is a square
    const [c, b, a] = f.coeffs(v) as [MP, MP, MP], D = b.mul(b).sub(a.mul(c).scale(4n)), r = mpSqrt(D);
    if (!r) return [f];
    const g = MP.gen(f.n, v).mul(a).scale(2n).add(b).add(r), h = mpDiv(g, contentIn(g, v))!.prim()[1], q = mpDiv(f, h);
    return q ? [h, q.prim()[1]] : [f];
  }
  // Kronecker substitution with trial recombination
  const w: number[] = []; let W = 1;
  for (const v of vs) { w.push(W); W *= f.deg(v) + 1; }
  if (W > 400) return [f];
  const u: Z = Array(W).fill(0n);
  for (const [m, c] of f.t.values()) u[vs.reduce((s, v, i) => s + m[v]! * w[i]!, 0)]! += c;
  trim(u);
  const back = (z: Z): MP => { const r = new MP(f.n); z.forEach((c, k) => { if (!c) return; const m = Array(f.n).fill(0); vs.forEach((v, i) => { const D = f.deg(v) + 1; m[v] = Math.floor(k / w[i]!) % D; }); r.acc(m, c); }); return r; };
  const uni = new MP(1); u.forEach((c, k) => uni.acc([k], c));
  const [, ufs] = mpFactor(uni);
  let pool = ufs.flatMap(([q, k]) => Array<Z>(k).fill(q.coeffs(0).map(c => (c.isZero ? 0n : c.lead()[1]))));
  if (pool.length > 16) return [f];
  const out: MP[] = []; let F = f;
  for (let k = 1; 2 * k <= pool.length;) {
    let hit = false;
    for (const idx of combos(pool.length, k)) {
      const g = back(idx.reduce((a, i) => zmul(a, pool[i]!), [1n])).prim()[1];
      if (g.isConst) continue;
      const q = mpDiv(F, g);
      if (q) { out.push(g); F = q; pool = pool.filter((_, i) => !idx.includes(i)); hit = true; break; }
    }
    if (!hit) k++;
  }
  if (!F.isConst) out.push(F.prim()[1]);
  return out;
}
/** Square root of a perfect square polynomial. */
function mpSqrt(f: MP): MP | undefined {
  if (f.isZero) return f;
  const c = f.content(), s = isqrt(c);
  if (f.lead()[1] < 0n || s * s !== c) return undefined;
  let r = MP.const(f.n, s);
  for (const [q, k] of mpSqfAll(f.divc(c))) { if (k % 2) return undefined; r = r.mul(q.pow(k / 2)); }
  return r.mul(r).eq(f) ? r : undefined;
}
function mpSqfAll(f: MP): [MP, number][] {
  if (f.isConst) return [];
  const v = usedVars(f)[0]!, ct = contentIn(f, v);
  return [...mpSqfAll(ct.prim()[1]), ...squarefree(mpDiv(f, ct)!.prim()[1], v)];
}

// ===========================================================================
// Conversion between expressions and polynomials
// ===========================================================================
/** Base/exponent of a factor as generator^k with a rational k. */
function genOf(f: Expr): [Expr, Rat] {
  if (!isPow(f)) return [f, one];
  const [c, t] = coeffMul(f.exp);
  if (!isRat(c)) return [f, one];
  // sqrt(exp(x)) and exp(x/2) differ by a sign off the real axis: keep them apart
  if (isPow(f.base) && !isRat(f.base.exp)) return c.q === 1n ? [f, one] : [pow(f.base, rat(1n, c.q)), int(c.p)];
  return [t === one ? f.base : new Pow(f.base, t), c];
}
/** (b^t)^k as b^(t*k): the generator b^t stands for a formal power, not for a branch choice. */
const genPow = (g: Expr, k: Expr): Expr => (isPow(g) && !isRat(g.exp) ? pow(g.base, mul(k, g.exp)) : pow(g, k));
export class NotPolynomial extends Error {}
export interface PolySet { gens: Expr[]; polys: MP[]; dens: bigint[] }
/** Convert expanded expressions to integer polynomials in shared generators. */
export function toPolys(es: Expr[], first: Expr[] = []): PolySet {
  const q = new Map<string, [Expr, bigint]>();
  first.forEach(g => q.set(g.key, [g, 1n]));
  const seen: [Expr, Rat][][][] = [], cs: Rat[][] = [];
  for (const e of es) {
    const ts: [Expr, Rat][][] = [], c: Rat[] = [];
    for (const t of e === zero ? [] : addTerms(e)) {
      let k: Rat = one; const fs: [Expr, Rat][] = [];
      for (const f of mulFactors(t)) {
        if (isRat(f)) { k = f; continue; }
        if (f.kind === 'float' || f === nan) throw new NotPolynomial('inexact coefficient');
        const [b, x] = genOf(f);
        if (rcmp(x, zero) < 0) throw new NotPolynomial('negative exponent');
        fs.push([b, x]);
        const h = q.get(b.key);
        if (h) h[1] = (h[1] / bgcd(h[1], x.q)) * x.q; else q.set(b.key, [b, x.q]);
      }
      ts.push(fs); c.push(k);
    }
    seen.push(ts); cs.push(c);
  }
  const rest = [...q.values()].slice(first.length).sort((a, b) => compareExpr(a[0], b[0]));
  const list = [...[...q.values()].slice(0, first.length), ...rest], idx = new Map(list.map(([g], i) => [g.key, i]));
  const n = list.length, polys: MP[] = [], dens: bigint[] = [];
  seen.forEach((ts, k) => {
    let d = 1n; for (const c of cs[k]!) d = (d / bgcd(d, c.q)) * c.q;
    const p = new MP(n);
    ts.forEach((fs, i) => { const m = Array(n).fill(0), c = cs[k]![i]!; for (const [b, x] of fs) { const j = idx.get(b.key)!; m[j] += Number((x.p * list[j]![1]) / x.q); } p.acc(m, (c.p * d) / c.q); });
    polys.push(p); dens.push(d);
  });
  return { gens: list.map(([g, d]) => (d === 1n ? g : genPow(g, rat(1n, d)))), polys, dens };
}
export function fromMP(p: MP, gens: readonly Expr[], den = 1n): Expr {
  return add(...[...p.t.values()].map(([m, c]) => mul(rat(c, den), ...m.map((k, i) => (k ? genPow(gens[i]!, int(k)) : one)))));
}

// ===========================================================================
// Rational functions of expressions
// ===========================================================================
const fexpand = (e: Expr) => expand(e, { log: false, powerBase: false, powerExp: false });
/** Combine into a single fraction [numerator, denominator] (expanded). */
export function asFrac(e: Expr): [Expr, Expr] {
  if (e.kind === 'rat') return [int(e.p), int(e.q)];
  if (isAdd(e)) {
    let parts = e.args.map(asFrac);
    while (parts.length > 1) {
      const nx: [Expr, Expr][] = [];
      for (let i = 0; i < parts.length; i += 2) nx.push(i + 1 < parts.length ? addFrac(parts[i]!, parts[i + 1]!) : parts[i]!);
      parts = nx;
    }
    return parts[0]!;
  }
  if (isMul(e)) {
    const ps = e.args.map(asFrac);
    return reduceFrac(fexpand(mul(...ps.map(p => p[0]))), fexpand(mul(...ps.map(p => p[1]))));
  }
  if (isPow(e)) {
    if (isInt(e.exp)) {
      const k = e.exp.p;
      if (babs(k) > 400n) return k > 0n ? [e, one] : [one, inv(e)];
      const [n, d] = asFrac(e.base);
      return k > 0n ? [fexpand(pow(n, e.exp)), fexpand(pow(d, e.exp))] : [fexpand(pow(d, neg(e.exp))), fexpand(pow(n, neg(e.exp)))];
    }
    const [c] = coeffMul(e.exp);
    if (isRat(c) && c.p < 0n && !isAdd(e.exp)) return [one, inv(e)];
  }
  return [e, one];
}
function addFrac([a, b]: [Expr, Expr], [c, d]: [Expr, Expr]): [Expr, Expr] {
  if (same(b, d)) return b === one ? [add(a, c), one] : reduceFrac(add(a, c), b);
  const g = exprGcd(b, d), b1 = g === one ? b : exactDiv(b, g), d1 = g === one ? d : exactDiv(d, g);
  return reduceFrac(fexpand(add(mul(a, d1), mul(c, b1))), fexpand(mul(b, d1)));
}
export function exprGcd(a: Expr, b: Expr): Expr {
  if (a === one || b === one) return one;
  if (isInt(a) && isInt(b)) return int(bgcd(a.p, b.p));
  try { const { gens, polys: [p, q], dens } = toPolys([a, b]); if (dens[0] !== 1n || dens[1] !== 1n) return fromMP(mpGcd(p!.prim()[1], q!.prim()[1]), gens); return fromMP(mpGcd(p!, q!), gens); } catch (e) { if (e instanceof NotPolynomial) return one; throw e; }
}
function exactDiv(a: Expr, g: Expr): Expr {
  const { gens, polys: [p, q], dens } = toPolys([a, g]), r = mpDiv(p!.scale(dens[1]!), q!);
  return r ? fromMP(r, gens, dens[0]!) : mul(a, inv(g));
}
/** Remove common factors and normalise signs; both arguments expanded. */
export function reduceFrac(n: Expr, d: Expr): [Expr, Expr] {
  if (n === zero) return d === zero ? [nan, one] : [zero, one];
  if (d === one) return [n, d];
  if (d === zero) return [n, zero];
  try {
    const nd = clearNumericDen(n, d); [n, d] = nd;
    if (n === zero) return [zero, one];
    const { gens, polys: [p, q], dens } = toPolys([n, d]);
    const g = mpGcd(p!, q!);
    let a = p!, b = q!;
    if (!(g.isConst && g.content() === 1n)) { a = mpDiv(p!, g)!; b = mpDiv(q!, g)!; }
    if (b.lead()[1] < 0n) { a = a.neg(); b = b.neg(); }
    const c = rat(dens[1]!, dens[0]!);
    return [fromMP(a.scale(c.p), gens), fromMP(b.scale(c.q), gens)];
  } catch (e) { if (e instanceof NotPolynomial) return [n, d]; throw e; }
}
/** Remove I and square roots of rationals from purely numeric or mixed denominators. */
function clearNumericDen(n: Expr, d: Expr): [Expr, Expr] {
  for (let guard = 0; guard < 4; guard++) {
    let s: Expr | undefined;
    for (const t of addTerms(d)) for (const f of mulFactors(t)) if (f === I || (isPow(f) && isRat(f.base) && isRat(f.exp) && f.exp.q === 2n)) { s = f; break; }
    if (!s) return [n, d];
    const m = dummy('r'), r = s, split = (e: Expr): [Expr, Expr] => { const a: Expr[] = [], b: Expr[] = []; for (const t of addTerms(e)) if (isMul(t) ? t.args.some(f => same(f, r)) : same(t, r)) b.push(div(t, r)); else a.push(t); return [add(...a), add(...b)]; };
    void m;
    const [a, b] = split(d);
    if (a === zero) { n = fexpand(mul(n, r)); d = fexpand(mul(d, r)); continue; }
    const cj = sub(a, mul(b, r));
    n = fexpand(mul(n, cj)); d = fexpand(mul(d, cj));
  }
  return [n, d];
}
const isScalarHead = (e: Expr) => !(e.kind === 'func' && structural.has(e.name));
export function cancel(e: ExprLike): Expr {
  const x = S(e);
  if (!isScalarHead(x)) return mapArgs(x, cancel);
  const [n, d] = asFrac(x);
  return mul(n, inv(d));
}
/** Put sums over a common denominator without cancelling or expanding needlessly. */
export function together(e: ExprLike): Expr {
  const x = S(e);
  const go = (e: Expr): [Expr, Expr] => {
    if (e.kind === 'rat') return [int(e.p), int(e.q)];
    if (isAdd(e)) {
      const ps = e.args.map(go);
      if (ps.every(p => p[1] === one)) return [add(...ps.map(p => p[0])), one];
      // lcm of denominators, factor by factor
      const L = new Map<string, [Expr, Rat]>(); let k = 1n;
      const facs = (d: Expr) => { let c = 1n; const m = new Map<string, [Expr, Rat]>(); for (const f of mulFactors(d)) { if (isInt(f)) { c = f.p; continue; } const [b, x] = genOf(f); m.set(b.key, [b, x]); } return [c, m] as const; };
      const ds = ps.map(p => facs(p[1]));
      for (const [c, m] of ds) { k = (k / bgcd(k, c)) * babs(c); for (const [key, [b, x]] of m) { const h = L.get(key); if (!h || rcmp(h[1], x) < 0) L.set(key, [b, x]); } }
      const num = ps.map((p, i) => { const [c, m] = ds[i]!; return mul(p[0], rat(k, c), ...[...L].map(([key, [b, x]]) => genPow(b, sub(x, m.get(key)?.[1] ?? zero)))); });
      return [add(...num), mul(int(k), ...[...L.values()].map(([b, x]) => genPow(b, x)))];
    }
    if (isMul(e)) { const ps = e.args.map(go), [n, d] = [mul(...ps.map(p => p[0])), mul(...ps.map(p => p[1]))], r = mul(n, inv(d)); return isMul(r) || r.kind === 'rat' ? split(r) : [n, d]; }
    if (isPow(e)) { if (isInt(e.exp)) { const [n, d] = go(e.base); return e.exp.p > 0n ? [pow(n, e.exp), pow(d, e.exp)] : [pow(d, neg(e.exp)), pow(n, neg(e.exp))]; } return split(e); }
    return [mapArgs(e, a => together(a)), one];
  };
  const split = (e: Expr): [Expr, Expr] => { const n: Expr[] = [], d: Expr[] = []; for (const f of mulFactors(e)) { if (isRat(f)) { n.push(int(f.p)); d.push(int(f.q)); } else if (isPow(f) && f.base !== E && isRat(coeffMul(f.exp)[0]) && (coeffMul(f.exp)[0] as Rat).p < 0n && !isAdd(f.exp)) d.push(inv(f)); else n.push(f); } return [mul(...n), mul(...d)]; };
  if (!isScalarHead(x)) return mapArgs(x, together);
  const [n, d] = go(x);
  return d === one ? n : isRat(d) || !isAdd(n) ? mul(gcdTerms(n), inv(d)) : mul(gcdTerms(n), inv(d));
}
/** Pull the rational content (and common monomial) out of a sum without expanding. */
export function gcdTerms(e: Expr, monomial = false): Expr {
  if (!isAdd(e)) return e;
  let g = 0n, l = 1n; const ts = e.args.map(coeffMul);
  if (ts.some(([c]) => !isRat(c))) return e;
  for (const [c] of ts as [Rat, Expr][]) { g = bgcd(g, c.p); l = (l / bgcd(l, c.q)) * c.q; }
  let common: Expr = one;
  if (monomial) {
    let m: Map<string, [Expr, Rat]> | undefined;
    for (const [, t] of ts) { const f = new Map(mulFactors(t).filter(x => x !== one).map(x => { const [b, k] = genOf(x); return [b.key, [b, k] as [Expr, Rat]]; })); if (!m) m = f; else for (const [k, v] of m) { const h = f.get(k); if (!h || rmul(h[1], v[1]).p < 0n) m.delete(k); else if (rcmp(h[1], v[1]) < 0) v[1] = h[1]; } }
    common = mul(...[...m!.values()].map(([b, k]) => genPow(b, k)));
  }
  const k = rat(g, l);
  if (k === one && common === one) return e;
  const inner = add(...ts.map(([c, t]) => mul(rdiv(c as Rat, k), div(t, common))));
  return isAdd(inner) ? (common === one ? (k === one ? inner : new2(k, inner)) : mul(k, common, inner)) : mul(k, common, inner);
}
/** Product of a rational and a sum that is not distributed. */
const new2 = (k: Rat, s: Expr): Expr => hooks.ops.keepCoeff!(k, s);
hooks.ops.keepCoeff = (k: Expr, s: Expr): Expr => (k === one ? s : isAdd(s) ? new (Object.getPrototypeOf(mul(dummy('a'), dummy('b'))).constructor)([k, s]) : mul(k, s));

/** Factor into irreducible factors over the rationals. */
export function factor(e: ExprLike): Expr {
  const x = S(e);
  if (!isScalarHead(x)) return mapArgs(x, factor);
  const [n, d] = asFrac(x);
  if (n === zero) return zero;
  try {
    const { gens, polys, dens } = toPolys([n, d]);
    const [c1, f1] = mpFactor(polys[0]!), [c2, f2] = mpFactor(polys[1]!);
    if (c2 === 0n) return x;
    const show = (fs: [MP, number][], s: number) => fs.map(([p, k]) => pow(fromMP(p, gens), int(s * k)));
    const parts = [...show(f1, 1), ...show(f2, -1)], k = rat(c1 * dens[1]!, c2 * dens[0]!), p = mul(...parts);
    return isAdd(p) ? hooks.ops.keepCoeff!(k, p) : mul(k, p);
  } catch (err) { if (err instanceof NotPolynomial) return mapArgs(x, factor); throw err; }
}
/** [constant, [[factor, multiplicity], ...]] */
export function factorList(e: ExprLike): [Rat, [Expr, number][]] {
  const { gens, polys: [p], dens } = toPolys([fexpand(S(e))]), [c, fs] = mpFactor(p!);
  return [rat(c, dens[0]!), fs.map(([q, k]) => [fromMP(q, gens), k])];
}
export function sqfList(e: ExprLike): [Rat, [Expr, number][]] {
  const { gens, polys: [p], dens } = toPolys([fexpand(S(e))]), [c, q] = p!.prim();
  const m = new Map<number, MP>(); for (const [f, k] of mpSqfAll(q)) m.set(k, m.has(k) ? m.get(k)!.mul(f) : f);
  return [rat(c, dens[0]!), [...m].sort((a, b) => a[0] - b[0]).map(([k, f]) => [fromMP(f, gens), k])];
}
export function gcd(a: ExprLike, b: ExprLike): Expr {
  const x = S(a), y = S(b);
  if (isRat(x) && isRat(y)) return rat(bgcd(x.p * y.q, y.p * x.q), x.q * y.q);
  const { gens, polys: [p, q] } = toPolys([fexpand(x), fexpand(y)]);
  return fromMP(mpGcd(p!, q!), gens);
}
export function lcm(a: ExprLike, b: ExprLike): Expr { const x = S(a), y = S(b), g = gcd(x, y); if (g === zero) return zero; if (isRat(x) && isRat(y)) { const r = rdiv(rmul(x, y), g as Rat); return r.p < 0n ? rneg(r) : r; } return cancel(div(mul(x, y), g)); }
hooks.ops.factor = factor; hooks.ops.cancel = cancel; hooks.ops.together = together;

// ===========================================================================
// Univariate polynomials with expression coefficients
// ===========================================================================
/** Coefficients from low to high degree; the zero polynomial is []. */
export type UP = Expr[];
/** Normal form of a coefficient; zero is recognised reliably for rational functions. */
export const cnorm = (e: Expr): Expr => (isRat(e) || isSym(e) ? e : isNumeric(e) ? hooks.ops.numNormal!(e) : cancel(e));
hooks.ops.numNormal = (e: Expr): Expr => cancel(e);
export const uTrim = (a: UP): UP => { a = a.slice(); while (a.length && a[a.length - 1] === zero) a.pop(); return a; };
const uNorm = (a: UP): UP => uTrim(a.map(cnorm));
export const uAdd = (a: UP, b: UP): UP => uNorm(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => add(a[i] ?? zero, b[i] ?? zero)));
export const uScale = (a: UP, k: Expr): UP => uNorm(a.map(c => mul(c, k)));
export const uSub = (a: UP, b: UP): UP => uAdd(a, b.map(neg));
export const uMul = (a: UP, b: UP): UP => { if (!a.length || !b.length) return []; const r: Expr[][] = Array.from({ length: a.length + b.length - 1 }, () => []); a.forEach((x, i) => b.forEach((y, j) => r[i + j]!.push(mul(x, y)))); return uNorm(r.map(t => add(...t))); };
export function uDivmod(a: UP, b: UP): [UP, UP] {
  if (!b.length) throw new RangeError('polynomial division by zero');
  const r = a.slice(), q: UP = Array(Math.max(0, a.length - b.length + 1)).fill(zero), li = cnorm(inv(b[b.length - 1]!));
  for (let i = a.length - b.length; i >= 0; i--) { const c = cnorm(mul(r[i + b.length - 1]!, li)); q[i] = c; if (c !== zero) for (let j = 0; j < b.length; j++) r[i + j] = cnorm(sub(r[i + j]!, mul(c, b[j]!))); }
  return [uTrim(q), uTrim(r.slice(0, Math.min(r.length, b.length - 1)))];
}
export const uMonic = (a: UP): UP => (a.length ? uScale(a, inv(a[a.length - 1]!)) : a);
export const uGcd = (a: UP, b: UP): UP => { while (b.length) [a, b] = [b, uDivmod(a, b)[1]]; return uMonic(a); };
/** Solve s*a + t*b = c with deg s < deg b (a, b coprime). */
export function uGcdex(a: UP, b: UP, c: UP): [UP, UP] {
  let r0 = a, r1 = b, s0: UP = [one], s1: UP = [];
  while (r1.length) { const [q, r] = uDivmod(r0, r1); [r0, r1, s0, s1] = [r1, r, s1, uSub(s0, uMul(q, s1))]; }
  const s = uDivmod(uMul(uScale(s0, inv(r0[0]!)), c), b)[1];
  return [s, uDivmod(uSub(c, uMul(s, a)), b)[0]];
}
export const uDiff = (a: UP): UP => uTrim(a.map((c, i) => mul(int(i), c)).slice(1));
export const uExpr = (a: UP, x: Expr): Expr => add(...a.map((c, i) => mul(c, pow(x, int(i)))));
/** Coefficients of a polynomial in x, or undefined when e is not polynomial in x. */
export function polyIn(e: Expr, x: Expr): UP | undefined {
  const r: Expr[][] = [];
  for (const t of addTerms(freeOf(e, x) ? e : fexpand(e))) {
    let k = 0; const c: Expr[] = [];
    for (const f of mulFactors(t)) {
      if (same(f, x)) k += 1;
      else if (isPow(f) && same(f.base, x) && isInt(f.exp) && f.exp.p > 0n && f.exp.p < 5000n) k += Number(f.exp.p);
      else if (freeOf(f, x)) c.push(f);
      else return undefined;
    }
    (r[k] ??= []).push(mul(...c));
  }
  return uTrim(Array.from(r, t => (t ? add(...t) : zero)));
}
/** Numerator and denominator polynomials in x of a rational function. */
export function ratIn(e: Expr, x: Expr): [UP, UP] | undefined {
  const [n, d] = asFrac(e), a = polyIn(n, x), b = polyIn(d, x);
  return a && b && b.length ? [a, b] : undefined;
}
export const degree = (e: ExprLike, x: ExprLike): number => { const p = polyIn(S(e), S(x)); if (!p) throw new NotPolynomial(`not a polynomial in ${S(x)}`); return p.length ? p.length - 1 : -Infinity; };
/** All coefficients, highest degree first (SymPy's Poly.all_coeffs). */
export const allCoeffs = (e: ExprLike, x: ExprLike): Expr[] => { const p = polyIn(S(e), S(x)); if (!p) throw new NotPolynomial(`not a polynomial in ${S(x)}`); return p.length ? p.slice().reverse() : [zero]; };
const need = (e: ExprLike, x: Expr): UP => { const p = polyIn(S(e), x); if (!p) throw new NotPolynomial(`not a polynomial in ${x}`); return uNorm(p); };
export const pdiv = (a: ExprLike, b: ExprLike, x: ExprLike): [Expr, Expr] => { const v = S(x), [q, r] = uDivmod(need(a, v), need(b, v)); return [uExpr(q, v), uExpr(r, v)]; };
export const quo = (a: ExprLike, b: ExprLike, x: ExprLike): Expr => pdiv(a, b, x)[0];
export const rem = (a: ExprLike, b: ExprLike, x: ExprLike): Expr => pdiv(a, b, x)[1];
export function uResultant(a: UP, b: UP): Expr {
  if (!a.length || !b.length) return zero;
  let r: Expr = one;
  while (b.length > 1) {
    if (a.length < b.length) { if ((a.length - 1) * (b.length - 1) % 2) r = neg(r); [a, b] = [b, a]; if (b.length <= 1) break; }
    const [, m] = uDivmod(a, b);
    if (!m.length) return zero;
    const da = a.length - 1, db = b.length - 1, dm = m.length - 1;
    r = cnorm(mul(r, (da * db) % 2 ? none : one, pow(b[db]!, int(da - dm))));
    a = b; b = m;
  }
  return cnorm(mul(r, pow(b[0]!, int(a.length - 1))));
}
export const resultant = (a: ExprLike, b: ExprLike, x: ExprLike): Expr => { const v = S(x); return uResultant(need(a, v), need(b, v)); };
export const discriminant = (e: ExprLike, x: ExprLike): Expr => { const v = S(x), p = need(e, v), n = p.length - 1; return cnorm(mul((n * (n - 1) / 2) % 2 ? none : one, div(uResultant(p, uDiff(p)), p[n]!))); };
/** Squarefree-power factors of a polynomial in x over Q(parameters). */
export function uFactor(p: UP, x: Expr): [Expr, [UP, number][]] {
  const e = uExpr(p, x), [n, d] = asFrac(e);
  const { gens, polys: [q], dens } = toPolys([n], [x]), [c, fs] = mpFactor(q!);
  let k: Expr = div(rat(c, dens[0]!), d); const out: [UP, number][] = [];
  for (const [f, m] of fs) { const u = polyIn(fromMP(f, gens), x)!; if (u.length <= 1) k = mul(k, pow(u[0]!, int(m))); else out.push([u, m]); }
  return [k, out];
}
/** Partial fractions as polynomial part and [numerator, factor, power] triples. */
export function partials(num: UP, den: UP, x: Expr): [UP, [UP, UP, number][]] {
  const [q, r0] = uDivmod(num, den), [k, fs] = uFactor(den, x), out: [UP, UP, number][] = [];
  let r = uScale(r0, inv(k)), pws = fs.map(([f, m]) => { let p: UP = [one]; for (let i = 0; i < m; i++) p = uMul(p, f); return p; });
  for (let i = 0; i < fs.length; i++) {
    const rest = pws.slice(i + 1).reduce((a, b) => uMul(a, b), [one] as UP);
    let a: UP;
    if (i < fs.length - 1) { const [s, t] = uGcdex(rest, pws[i]!, r); a = s; r = t; } else a = r;
    const [f, m] = fs[i]!;
    for (let j = m; j >= 1 && a.length; j--) { const [qq, rr] = uDivmod(a, f); if (rr.length) out.push([rr, f, j]); a = qq; }
  }
  return [q, out];
}
export function apart(e: ExprLike, v?: ExprLike): Expr {
  const x0 = S(e), x = v === undefined ? x0.freeSymbols[0] : S(v);
  if (!x) return x0;
  const r = ratIn(x0, x);
  if (!r) return x0;
  const [q, ps] = partials(r[0], r[1], x);
  return add(...q.map((c, i) => mul(c, pow(x, int(i)))), ...ps.map(([n, f, k]) => { const [a, b] = asFrac(uExpr(n, x)); return mul(factor(a), inv(b), pow(uExpr(f, x), int(-k))); }));
}
/** Collect terms by powers of x (or of several symbols, in order). */
export function collect(e: ExprLike, v: ExprLike | ExprLike[]): Expr {
  const ex = expand(S(e), { log: false, powerBase: false, powerExp: false }), vs = (Array.isArray(v) ? v : [v]).map(S), x = vs[0]!;
  if (isFunc(x, 'Tuple') || isFunc(x, 'List')) return collect(ex, [...x.args]);
  const m = new Map<string, [Expr, Expr[]]>();
  for (const t of addTerms(ex)) {
    const hit: Expr[] = [], rest: Expr[] = [];
    for (const f of mulFactors(t)) (same(f, x) || (isPow(f) && same(f.base, x)) ? hit : rest).push(f);
    const k = mul(...hit), h = m.get(k.key);
    if (h) h[1].push(mul(...rest)); else m.set(k.key, [k, [mul(...rest)]]);
  }
  return add(...[...m.values()].map(([k, r]) => { const c = add(...r), d = vs.length > 1 ? collect(c, vs.slice(1)) : c; return k === one ? d : isAdd(d) ? mul(k, d) : mul(k, d); }));
}

// ===========================================================================
// Groebner bases
// ===========================================================================
export type Order = 'lex' | 'grevlex' | 'grlex';
const cmpOrd: Record<Order, (a: Mono, b: Mono) => number> = {
  lex,
  grlex: (a, b) => sum(a) - sum(b) || lex(a, b),
  grevlex: (a, b) => { const d = sum(a) - sum(b); if (d) return d; for (let i = a.length - 1; i >= 0; i--) if (a[i] !== b[i]) return b[i]! - a[i]!; return 0; },
};
const sum = (m: Mono) => m.reduce((a, b) => a + b, 0);
const leadBy = (f: MP, c: (a: Mono, b: Mono) => number): [Mono, bigint] => { let b: [Mono, bigint] | undefined; for (const t of f.t.values()) if (!b || c(t[0], b[0]) > 0) b = t; return b!; };
function normalForm(f: MP, G: { p: MP; m: Mono; c: bigint }[], cmp: (a: Mono, b: Mono) => number): MP {
  let r = new MP(f.n), work = new MP(f.n, new Map(f.t));
  while (!work.isZero) {
    const [m, c] = leadBy(work, cmp), g = G.find(g => g.m.every((x, i) => x <= m[i]!));
    if (!g) { r.acc(m, c); work.acc(m, -c); continue; }
    const d = bgcd(c, g.c), a = babs(g.c) / d, b = (g.c < 0n ? -c : c) / d, sh = m.map((x, i) => x - g.m[i]!);
    if (a !== 1n) { work = work.scale(a); r = r.scale(a); }
    for (const [m2, c2] of g.p.t.values()) work.acc(m2.map((x, i) => x + sh[i]!), -b * c2);
    if (a !== 1n && work.t.size + r.t.size < 400) { const ct = bgcd(work.content(), r.content()); if (ct > 1n) { work = work.divc(ct); r = r.divc(ct); } }
  }
  return r.isZero ? r : r.divc(leadBy(r, cmp)[1] < 0n ? -r.content() : r.content());
}
export function groebnerMP(F: MP[], order: Order = 'lex', limit = 4000): MP[] {
  const cmp = cmpOrd[order], mk = (p: MP) => { const [m, c] = leadBy(p, cmp); return { p, m, c }; };
  const G = F.filter(f => !f.isZero).map(f => mk(f.prim()[1])), lcmM = (a: Mono, b: Mono) => a.map((x, i) => Math.max(x, b[i]!));
  let pairs: [number, number, Mono][] = [];
  for (let i = 0; i < G.length; i++) for (let j = 0; j < i; j++) pairs.push([j, i, lcmM(G[i]!.m, G[j]!.m)]);
  let steps = 0;
  while (pairs.length) {
    if (++steps > limit) throw new RangeError('Groebner basis computation exceeded the step limit');
    let b = 0; for (let k = 1; k < pairs.length; k++) if (sum(pairs[k]![2]) < sum(pairs[b]![2])) b = k;
    const [i, j, L] = pairs.splice(b, 1)[0]!, f = G[i]!, g = G[j]!;
    if (sum(L) === sum(f.m) + sum(g.m)) continue;
    if (G.some((h, k) => k !== i && k !== j && h.m.every((x, q) => x <= L[q]!) && !pairs.some(p => (p[0] === Math.min(i, k) && p[1] === Math.max(i, k)) || (p[0] === Math.min(j, k) && p[1] === Math.max(j, k))))) continue;
    const d = bgcd(f.c, g.c), sh = (p: MP, m: Mono, k: bigint) => { const r = new MP(p.n); for (const [m2, c] of p.t.values()) r.acc(m2.map((x, q) => x + L[q]! - m[q]!), c * k); return r; };
    const r = normalForm(sh(f.p, f.m, g.c / d).sub(sh(g.p, g.m, f.c / d)), G, cmp);
    if (r.isZero) continue;
    if (r.isConst) return [MP.const(r.n, 1n)];
    const h = mk(r); G.push(h);
    for (let k = 0; k < G.length - 1; k++) pairs.push([k, G.length - 1, lcmM(G[k]!.m, h.m)]);
  }
  const min = G.filter((g, i) => !G.some((h, k) => k !== i && h.m.every((x, q) => x <= g.m[q]!) && (h.m.some((x, q) => x < g.m[q]!) || k < i)));
  return min.map((g, i) => normalForm(g.p, min.filter((_, k) => k !== i), cmp)).sort((a, b) => cmp(leadBy(b, cmp)[0], leadBy(a, cmp)[0]));
}
/** Reduced Groebner basis with primitive integer coefficients. */
export function groebner(F: ExprLike[], gens: ExprLike[], order: Order = 'lex'): Expr[] {
  const vs = gens.map(S), { gens: g, polys } = toPolys(F.map(f => fexpand(S(f))), vs);
  return groebnerMP(polys, order).map(p => fromMP(p, g));
}
export const isPolyIn = (e: Expr, xs: Sym[]): boolean => xs.every(x => polyIn(e, x) !== undefined);
export { rfloor, radd, bmod, Func, isFunc, isNum, has, diff, subs, two, byKey };
hooks.ops.polyIn = polyIn;
hooks.ops.gcdExpr = (a: Expr, b: Expr): Expr => gcd(asFrac(a)[0], asFrac(b)[0]);
hooks.ops.asFrac = asFrac;
