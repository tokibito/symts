/** Expressions whose printed result must be identical to SymPy 1.14.0. */
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { Func, evaluate, format, symbol } from '../src/index.ts';

const cases = JSON.parse(readFileSync(new URL('./fixtures/sympy-1.14.json', import.meta.url), 'utf8')) as [string, string][];
const locals: Record<string, unknown> = { r: symbol('r', { real: true }) };
for (const s of 'x y z a b c t'.split(' ')) locals[s] = symbol(s);
for (const s of 'n k m'.split(' ')) locals[s] = symbol(s, { integer: true });
for (const s of 'p q'.split(' ')) locals[s] = symbol(s, { positive: true });
for (const s of 'f g'.split(' ')) locals[s] = (...a: any[]) => new Func(s, a);

test(`matches SymPy 1.14 output (${cases.length} cases)`, () => {
  const bad = cases.flatMap(([src, want]) => { let got: string; try { got = format(evaluate(src, { locals })); } catch (e) { got = `! ${(e as Error).message}`; } return got === want ? [] : [`${src}\n  want ${want}\n  got  ${got}`]; });
  assert.equal(bad.length, 0, bad.join('\n'));
});
