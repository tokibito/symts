# symts

SymPy と同じ感覚で使える、TypeScript 製の数式処理ライブラリです。ブラウザと Node.js で動き、実行時の依存モジュールはありません。

```ts
import { evaluate, integrate, solve, symbol, sin } from 'symts';

const x = symbol('x');
String(integrate(x.mul(sin(x)), x));            // -x*cos(x) + sin(x)
solve('x**2 - 2').map(String);                  // ['-sqrt(2)', 'sqrt(2)']
String(evaluate('limit((1 + 1/x)**x, x, oo)')); // E
```

## 使い始める

npm には未公開です。GitHub から直接インストールできます。

```bash
npm install github:tokibito/symts
```

ブラウザ用の計算ノートは <https://tokibito.github.io/symts/> で試せます。手元で動かすには、リポジトリを取得して次を実行し、`http://localhost:8080/` を開きます。

```bash
npm ci
```

```bash
npm run demo
```

バンドラーなしでも `dist/index.js` を ES モジュールとして直接読み込めます。

## 2 通りの使い方

**SymPy の書き方をそのまま評価する。** `evaluate` は登録済みのコマンドだけを呼び出し、コードは実行しません。利用者が入力した文字列をそのまま渡せます。

```ts
import { evaluate, format, toLatex, toMathML, Session } from 'symts';

const v = evaluate('Matrix([[1, 2], [3, 4]]).eigenvals()');
format(v);    // {5/2 - sqrt(33)/2: 1, 5/2 + sqrt(33)/2: 1}
toLatex(v);   // LaTeX（KaTeX などに渡す）
toMathML(v);  // MathML（ブラウザがそのまま描画できる）

const s = new Session();
s.run('f(t) = t**2 + 1');
String(s.run('integrate(f(x), (x, 0, 3))')); // 12
```

**TypeScript の関数とメソッドで組み立てる。** 数式を受け取る引数には、式・数値・bigint・文字列のどれでも渡せます。

```ts
import { symbol, S, lambdify, Matrix } from 'symts';

const x = symbol('x', { positive: true });
String(x.pow(2).add(1).diff(x));              // 2*x
String(S('sin(x)').integrate(['x', 0, 'pi'])); // 2
S('zeta(3)').evalf(40).toString();            // 任意精度
lambdify('x', 'exp(-x**2)')(0.5);             // 高速な数値関数（eval 不使用）
String(Matrix.from([[2, 1], [1, 2]]).inv());
```

ES モジュールには演算子のオーバーロードがないため、`x + 1` は `x.add(1)` と書くか、文字列で渡します。

## できること

| 分野 | 主な機能 |
| --- | --- |
| 数と式 | 任意桁の整数・有理数、任意精度の実数と複素数、仮定（`positive`、`integer` など）、代入 |
| 変形 | `simplify` `expand` `factor` `cancel` `together` `apart` `collect` `trigsimp` `powsimp` `radsimp` `sqrtdenest` `logcombine` `nsimplify` |
| 微積分 | `diff` `integrate`（不定・定・広義・多重） `limit`（Gruntz 法） `series` `residue` `summation` `product` |
| 方程式 | 代数・超越・連立方程式、不等式、`solveset`、`nsolve`、`dsolve` |
| 行列 | 行列式、逆行列、固有値、Jordan 標準形、LU / QR / Cholesky 分解、行列指数関数 |
| 多項式 | 因数分解、GCD、終結式、Gröbner 基底、数値根 |
| 整数・論理・集合 | 素因数分解、素数判定、合同式、真理値の簡約と充足可能性、区間と和集合 |
| 特殊関数 | ガンマ、ゼータ、誤差関数、Bessel、Lambert W、多重対数、楕円積分、直交多項式など |
| 変換・出力 | Laplace 変換と逆変換、Fourier 級数、文字列、LaTeX、MathML |

SymPy の全機能ではありません。物理、幾何、統計、テンソル、偏微分方程式、非可換な記号などは未対応です。詳しくは [SymPy との違い](docs/SYMPY_DIFFERENCES.md) を参照してください。

## 答えが求まらないとき

- 積分・極限・総和は、`Integral(...)` のような**未評価の式**を返します。`result.has('Integral')` で判定でき、数値だけ必要なら `result.evalf()` を使えます。
- `solve` は `SolveError`、`dsolve` は `OdeError` を投げます。
- 積分は既定で 4 秒で打ち切ります。`integrationSettings.timeout` で変更できます。ほかの処理は `withTimeLimit(ms, fn)` で制限できます。画面を止めたくない場合は、デモと同じように Web Worker で動かしてください。

## 開発

```bash
npm test
```

テストは次の 4 種類です。

- SymPy 1.14.0 の出力と文字列が完全に一致するかの照合（519 式）
- SymPy の不具合に対する回帰テスト
- ランダムに作った式で、変形の前後の値が変わらないことの確認
- API の単体テスト

設計と判断の記録は [docs/DESIGN.md](docs/DESIGN.md) にあります。

## ライセンス

BSD 3-Clause。SymPy のコードは含みません。API と表示形式を SymPy に合わせ、アルゴリズムは独自に実装しています。
