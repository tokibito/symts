# SymPy との違い

比較対象は SymPy 1.14.0 です。この文書の SymPy の結果は、すべて実際に実行して確認しました。

## 直した不具合

### 誤った値を返すもの

| 入力 | SymPy 1.14.0 | symts |
| --- | --- | --- |
| `integrate(Abs(sin(x)+cos(x)), (x, -pi, pi))` | `2 + 2*sqrt(2)`（約 4.83） | `4*sqrt(2)`（約 5.66） |
| `integrate(sqrt(cos(x)**2), (x, -pi, pi))` | `2` | `4` |
| `integrate(Max(sin(x), 0), (x, -pi, pi))` | `0` | `2` |
| `summation(1/((k-2)*(k-3)), (k, 1, n))` | すべての n で `-1/2 - 1/(n - 2)` | n < 2 では同じ式、n ≥ 2 では `zoo`（k = 2 が極のため） |

最初の 3 つは数値積分でも確認しました。原因は、絶対値や `Max` の切り替わり点を積分区間の一部でしか見つけていないことです。symts は区間内の切り替わり点をすべて求めて分割し、結果を数値積分と照合します。

### 不正な形や、誤解を招く結果

| 入力 | SymPy 1.14.0 | symts |
| --- | --- | --- |
| `limit(exp(x)*sin(x), x, oo)` | `oo*sign(AccumBounds(-1, 1))` | `AccumBounds(-oo, oo)` |
| `limit((-1)**x/x, x, oo)` | `NotImplementedError` | `0` |
| `solve(sqrt(x**2) - x, x)` | `[]`（解なしに見える） | 「孤立した点ではなく、ある範囲全体で成り立つ」というエラー |
| `solve(x/x - 1, x)` | `[]` | 「どの値でも成り立つ」というエラー |
| `solve(Abs(x) - 1, x)` | `NotImplementedError` | `[-1, 1]` |
| `diff(Abs(x), x)` | `re(x)` と `im(x)` の未評価の微分を含む式 | `sign(x)` |

`parse_expr` と `sympify` は内部で Python の `eval` を使うため、信頼できない入力には使えません。symts は独自の構文解析器で処理し、コードを実行しません。

### SymPy が評価できず、symts が閉形式を返す例

| 入力 | symts |
| --- | --- |
| `integrate(floor(x), (x, 0, 3))` | `3` |
| `integrate(Mod(x, 1), (x, 0, 3))` | `3/2` |
| `integrate(sqrt(1+cos(x)), (x, 0, 2*pi))` | `4*sqrt(2)` |
| `integrate(sqrt(tan(x)), (x, 0, pi/2))` | `sqrt(2)*pi/2` |
| `product(1-1/k**2, (k, 2, oo))` | `1/2` |
| `summation(cos(k), (k, 1, n))` | `sin(n + 1/2)/(2*sin(1/2)) - 1/2` |
| `simplify(sqrt(5+2*sqrt(6)))` | `sqrt(2) + sqrt(3)` |

逆に、SymPy だけが解ける問題もあります。

## 意図して変えたところ

| 項目 | symts の動作 | 理由 |
| --- | --- | --- |
| 絶対値を含む微積分と方程式 | 変数を実数として扱う | 計算機としての用途では実数が普通で、SymPy の結果は使いにくい |
| 実根が 3 つの 3 次方程式 | `cos` を使った実数の形で返す | Cardano の公式では虚数単位が残り、数値化で虚部の誤差が出る |
| 連立方程式の `solve` | 常に「変数名 → 値」のオブジェクトの配列 | SymPy は状況により辞書やタプルのリストに変わる |
| 不等式の解 | `(x > 1) \| (x < -1)` | `-oo < x` のような自明な条件を省く |
| `==` | 方程式 `Eq` として解釈する | SymPy の `==` は構造の比較。symts では `equals()` を使う |
| `^` と `2x` | べき乗と積として解釈する | 電卓としての入力を受け付けるため |
| `(1/2)**n`、`12**(1/3)`、`sqrt(I)` | `2**(-n)`、`2**(2/3)*3**(1/3)`、`(-1)**(1/4)` に統一 | 同じ値の式が必ず同じ形になり、自動で打ち消し合う |
| `series(x**x, x, 0, 3)` の剰余項 | `O(x**3*log(x)**3)`（SymPy と同じ） | 対数を含む場合、`O(x**3)` では誤りになる |

SymPy に合わせたもの:

- `limit` は既定で右側極限です。
- `summation(k, (k, 5, 1))` のような逆順の範囲は Karr の規約に従い、`-9` を返します。
- `solve` は周期解の代表だけを返します。すべての解は `solveset` で得られます。

## 未対応

- SymPy の `physics` `geometry` `stats` `tensor` `diffgeom` `combinatorics`（置換群など） `crypto` `plotting`
- 非可換な記号、記号サイズの行列（`MatrixSymbol`）、疎行列
- 一般の超幾何関数 `hyper` と Meijer G 関数（内部で扱える範囲は初等関数などに直して返します）
- 代数体上の因数分解（`factor(..., extension=...)`）
- 偏微分方程式、非線形の連立微分方程式、級数解
- 完全な Risch 法（閉形式がないことの証明はしません）
- `Mellin` 変換と一般の `Fourier` 変換
- 2 次元のテキスト表示（`pprint`）
