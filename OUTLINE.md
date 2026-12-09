# 証明のアウトライン

Gelfond–Schneider の定理の証明の流れを，数学の言葉で述べる．
各段階に，それを形式化したモジュールへのリンクを付けた．
モジュールの構成と補題の名前の詳しい対応は [全体の構造](STRUCTURE.md) にある．

証明は Waldschmidt, *Transcendence Methods*（1979）§2.1 の Gelfond の方法に従う．
ただし，形式化しやすいように次の点を変えている．

- 複素解析（周回積分，Schwarz の補題の通常の証明，零点の位数）を使わない．
  整函数を冪級数の係数の列で表し，重み付き $\ell^1$ ノルム $\lVert g\rVert_R := \sum_k \lvert g_k\rvert R^k$ で評価する．
- 「零点の位数が最小になる点を選ぶ」操作を使わない．代わりに，零点の範囲を一段ずつ広げる帰納法にする．
- 代数的数の共役や特性多項式を使わない．Liouville 型の不等式は，Siegel の補題で作った多項式から示す．
- 肯定形の主定理では，代数学の基本定理（多項式の根の存在）を使わない．

## 0. 主張と記号

$E$ を複素指数函数，$\lambda, \beta \in \mathbb{C}$ とし，$\alpha = E(\lambda)$，$\gamma = E(\beta\lambda)$ とおく．
$\lambda \ne 0$，$\alpha$ と $\beta$ は代数的，$\beta \notin \mathbb{Q}$ とする．

- **否定形**（[`Theorem`](src/GelfondSchneider/Theorem.lagda.md)）：$\gamma$ が代数的だと仮定して矛盾を導く．
  これで「$f(\gamma) = 0$ なら $f = 0$」が言える（多項式が $0$ かどうかは決定可能なので，$f \ne 0$ から矛盾を出せばよい）．
- **肯定形**（[`StrongTheorem`](src/GelfondSchneider/StrongTheorem.lagda.md)）：$f \ne 0$ のとき $\lvert f(\gamma)\rvert > 0$ を示す．
  $\gamma$ が代数的だと仮定することはできないので，§3 の量的な議論が要る．

## 1. 道具

- **指数函数**（[`Analysis.Exponential`](src/GelfondSchneider/Analysis/Exponential.lagda.md)）：
  $E$ は部分和 $\sum_{k<n} z^k/k!$ の極限として指定する．その存在，一意性，加法公式 $E(z + w) = E(z)E(w)$ を示す．
  証明で使う $E$ の性質は加法公式と，係数の列 $1/k!$ だけである．
- **座標系**（[`Gelfond.Coordinates`](src/GelfondSchneider/Gelfond/Coordinates.lagda.md)，[`Gelfond.CoordinateArithmetic`](src/GelfondSchneider/Gelfond/CoordinateArithmetic.lagda.md)）：
  代数的数 $x_1, \ldots, x_m$ の多項式の値を，整数の座標ベクトルで表す仕組み．
  $x_i$ の整数係数多項式の主係数を $a_i$ とすると，$a_i x_i$ はモニックな整数係数多項式の根なので，
  単項式 $\prod_i (a_i x_i)^{n_i}$（$n_i < \deg$）の整数係数の一次結合で積が閉じる．
  積の座標のノルムは $\lVert \mathrm{coord}(xy)\rVert_1 \le C\,\lVert \mathrm{coord}\,x\rVert_1 \lVert \mathrm{coord}\,y\rVert_1$ で抑えられる．
  生成元は基底でなくてよく，座標から $\mathbb{C}$ への評価だけを使う．
- **Siegel の補題**（[`Combinatorics.Siegel`](src/GelfondSchneider/Combinatorics/Siegel.lagda.md)）：
  未知数が方程式より多い整数係数の一次方程式系は，係数の大きさで抑えられた $0$ でない整数解をもつ（鳩の巣原理）．
- **Liouville 型の不等式**（[`Gelfond.Liouville`](src/GelfondSchneider/Gelfond/Liouville.lagda.md)）：
  座標が小さい元 $\xi$ の値 $\lvert\xi\rvert$ が十分小さければ $\xi = 0$．
  座標の冪 $1, \xi, \ldots, \xi^D$ に Siegel の補題を使って，$P(\xi) = 0$ となる整数係数の $P \ne 0$ を作る．
  $P = X^k P'$（$P'(0) \ne 0$）と分けると，$\lvert P'(\xi) - P'(0)\rvert < 1 \le \lvert P'(0)\rvert$ から矛盾が出る．
- **$\ell^1$ 形の Schwarz の補題と Cauchy の不等式**（[`Gelfond.Schwarz`](src/GelfondSchneider/Gelfond/Schwarz.lagda.md)）：
  冪級数 $g$ が点 $\zeta$ で $0$ になれば $g = (z - \zeta)q$ と割れて，$q$ の $\ell^1$ ノルムは $g$ の $\ell^1$ ノルムで抑えられる．
  これを繰り返すと，多くの零点をもつ冪級数は小さい円の上で小さい，という評価が得られる．
- **Vandermonde 型の一意性**（[`Combinatorics.Vandermonde`](src/GelfondSchneider/Combinatorics/Vandermonde.lagda.md)）：
  互いに離れた節点 $w_1, \ldots, w_n$ について，$\sum_j c_j w_j^t = 0$（$t < n$）なら $c = 0$．

## 2. 否定形の証明（[`Gelfond`](src/GelfondSchneider/Gelfond/Core.lagda.md)）

$\alpha, \beta, \gamma$ がすべて代数的だと仮定して，矛盾を導く．
$(\alpha, \beta, \gamma)$ の座標系を一つ固定する．

### 2.1 補助函数（[`Gelfond.AuxiliarySeries`](src/GelfondSchneider/Gelfond/AuxiliarySeries.lagda.md)）

整数 $p(a, b)$（$0 \le a, b \le L$）を係数とする
$$
F(z) = \sum_{0 \le a, b \le L} p(a,b)\,E\bigl((a + b\beta)\lambda z\bigr)
$$
を考える．加法公式から，$F$ の $t$ 階微分の整数点 $h$ での値を $\lambda^t$ で割ったものは
$$
F_t(h) = \sum_{a,b} p(a,b)\,(a + b\beta)^t\,\alpha^{ah}\gamma^{bh}
$$
で，これは $\alpha, \beta, \gamma$ の整数係数多項式の値なので，座標系の上で整数の座標をもつ．

パラメータは，大きな $N$ に対して $L = N^4$，$T = N^6$，$H = N$ と取る（[`Gelfond.Parameters`](src/GelfondSchneider/Gelfond/Parameters.lagda.md)）．
$M \ge N$ についての主張 $(\mathrm{II})_M$ を「$t < M^6$，$h < M$ のすべてで $F_t(h) = 0$」とする．

### 2.2 出発点：Siegel の補題（[`Gelfond.Siegel`](src/GelfondSchneider/Gelfond/Siegel.lagda.md)）

$(\mathrm{II})_N$ の各式 $F_t(h) = 0$ を座標ごとに書くと，未知数 $p(a,b)$ についての整数係数の一次方程式になる．
未知数は $(L+1)^2 \approx N^8$ 個，方程式は（座標系の次元）$\times N^7$ 個程度なので，$N$ が大きければ未知数のほうが多い．
Siegel の補題から，$(\mathrm{II})_N$ を満たし，大きさが抑えられた $p \ne 0$ が得られる．

### 2.3 外挿：$(\mathrm{II})_M \Rightarrow (\mathrm{II})_{M+1}$（[`Gelfond.Extrapolation`](src/GelfondSchneider/Gelfond/Extrapolation.lagda.md)）

$t_1 < (M+1)^6$，$h_1 \le M$ について $F_{t_1}(h_1) = 0$ を示す．次の二つの評価が両立しないことによる．

- **解析的な上界**：$(\mathrm{II})_M$ から，$F$ の $t_1$ 階微分は $0, 1, \ldots, M-1$ の各点で高い位数の零点をもつ．
  $\ell^1$ 形の Schwarz の補題（半径 $R = M^3$）と Cauchy の不等式から，$\lvert F_{t_1}(h_1)\rvert$ はおよそ $M^{-2M^7}$ 以下になる．
- **算術的な下界**：$F_{t_1}(h_1)$ は座標の大きさが抑えられた元なので，Liouville 型の不等式から，$0$ でなければある量より大きい．

パラメータの不等式（[`Gelfond.Parameters`](src/GelfondSchneider/Gelfond/Parameters.lagda.md)）から，$N$ が大きければ上界が下界より小さくなるので，$F_{t_1}(h_1) = 0$ である．
この不等式は，自然数の冪の単調性だけで示している．

### 2.4 結論：Vandermonde（[`Gelfond.Conclusion`](src/GelfondSchneider/Gelfond/Conclusion.lagda.md)）

外挿を $M = N, \ldots, N^2 - 1$ と繰り返すと $(\mathrm{II})_{N^2}$ が得られる．特に $h = 0$，$t < (L+1)^2 \le N^{12}$ で
$$
F_t(0) = \sum_{a,b} p(a,b)\,(a + b\beta)^t = 0 .
$$
$\beta \notin \mathbb{Q}$ なので，節点 $a + b\beta$ は互いに等しくない．
目標が否定形なので，二重否定の中で「等しくない」から「離れている」に移れる．
Vandermonde 型の一意性から $p = 0$ となり，$p \ne 0$ に矛盾する．

[`Gelfond.Core`](src/GelfondSchneider/Gelfond/Core.lagda.md) の `gelfond-core` がこの流れを組み立てたもので，[`Theorem`](src/GelfondSchneider/Theorem.lagda.md) はそこから主定理を導く．

## 3. 肯定形の証明（[`Gelfond.Approximate`](src/GelfondSchneider/Gelfond/Approximate/Core.lagda.md)）

### 3.1 簡約

$f \ne 0$ を固定する．データから計算できる自然数 $Q$ があって，
$$
\neg\bigl((Q+1)\lvert f(\gamma)\rvert < 1\bigr)
$$
となることを示す（`gelfond-core-approximate`）．
実数は位置づけられている（$a < b$ なら任意の $x$ について $a < x$ か $x < b$）ので，$x = (Q+1)\lvert f(\gamma)\rvert$ と $0 < 1$ に使うと，
$x < 1$ の場合は上の主張に矛盾し，$0 < x$ の場合は $\lvert f(\gamma)\rvert > 0$ が得られる．
これが [`StrongTheorem`](src/GelfondSchneider/StrongTheorem.lagda.md) の組み立てである．

大事なのは，$Q$ が $\lvert f(\gamma)\rvert$ を知らずに決まることである．
そのため，否定形の証明で「$\gamma$ は代数的」を使っていた箇所を，すべて誤差つきの議論に置き換える．

### 3.2 近似座標系（[`Gelfond.Approximate.Definitions`](src/GelfondSchneider/Gelfond/Approximate/Definitions.lagda.md)）

**近似座標系**とは，§1 の座標系と同じ整数データで，積の構造定数の等式だけが誤差 $\eta$ つきの不等式になったものである．

- $(\alpha, \beta)$ は本当に代数的なので，厳密な座標系を使う．
- $\gamma$ については，$f(\gamma)$ が小さいことから，$z = a_f\gamma$ がモニックな多項式の「ほぼ根」であることを使う．
  欠損は $a_f^{D}\gamma f(\gamma)$ で，これが誤差になる（[`Gelfond.Approximate.SingleCoordinates`](src/GelfondSchneider/Gelfond/Approximate/SingleCoordinates.lagda.md)）．
- 二つのテンソル積を取ると，誤差 $\eta = C\lvert f(\gamma)\rvert$ の近似座標系が得られる（[`Gelfond.Approximate.Coordinates`](src/GelfondSchneider/Gelfond/Approximate/Coordinates.lagda.md)）．

和と整数倍の値は厳密なまま，積と冪の値には $\eta$ に比例する誤差が乗る（[`Gelfond.Approximate.Errors`](src/GelfondSchneider/Gelfond/Approximate/Errors.lagda.md)）．

### 3.3 Gelfond の方法をやり直す

1. **近似 Liouville**（[`Gelfond.Approximate.SmallRoots`](src/GelfondSchneider/Gelfond/Approximate/SmallRoots.lagda.md)，[`Gelfond.Approximate.Liouville`](src/GelfondSchneider/Gelfond/Approximate/Liouville.lagda.md)）：
   座標の小さい元の値が十分小さければ，その値は $\eta$ で抑えられる．
   出力が入力の誤差によらず $\eta$ だけで決まるので，外挿の各段で値を「$\eta$ 程度」に戻せる．そのため，誤差が段ごとに積み重ならない．
2. **Siegel の補題**（[`Gelfond.Approximate.Siegel`](src/GelfondSchneider/Gelfond/Approximate/Siegel.lagda.md)）：
   座標の上では否定形と同じ方程式が厳密に解け，値には誤差が残る．
   これから最初の段「$t < N^6$，$h < N$ で $\Delta\lvert F_t(h)\rvert \le 1$」を得る．
3. **近似零点の Schwarz–Cauchy**（[`Gelfond.Approximate.Schwarz`](src/GelfondSchneider/Gelfond/Approximate/Schwarz.lagda.md)）：
   §1 の割り算の反復に誤差項を持たせ，各点での値が $1/\Delta$ 以下という仮定から冪級数の値を上から抑える．
4. **外挿**（[`Gelfond.Approximate.Extrapolation`](src/GelfondSchneider/Gelfond/Approximate/Extrapolation.lagda.md)）：
   3 の上界，否定形と同じパラメータの不等式，近似 Liouville を組み合わせて，段を一つ進める．
5. **$h = 0$ での結論**（[`Gelfond.Approximate.VanishingAtZero`](src/GelfondSchneider/Gelfond/Approximate/VanishingAtZero.lagda.md)）：
   $F_t(0) = \sum p(a,b)(a + b\beta)^t$ は $\gamma$ によらない．$(\alpha, \beta)$ の厳密な座標系と Liouville 型の不等式から $F_t(0) = 0$ となり，
   §2.4 と同じく Vandermonde から $p = 0$ となって矛盾する．
6. **精度の選び方**（[`Gelfond.Approximate.Precision`](src/GelfondSchneider/Gelfond/Approximate/Precision.lagda.md)）：
   各段の条件をまとめて満たすように，精度 $\Delta$ と誤差の予算 $\mathcal{E}$ を決める．
   $Q + 1 := \mathcal{E} \cdot C$ とおけば，$(Q+1)\lvert f(\gamma)\rvert < 1$ のとき $\mathcal{E}\eta < 1$ となり，上の議論がすべて通る．

[`Gelfond.Approximate.Core`](src/GelfondSchneider/Gelfond/Approximate/Core.lagda.md) の `gelfond-core-approximate` がこれを組み立てたものである．

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers in Pure and Applied Mathematics 52（1979），
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf
  — §2.1 Theorem 2.1.1 pp. 2.1–2.5（証明の全体），Lemma 1.1.2（Liouville），Lemma 1.2.1（Siegel），Lemma 1.3.1（Schwarz）．
- $\ell^1$ ノルムによる冪級数の評価，特性多項式を使わない Liouville 型の不等式，肯定形のための近似座標系は，このプロジェクトでの構成で，特定の文献には依っていない．
- そのほかの文献は [全体の構造](STRUCTURE.md) の §6 にある．
