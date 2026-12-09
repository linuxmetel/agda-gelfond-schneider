# 全体の構造

このリポジトリは，Gelfond–Schneider の定理を agda-unimath の上で構成的に形式化したものである．
ここでは，主定理の述べ方，定義の設計，モジュールの構成，証明の流れをまとめる．
個々の補題の詳しい説明は各モジュールの本文にある．

## 1. 主定理

複素対数の分枝を選ばずに済むよう，対数 $\lambda$ を与える形で述べる．
$E$ を複素指数函数（`is-exponential-function-ℂ E`）とし，$\alpha = E(\lambda)$ とおくと $\alpha^\beta = E(\beta\lambda)$ である．

二つの形を証明している．

| 名前 | 仮定 | 結論 | モジュール |
|---|---|---|---|
| `gelfond-schneider` | $\neg(\lambda = 0)$，$E(\lambda)$ と $\beta$ は代数的，$\neg(\beta \in \mathbb{Q})$ | $E(\beta\lambda)$ は超越的：$f(E(\beta\lambda)) = 0 \Rightarrow f = 0$（`is-transcendental-ℂ`） | `GelfondSchneider.Theorem` |
| `gelfond-schneider-strong` | $\lambda \mathrel{\#} 0$，$E(\lambda)$ と $\beta$ は代数的，すべての $q \in \mathbb{Q}$ で $\beta \mathrel{\#} q$ | $f \ne 0 \Rightarrow f(E(\beta\lambda)) \mathrel{\#} 0$（`is-strongly-transcendental-ℂ`） | `GelfondSchneider.StrongTheorem` |

- 一つ目（以下「段階 A」）は結論が否定形なので，証明の中で有限個の場合分けに排中律を使ってよい（二重否定の中で議論する）．
- 二つ目（以下「段階 B」）は結論が肯定形である．
  「$f(\gamma) \ne 0 \Rightarrow f(\gamma) \mathrel{\#} 0$」は Markov の原理なので，段階 A から論理の工夫だけでは導けない．
  そのため，$\lvert f(\gamma)\rvert$ を下から抑える量的な議論をしている（§5）．
- 二つの形はどちらかから他方がすぐ出るものではない．段階 A のほうが仮定が弱いぶん，結論も弱い．

## 2. 定義の設計

基本の定義は一般の Heyting field $F$（unimath の `Heyting-Field`）の上で行い，$\mathbb{C}$ はその特殊な場合とする．
係数は $\mathbb{Z}$ で，$\mathbb{Z} \to F$ は始対象 $\mathbb{Z}$ からの環準同型で与える．

| 名前 | 意味（$a : \mathrm{Fin}\,n \to F$，$f \in \mathbb{Z}[x_1, \ldots, x_n]$） |
|---|---|
| `is-algebraically-dependent-Heyting-Field` | $\exists f.\ f \ne 0 \wedge f(a) = 0$ |
| `is-algebraically-independent-Heyting-Field` | $\forall f.\ f(a) = 0 \to f = 0$ |
| `is-strongly-algebraically-independent-Heyting-Field` | $\forall f.\ f \ne 0 \to f(a) \mathrel{\#} 0$ |
| `is-algebraic-Heyting-Field`，`is-transcendental-Heyting-Field` | $n = 1$ の場合 |
| `is-algebraic-ℂ`，`is-transcendental-ℂ`，`is-strongly-transcendental-ℂ` | $F = \mathbb{C}$ の場合 |

定義が意図どおりであることの検査として，独立に書いた定義どうしの同値性を定理にしてある（`GelfondSchneider.Transcendence.*`）．

- 一般の定義に $\mathbb{C}$ を入れたものと，素朴な定義「$\forall P \in \mathbb{Z}[x].\ P \ne 0 \to \neg(P(a) = 0)$」の同値（`is-transcendental-iff-naive-ℂ`）．
- Heyting field のアパートネス（差が可逆）と，unimath の $\mathbb{C}$ のアパートネスの同値（`apart-heyting-field-iff-apart-ℂ`）．
- 独立 $\Leftrightarrow$ $\neg$ 従属，肯定形 $\Rightarrow$ 独立，Heyting field の準同型での保存と反映，$\mathbb{R} \hookrightarrow \mathbb{C}$ で超越性が変わらないこと．

主定理の主張を読むのに必要な定義は，次のモジュールにまとまっている．

- `GelfondSchneider.Polynomials.Multivariate`：整数係数の多変数多項式．
- `GelfondSchneider.Transcendence.Definitions`：代数的従属・独立・超越性，有理数であること．
- `GelfondSchneider.Analysis.Exponential.Definitions`：複素指数函数の特徴づけ．

## 3. モジュールの構成

`src/GelfondSchneider.lagda.md` がすべてのモジュールを import する索引である．

| ディレクトリ | 内容 |
|---|---|
| `Polynomials/` | 整数係数多項式，係数の写像，値の写像が環準同型であること，等号の決定可能性 |
| `Transcendence/` | 代数的従属・独立・超越性の定義と基本性質（§2） |
| `Analysis/` | 複素数の絶対値，複素指数函数（定義・存在・一意性・加法公式） |
| `Series/` | 指数型の係数列（整函数を係数列で表したもの） |
| `Sums/` | 有限和・有限積の共通の補題（準同型との交換，不等式，添字の付け替え） |
| `Combinatorics/` | Siegel の補題（$\mathbb{Z}$ 上，鳩の巣形），Vandermonde 型の一意性 |
| `Gelfond/` | 段階 A の Gelfond の方法（§4） |
| `Gelfond/Approximate/` | 段階 B の近似座標系による Gelfond の方法（§5） |
| `Theorem.lagda.md` | 主定理（段階 A） |
| `StrongTheorem.lagda.md` | 主定理（段階 B） |

各ファイルの末尾の「参考文献」節に，そのファイルの定義・補題がどの文献のどこに依っているかを書いている．
実際に読んで確かめていない箇所には（未確認）と付けている．

### 大きな証明の組み立て

`Gelfond.Core`，`Gelfond.Approximate.Core` などの組み立てでは，部品の証明を `opaque` にしてある．
部品の定義が組み立ての型検査で展開されると，Agda が止まらなくなる，あるいはメモリが足りなくなるためである．
部品が返すのは命題か，あとで性質だけを使うデータなので，展開できなくても困らない．

## 4. 段階 A の証明（`Gelfond/`）

Waldschmidt, *Transcendence Methods*（1979）§2.1 の Gelfond の方法に従う．
「最小の位数を選ぶ」操作，零点評価，周回積分は使わない．
解析的な評価（Schwarz の補題，Cauchy の不等式）は，重み付き $\ell^1$ ノルム $\lVert g\rVert_R := \sum_k \lvert g_k\rvert R^k$ による冪級数の係数の評価で置き換える．

### 4.1 設定

- $\alpha = E(\lambda)$，$\gamma = E(\beta\lambda)$ とし，$\alpha, \beta, \gamma$ がすべて代数的であると仮定して矛盾を導く．
- **座標系**（`coordinate-system-ℂ`，`Gelfond.Coordinates`）：各数の整数係数多項式の主係数を $a_i$ とすると，$a_i x_i$ はモニックな整数係数多項式の根である．
  単項式 $\prod_i (a_i x_i)^{n_i}$（$n_i < \deg f_i$）を生成元とし，元を整数の座標ベクトルで持つ．
  生成元は基底でなくてよく，座標から $\mathbb{C}$ への評価だけを使う．
  掛け算は整数の構造定数で表され，$\lVert \mathrm{coord}(xy)\rVert_1 \le C\,\lVert \mathrm{coord}\,x\rVert_1 \lVert \mathrm{coord}\,y\rVert_1$ となる（`Gelfond.CoordinateArithmetic`）．
- **補助函数**：$F(z) = \sum_{0 \le a, b \le L} p(a,b)\,E((a + b\beta)\lambda z)$，$p(a,b) \in \mathbb{Z}$．
  $F^{(t)}(h)$ を $\lambda^t$ で割ったものを
  $F_t(h) := \sum p(a,b)(a+b\beta)^t\alpha^{ah}\gamma^{bh}$（`auxiliary-value-ℂ`）とおく．
  ここで使うのは指数函数の加法公式だけである（`Gelfond.AuxiliarySeries`）．
- **パラメータ**：$N$ を大きく取り，$L = N^4$（未知数は $n = (L+1)^2$ 個），$T = N^6$，$H = N$ とする．
  $M \ge N$ についての帰納法の主張 $(\mathrm{II})_M$ は「$t < M^6$，$h < M$ で $F_t(h) = 0$」，Schwarz の半径は $R = M^3$ で，$M = N^2$ で止める．

### 4.2 流れ

1. **Siegel の補題**（`Gelfond.Siegel`）：座標の上の整数方程式として Siegel の補題（`Combinatorics.Siegel`）を使い，
   $p \ne 0$，$\lvert p\rvert$ が小さく，$(\mathrm{II})_N$ を満たす係数を得る．
   係数の上界 $A_0$ は `Gelfond.Siegel.Bound` で示す．
2. **外挿** $(\mathrm{II})_M \Rightarrow (\mathrm{II})_{M+1}$（`Gelfond.Extrapolation`）：次の二つが両立しないことから $F_{t_1}(h_1) = 0$ を得る．
   - 解析的な上界（`Gelfond.Schwarz`）．割り算 $g = (z - \zeta)q$，その反復による $\ell^1$ 形の Schwarz の補題，$\ell^1$ 形の Cauchy の不等式から，
     $\lvert F_{t_1}(h_1)\rvert$ は $M^{-2M^7}$ 程度に小さい．
   - 算術的な下界（Liouville 型の不等式，`Gelfond.Liouville`）．座標の冪 $1, \xi, \ldots, \xi^D$ に Siegel の補題を使い，
     $P(\xi) = 0$ となる整数係数の $P \ne 0$ を得る．$P = X^k P'$（$P'(0) \ne 0$）と分けると，
     $\lvert P'(\xi) - P'(0)\rvert < 1 \le \lvert P'(0)\rvert$ から $\xi$ が小さければ $\xi = 0$．
     特性多項式も共役も使わない．

   パラメータの不等式（`Gelfond.Parameters`）は，自然数の冪の単調性の補題だけで示す．
3. **結論**（`Gelfond.Conclusion`）：$M = N^2$ で $t < n$ について $\sum p(a,b)(a+b\beta)^t = F_t(0) = 0$．
   節点 $a + b\beta$ は互いに離れている（$\beta$ が有理数でないことを使う）ので，Vandermonde 型の一意性（`Combinatorics.Vandermonde`）から $p = 0$ となり，$p \ne 0$ に矛盾する．
4. **組み立て**（`Gelfond.Core`，`Theorem`）：核の定理 `gelfond-core` から主定理を導く．

## 5. 段階 B の証明（`Gelfond/Approximate/`）

### 5.1 簡約

$f \ne 0$ について，データから計算できる $Q \in \mathbb{N}$ があって
$\neg\bigl((Q+1)\lvert f(\gamma)\rvert < 1\bigr)$ となることを示す（核の定理 `gelfond-core-approximate`）．
実数の位置づけ（`is-located-le-ℝ`）を $y = (Q+1)\lvert f(\gamma)\rvert$ と有理数 $0 < 1$ に使うと，
$y < 1$ なら核の定理に矛盾し，$0 < y$ なら $\lvert f(\gamma)\rvert > 0$，よって $f(\gamma) \mathrel{\#} 0$ となる（`StrongTheorem`）．

$Q$ は $\lvert f(\gamma)\rvert$ より先に決まっている必要がある．
そのため，$\gamma$ が代数的であることを使っていた段階 A の座標系を，誤差つきのものに置き換えて Gelfond の方法をやり直す．
代数学の基本定理（$f$ の根の存在）は使わない．

### 5.2 近似座標系

**近似座標系**（`approximate-coordinate-system-ℂ`，`Gelfond.Approximate.Definitions`）とは，段階 A の座標系と同じ整数データであって，
$1$ の表示と各数 $c_i x_i$ の表示は等式のまま，構造定数の等式だけが誤差 $\eta$ つきの不等式
$\lvert e_j e_l - \sum_m s_{jlm} e_m\rvert \le \eta$ になったものである．
整数データだけを取り出した記録型 `coordinate-data` の上で，段階 A のノルムの補題を一般化してある（`Gelfond.Approximate.CoordinateData`）．

- **構成**（`Gelfond.Approximate.Coordinates`）：$(\alpha, \beta)$ には段階 A の厳密な座標系を使う．
  $\gamma$ だけの近似座標系（`Gelfond.Approximate.SingleCoordinates`）は，$z = a_f\gamma$ のモニックな関係の欠損
  $z^{D+1} - \sum_n r_n z^n = a_f^{D}\gamma f(\gamma)$ から作る．
  二つのテンソル積を取ると，誤差 $\eta = C\lvert f(\gamma)\rvert$ の近似座標系が得られる．
- **値の誤差**（`Gelfond.Approximate.Errors`）：和と整数倍の値は厳密のまま．積は
  $\lvert \mathrm{ev}(xy) - \mathrm{ev}(x)\mathrm{ev}(y)\rvert \le \lVert x\rVert_1 \lVert y\rVert_1 \eta$，冪は $n Z^n \eta$ 以下の誤差をもつ．

### 5.3 流れ

1. **近似版の小さな根**（`Gelfond.Approximate.SmallRoots`）：$q \ne 0$，$\lvert q_i\rvert \le B$，$K \ge mB$，$\lvert x\rvert \le 1$，$\lvert x\rvert K \le 1$ なら
   $(1 - \lvert x\rvert K)\lvert x\rvert^{m-1} \le \lvert P(x)\rvert$．
2. **近似 Liouville**（`Gelfond.Approximate.Liouville`）：$\lVert v\rVert_\infty \le X$，$2\lvert \mathrm{ev}\,v\rvert \ell \le 1$ なら $\lvert \mathrm{ev}\,v\rvert^D \le \ell\eta$．
   出力が入力の誤差によらず $\eta$ だけで決まるので，外挿の各段で値を「スナップ」でき，誤差が段ごとに増えていかない．
3. **Siegel の補題**（`Gelfond.Approximate.Siegel`）：座標の上では段階 A と同じ方程式が厳密に解け，値には誤差が残る．
   これから最初の段 $(\mathrm{II}')^\Delta_N$：「$t < N^6$，$h < N$ で $\Delta\lvert F_t(h)\rvert \le 1$」を得る．
4. **近似零点の Schwarz–Cauchy**（`Gelfond.Approximate.Schwarz`）：段階 A の割り算の反復に誤差項を持たせ，
   各点での値が $1/\Delta$ 以下という仮定から冪級数の値を上から抑える．
5. **外挿** $(\mathrm{II}')^\Delta_M \Rightarrow (\mathrm{II}')^\Delta_{M+1}$（`Gelfond.Approximate.Extrapolation`）：
   上の上界と，段階 A のパラメータの不等式（Liouville 定数を水増しして使う），近似 Liouville を組み合わせる．
6. **$h = 0$ での最後のスナップ**（`Gelfond.Approximate.VanishingAtZero`）：$F_t(0)$ は $\gamma$ によらないので，
   $(\alpha, \beta, 1)$ の厳密な座標系と段階 A の Liouville から $F_t(0) = 0$．あとは段階 A の結論（Vandermonde）で $p = 0$ となり矛盾する．
7. **精度の選び方**（`Gelfond.Approximate.Precision`）：$\Delta$ と誤差の予算 $\mathcal E$ を，各段の条件をまとめて満たすように取る．
   $Q + 1 := \mathcal E \cdot C$ とおけば，$(Q+1)\lvert f(\gamma)\rvert < 1$ のとき $\mathcal E\eta < 1$ となる．
8. **組み立て**（`Gelfond.Approximate.Core`，`StrongTheorem`）．

## 6. 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers in Pure and Applied Mathematics 52（1979），
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf
  — Lemma 1.1.2 p. 1.3（Liouville），Lemma 1.2.1 pp. 1.6–1.7（Siegel），Lemma 1.3.1 pp. 1.10–1.11（Schwarz），§2.1 Theorem 2.1.1 pp. 2.1–2.5（証明の全体）．
- P. P. Varjú, *Diophantine Analysis*（Cambridge, Lent 2026），https://www.dpmms.cam.ac.uk/~pv270/diophantine.pdf — Lemma 29 pp. 24–25（Liouville），Lemma 32 p. 31（Siegel）．
- M. Karatarakis, F. Wiedijk, *A formalization of the Gelfond–Schneider theorem*, arXiv:2603.24823 — §3（Lean での形式化．最小の位数を選ぶ証明で，ここでは採らなかった）．
- K. Soundararajan, Math 249A の講義ノート，http://math.stanford.edu/~ksound/TransNotes.pdf, pp. 9–18．
- $\ell^1$ ノルムによる冪級数の評価，特性多項式を使わない Liouville 型の不等式，段階 B の近似座標系は，このプロジェクトでの構成で，特定の文献には依っていない．
- P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*, Compositio Math. 28（1974）（未確認）— 同じ役割の補題を周回積分で示している．
