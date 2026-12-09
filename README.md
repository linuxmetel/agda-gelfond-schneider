# Gelfond–Schneider の定理の構成的形式化

Gelfond–Schneider の定理を，Agda と [agda-unimath](https://unimath.github.io/agda-unimath/) を使って構成的に形式化したものである．
基礎の体系はホモトピー型理論（HoTT，univalent foundations）で，排中律も選択公理も仮定していない．

- [証明のアウトライン](OUTLINE.md)：数学としての証明の流れと，各段階を形式化したモジュール．
- [主定理（否定形）](src/GelfondSchneider/Theorem.lagda.md)：`gelfond-schneider`
- [主定理（肯定形）](src/GelfondSchneider/StrongTheorem.lagda.md)：`gelfond-schneider-strong`
- [全体の構造](STRUCTURE.md)：定義の設計，モジュールの構成，証明の詳しい流れ．
- [全モジュールの索引](src/GelfondSchneider.lagda.md)

## 1. 何を証明するか

> $E$ を複素指数函数とし，$\lambda, \beta \in \mathbb{C}$ とする．
> $\lambda \ne 0$，$E(\lambda)$ と $\beta$ が代数的数で，$\beta$ が有理数でないなら，$E(\beta\lambda)$ は超越数である．

$\alpha = E(\lambda)$ とおけば $\alpha^\beta = E(\beta\lambda)$ なので，これは「$\alpha \ne 0, 1$ と $\beta \notin \mathbb{Q}$ が代数的なら $\alpha^\beta$ は超越数」の言い換えである．
対数 $\lambda$ を与える形で述べるので，複素対数の分枝を選ぶ必要がない．

構成的な数学では，「$0$ でない」と「$0$ から離れている」，「超越的」の否定形と肯定形が区別される．
そこで，強さの異なる二つの形を証明している．

| | 仮定 | 結論 |
|---|---|---|
| [`gelfond-schneider`](src/GelfondSchneider/Theorem.lagda.md) | $\neg(\lambda = 0)$，$E(\lambda)$ と $\beta$ は代数的，$\neg(\beta \in \mathbb{Q})$ | $f \in \mathbb{Z}[x]$ について $f(E(\beta\lambda)) = 0 \Rightarrow f = 0$ |
| [`gelfond-schneider-strong`](src/GelfondSchneider/StrongTheorem.lagda.md) | $\lambda \mathrel{\#} 0$，$E(\lambda)$ と $\beta$ は代数的，すべての $q \in \mathbb{Q}$ で $\beta \mathrel{\#} q$ | $f \in \mathbb{Z}[x]$ について $f \ne 0 \Rightarrow f(E(\beta\lambda)) \mathrel{\#} 0$ |

ここで $\#$ はアパートネス（離れていること）で，複素数では「実部か虚部が正の距離だけ離れている」ことである．
肯定形の結論は $\lvert f(E(\beta\lambda))\rvert > 0$ を意味し，$f(E(\beta\lambda))$ が $0$ でないことを有限の精度の計算で確かめられる．
否定形の結論から肯定形の結論を導くには Markov の原理が要るので，肯定形は否定形の系としては得られない．
肯定形では $\lvert f(E(\beta\lambda))\rvert$ を下から抑える量的な議論をしている（[アウトライン](OUTLINE.md) の §3）．

Agda での主張は次のとおり（`λ'` が $\lambda$）．

```agda
gelfond-schneider :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  ¬ (λ' ＝ zero-ℂ) →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ¬ (is-rational-ℂ β) →
  is-transcendental-ℂ (E (mul-ℂ β λ'))

gelfond-schneider-strong :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  is-nonzero-ℂ λ' →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ((q : ℚ) → type-Prop (apart-prop-ℂ β (complex-ℝ (real-ℚ q)))) →
  is-strongly-transcendental-ℂ (E (mul-ℂ β λ'))
```

主張を読むのに必要な定義は次の三つのモジュールにある．

- [`Polynomials.Multivariate`](src/GelfondSchneider/Polynomials/Multivariate.lagda.md)：整数係数の多変数多項式 $\mathbb{Z}[x_1, \ldots, x_n]$ と，可換環の点での値．
- [`Transcendence.Definitions`](src/GelfondSchneider/Transcendence/Definitions.lagda.md)：代数的数（$\exists f.\ f \ne 0 \wedge f(z) = 0$），
  超越数（$\forall f.\ f(z) = 0 \to f = 0$），肯定形の超越数（$\forall f.\ f \ne 0 \to f(z) \mathrel{\#} 0$），有理数であること．
  一般の Heyting field の上で定義し，$\mathbb{C}$ はその特殊な場合とする．
- [`Analysis.Exponential.Definitions`](src/GelfondSchneider/Analysis/Exponential/Definitions.lagda.md)：複素指数函数．
  agda-unimath には複素指数函数がまだないので，「$E(z)$ は部分和 $\sum_{k<n} z^k/k!$ の極限」という性質 `is-exponential-function-ℂ` で指定する．
  この性質をもつ函数がただ一つ存在することも証明してある（§3）．

## 2. 基礎の体系

ホモトピー型理論（HoTT，univalent foundations）の上の構成的数学として形式化している．排中律と選択公理は仮定しない．
数の体系は agda-unimath のものを使う．

- **実数** $\mathbb{R}$ は，HoTT Book（*Homotopy Type Theory: Univalent Foundations of Mathematics*，2013）§11.2 の Dedekind 実数である
  （[`real-numbers.dedekind-real-numbers`](https://unimath.github.io/agda-unimath/real-numbers.dedekind-real-numbers.html)）．
  実数は有理数の下切断 $L$ と上切断 $U$ の組で，$L$ と $U$ はそれぞれ空でなく開いていて（rounded），互いに素で，
  位置づけられている（$q < r$ なら $q \in L$ か $r \in U$）．
  肯定形の主定理では，この位置づけを使って $\lvert f(\gamma)\rvert > 0$ を取り出している．
- **複素数** $\mathbb{C}$ は実数の組 $\mathbb{R} \times \mathbb{R}$ である
  （[`complex-numbers.complex-numbers`](https://unimath.github.io/agda-unimath/complex-numbers.complex-numbers.html)）．
  実数の型は宇宙レベルを引数にとるので，最小の宇宙のもの（`ℂ lzero`）を使う．
- $\mathbb{C}$ は **Heyting field**（[`heyting-field-ℂ`](https://unimath.github.io/agda-unimath/complex-numbers.field-of-complex-numbers.html)）である．
  $0$ から離れた元は可逆で，可逆でない元は $0$ である．代数的数・超越数は一般の Heyting field の上で定義している．
- **整数係数の多項式**は，agda-unimath の可換環上の一変数多項式環を繰り返して $\mathbb{Z}[x_1, \ldots, x_n]$ とし，
  点での値は $n$ についての帰納法で定義している（[`Polynomials.Multivariate`](src/GelfondSchneider/Polynomials/Multivariate.lagda.md)）．

## 3. 主張が意図どおりであること

証明が正しくても，主張に使った定義が意図とずれていれば意味がない．
そこで，主張に使う定義が意図どおりであることを，独立に書いた定義との同値性などの定理として確かめている．

- [`Transcendence.Complex`](src/GelfondSchneider/Transcendence/Complex.lagda.md)
  - `is-transcendental-iff-naive-ℂ`：超越数の定義は，多項式を係数の有限列 $c_0, \ldots, c_d$ として $\sum_k c_k z^k$ を直接計算する素朴な定義
    「$c \ne 0 \Rightarrow \sum_k c_k z^k \ne 0$」と同値である．
  - `apart-heyting-field-iff-apart-ℂ`：Heyting field としてのアパートネス（差が可逆）は，agda-unimath の $\mathbb{C}$ のアパートネス（実部か虚部が離れている）と同値である．
  - `is-transcendental-real-iff-complex`：実数の超越性は $\mathbb{R} \hookrightarrow \mathbb{C}$ で変わらない．
- [`Transcendence.Basic`](src/GelfondSchneider/Transcendence/Basic.lagda.md)，[`Transcendence.Homomorphisms`](src/GelfondSchneider/Transcendence/Homomorphisms.lagda.md)：
  独立と「従属でない」の同値，肯定形から否定形が出ること，Heyting field の準同型で代数的独立性が保たれ，反映されること．
- [`Analysis.Exponential`](src/GelfondSchneider/Analysis/Exponential.lagda.md)：
  指数函数の特徴づけを満たす函数の存在（`exists-exponential-function-ℂ`）と一意性（`unique-exponential-function-ℂ`），加法公式．
  これで，主定理の仮定 `is-exponential-function-ℂ E` が空虚でなく，$E$ が $\exp$ そのものであることが分かる．

## 4. 証明の検査

証明については，Agda に受理されること（4.1）と，余計な公理を使っていないこと（4.2）を確かめる．

### 4.1 型検査（`make check`）

`agda src/GelfondSchneider.lagda.md` で，すべてのモジュールを型検査する．
Agda のバッチモードは，次のどれかがあると失敗する．

- 埋まっていない穴（`{! !}`）や，解けていないメタ変数．
- 停止性検査を通らない再帰，正値性検査を通らないデータ型，網羅されていないパターン照合．
- 宇宙レベルの不整合．

これらの検査を切るプラグマ（`TERMINATING` など）やオプション（`--type-in-type` など）を使っていないことは，次の 4.2 で確かめる．

### 4.2 公理の検査（`make axioms`）

Agda（`--without-K`）の型理論は univalence などの HoTT の公理を含まないので，
agda-unimath はそれらを Agda の `postulate`（証明なしに型の元があると宣言するもの）として置いている．
一方，非構成的な原理を持ち込めるのも，`postulate` か，型検査の一部を切るプラグマだけである．
そこで，主定理がどの `postulate` に依存しているかを調べる．

`tools/check-axioms.py` が，Agda の HTML 出力を読んで次の二段階の検査をする．
HTML 出力には，型検査されたすべてのモジュール（このプロジェクトの 107 個と，agda-unimath の 1232 個）が含まれ，名前の各出現に定義へのリンクが付いている．

1. **読み込まれるモジュール全体**：import で推移的に読み込まれるモジュールを全部調べる．
   - postulate と primitive をすべて列挙する．
   - 型検査を弱めるプラグマ（`TERMINATING`，`NON_TERMINATING`，`NO_POSITIVITY_CHECK`，`NO_UNIVERSE_CHECK`，`INJECTIVE`，`REWRITE` など）や，
     矛盾を導きうるオプション（`--type-in-type`，`--with-K`，`--rewriting` など）があれば失敗する．
   - このプロジェクトのモジュールに postulate があるか，`--lossy-unification` 以外の `OPTIONS` があれば失敗する．
2. **主定理から実際にたどれる定義**：二つの主定理の定義から出発し，型と本体に現れる名前のリンクを推移的にたどる．
   たどり着いた postulate と primitive が，許可した一覧（函数外延性・univalence・切り詰めの存在）の外にあれば失敗する．
   あわせて，たどり着いた定義の中に `LEM`，`WLPO`，`LPO`，Markov の原理，選択公理などの名前があれば報告する．

現在の結果は次のとおりである．

- 読み込まれるモジュール全体には，HoTT の公理（函数外延性，univalence，切り詰め，replacement，pushout，円周）の postulate と，
  primitive の `primEraseEquality` がある．これらは agda-unimath のものである．
- 主定理からたどれる postulate は，函数外延性（`eq-htpy` など），univalence（`eq-equiv` など），切り詰めの存在（`type-trunc` など）だけである．
  `primEraseEquality`，replacement，pushout，円周には依存していない．
- 主定理からたどれる定義の中に，排中律・WLPO・LPO・Markov の原理・選択公理を仮定とする補題はない．
  名前で引っかかるのは，決定可能な命題についての二重否定除去（`double-negation-elim-is-decidable`），
  実数の $\le$ についての二重否定除去（`double-negation-elim-leq-ℝ`），有限集合の上の選択（`finite-choice`）だけで，どれも構成的に証明された補題である．

**排中律を使っていないことの根拠**：非構成的な原理を持ち込めるのは `postulate` と，型検査を切るプラグマだけである．
後者は 1 の検査で使われていないことを確かめ，前者は 2 の検査で HoTT の公理だけであることを確かめている．
そして，主定理の型は排中律などを仮定として取っていない．したがって，主定理の証明は排中律を使っていない．

**検査の限界**：2 の検査は，HTML のリンクを宣言の単位でたどるものである．
単一化で埋まった暗黙の引数のように，ソースに文字として現れない依存はリンクにならない．
1 の検査は読み込まれるもの全部を調べるので，この点についても安全側にある．
2 の検査は，1 で見つかった postulate のうちどれに主定理が実際に依存しているかを絞り込むためのものである．

## 5. 使っている Agda のオプション

ライブラリの設定（`GelfondSchneider.agda-lib`）のオプションは，agda-unimath のものと同じである．
agda-unimath のモジュールとオプションをそろえないと，それらを import できない．

| オプション | 意味 |
|---|---|
| `--without-K` | パターン照合で公理 K（等式の証明の一意性）を使わない．univalence と両立させるために必要で，HoTT の上の形式化の前提である． |
| `--exact-split` | 関数の各節が定義的等式として成り立つことを要求する．証明の内容には影響しない書き方の制約である． |
| `--no-import-sorts` | `Set` などの名前を暗黙に import しない．agda-unimath は宇宙を `UU` と書く． |
| `--auto-inline` | 単純な定義を自動的にインライン展開の対象にする．性能のためのもので，何が証明できるかには影響しない． |
| `--no-require-unique-meta-solutions` | 単一化で，メタ変数の解が一意でなくても一つを採用する．採用した解を入れた項がそのまま型検査されるので，健全性には影響しない． |
| `-WnoWithoutKFlagPrimEraseEquality` | `--without-K` のもとで `primEraseEquality` を使うときの警告を出さない．この primitive は univalence と組み合わせると不整合を起こしうるため，Agda が警告する．agda-unimath が pushout の計算規則などに使っている．主定理がこれに依存していないことは 4.2 で確かめている． |
| `--no-postfix-projections` | 射影を後置で表示しない．表示だけのオプションである． |

このほか，11 個のモジュールがファイルの先頭で `--lossy-unification` を指定している（解析の評価の部分．agda-unimath でも多くのモジュールが使っている）．
これは単一化を速くするための，完全でない発見的方法である．型検査が失敗する場合が増えることはあるが，見つけた解は正しい解なので，健全性には影響しない．

## 6. 証明の概要

Waldschmidt, *Transcendence Methods* §2.1 の Gelfond の方法（補助函数と外挿）に従う．
ただし，複素解析（周回積分，零点の位数）は使わず，冪級数の係数の重み付き $\ell^1$ ノルムによる評価で置き換えている．
また，代数的数の共役や特性多項式は使わず，Siegel の補題から作った多項式で Liouville 型の不等式を示している．

詳しくは [証明のアウトライン](OUTLINE.md) と [全体の構造](STRUCTURE.md) にある．

## 7. 使い方

必要なもの：

- Agda 2.9.0
- agda-unimath（`~/.agda/libraries` に `agda-unimath` として登録しておく）
- Python 3（`make axioms` と `make html`），[Python-Markdown](https://python-markdown.github.io/)（`make html` のみ）

```sh
make check    # すべてのモジュールを型検査する
make axioms   # 主定理が依存する公理を調べる（4.2）
make html     # docs/ にブラウザで読める HTML を作る
make doc-commit   # docs/ を doc ブランチにコミットする
make clean    # _build/ と docs/ を消す
```

最初の型検査には時間がかかる．`make axioms` と `make html` は，Agda の HTML 出力（`_build/html`）を共有する．

`make html` の出力 `docs/` は main ブランチでは管理せず，`doc` ブランチに置いて GitHub Pages で公開している．
`docs/index.html` はこの README を，`docs/outline.html` はアウトラインを HTML にしたものである．
`make doc-commit` は，`docs/` の中身を `doc` ブランチの新しいコミットにする（作業ツリーは切り替えない）．

## 8. 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers in Pure and Applied Mathematics 52（1979），
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf
- agda-unimath, https://unimath.github.io/agda-unimath/

各モジュールの末尾の「参考文献」節に，そのモジュールの定義と補題がどの文献のどこに依っているかを書いている．
文献の一覧は [全体の構造](STRUCTURE.md) の §6 にある．
agda-unimath の補題を参照するときは，型検査に使った版のページ（HTML 版のドキュメントに含まれる）にリンクしている．

## 9. ライセンス

このプロジェクトは MIT License で提供する（[LICENSE](LICENSE)）．
HTML 版のドキュメントには agda-unimath と Agda の成果物（どちらも MIT License）から生成したページが含まれる．
その表示は [ライセンスと第三者の成果物の表示](NOTICE.md) にある．
