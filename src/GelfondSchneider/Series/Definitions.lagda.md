# 指数型の係数列：定義

Gelfond の方法の解析部分（`GelfondSchneider.Gelfond.Schwarz`，`GelfondSchneider.Gelfond.Extrapolation`；STRUCTURE.md §4.2）で使う冪級数を，
**指数型の係数列** $g : \mathbb{N} \to \mathbb{C}$ に限って扱う．

| 名前 | 意味 |
|---|---|
| `is-exponential-type-sequence-ℂ g C K` | すべての $k$ で $\lvert g_k \rvert \cdot k! \le C K^k$ |
| `partial-sum-series-ℂ g z n` | 部分和 $\sum_{k<n} g_k z^k$ |
| `is-value-series-ℂ g z w` | 部分和が $w$ に収束する（$\varepsilon$–$N$ 形） |
| `leq-norm-series-ℂ g R X` | すべての $n$ で $\sum_{k<n} \lvert g_k \rvert R^k \le X$（$\lVert g \rVert_R \le X$） |
| `derivative-series-ℂ g` | 項ごとの微分 $(k+1)\, g_{k+1}$ |
| `iterated-derivative-series-ℂ t g` | $t$ 回の微分 $D^t g$ |
| `vanishes-to-order-series-ℂ g ζ T` | $k < T$ のすべてで $D^k g$ の $\zeta$ での値が $0$ |

値は函数ではなく「部分和がその値に収束する」という**関係**として定義する．
そのため，値が存在すること・一意であることは，必要なところで補題として示す．
ノルムも極限を取らず，部分和の上界として書く．

このモジュールには定義だけを置き，証明は書かない．
複素数・実数は宇宙レベル `lzero` のものに限る（`Analysis.Exponential.Definitions` と同じ）．

```agda
module GelfondSchneider.Series.Definitions where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.propositions
open import foundation.existential-quantification
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.positive-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
```

</details>

## 指数型の係数列

$\lvert g_k \rvert \le C K^k / k!$ を，割り算を避けて $\lvert g_k \rvert \cdot k! \le C K^k$ と書く．

```agda
is-exponential-type-sequence-ℂ : (ℕ → ℂ lzero) → ℕ → ℕ → UU lzero
is-exponential-type-sequence-ℂ g C K =
  (k : ℕ) →
  leq-ℝ
    ( mul-ℝ (magnitude-ℂ (g k)) (real-ℕ (factorial-ℕ k)))
    ( real-ℕ (C *ℕ exp-ℕ K k))
```

## 部分和と値

部分和は unimath の有限和 `sum-fin-sequence-type-Commutative-Ring` で書く．
値の定義は `is-limit-partial-sum-exp-prop-ℂ`（`Analysis.Exponential.Definitions`）と同じ $\varepsilon$–$N$ 形にする．

```agda
term-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℕ → ℂ lzero
term-series-ℂ g z k =
  mul-ℂ (g k) (power-Commutative-Ring commutative-ring-ℂ₀ k z)

partial-sum-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℕ → ℂ lzero
partial-sum-series-ℂ g z n =
  sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
    ( λ k → term-series-ℂ g z (nat-Fin n k))

is-value-prop-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℂ lzero → Prop lzero
is-value-prop-series-ℂ g z w =
  Π-Prop ℚ⁺
    ( λ ε →
      ∃ ℕ
        ( λ N →
          Π-Prop ℕ
            ( λ n →
              hom-Prop
                ( leq-ℕ-Prop N n)
                ( leq-prop-ℝ
                  ( magnitude-ℂ (add-ℂ w (neg-ℂ (partial-sum-series-ℂ g z n))))
                  ( real-ℚ⁺ ε)))))

is-value-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℂ lzero → UU lzero
is-value-series-ℂ g z w = type-Prop (is-value-prop-series-ℂ g z w)
```

## 重み付き ℓ¹ ノルムの上界

$\lVert g \rVert_R = \sum_k \lvert g_k \rvert R^k \le X$ を，極限を取らずに「すべての部分和が $X$ 以下」と書く．

```agda
partial-norm-series-ℂ : (ℕ → ℂ lzero) → ℝ lzero → ℕ → ℝ lzero
partial-norm-series-ℂ g R n =
  sum-fin-sequence-ℝ n
    ( λ k →
      mul-ℝ (magnitude-ℂ (g (nat-Fin n k))) (power-ℝ (nat-Fin n k) R))

leq-norm-series-ℂ : (ℕ → ℂ lzero) → ℝ lzero → ℝ lzero → UU lzero
leq-norm-series-ℂ g R X = (n : ℕ) → leq-ℝ (partial-norm-series-ℂ g R n) X
```

## 微分

項ごとの微分 $D g = \sum_k (k+1) g_{k+1} z^k$ を係数列の上の操作として定義する．

```agda
derivative-series-ℂ : (ℕ → ℂ lzero) → ℕ → ℂ lzero
derivative-series-ℂ g k = mul-ℂ (complex-ℕ (succ-ℕ k)) (g (succ-ℕ k))

iterated-derivative-series-ℂ : ℕ → (ℕ → ℂ lzero) → ℕ → ℂ lzero
iterated-derivative-series-ℂ zero-ℕ g = g
iterated-derivative-series-ℂ (succ-ℕ t) g =
  derivative-series-ℂ (iterated-derivative-series-ℂ t g)
```

## 零点の位数

$g$ が $\zeta$ で位数 $T$ 以上の零点をもつこと：$k < T$ のすべてで，$D^k g$ の $\zeta$ での値が $0$．

```agda
vanishes-to-order-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℕ → UU lzero
vanishes-to-order-series-ℂ g ζ T =
  (k : ℕ) → le-ℕ k T →
  is-value-series-ℂ (iterated-derivative-series-ℂ k g) ζ zero-ℂ
```

## 参考文献

- 重み付き ℓ¹ ノルム $\lVert g \rVert_R = \sum \lvert g_k \rvert R^k$ で冪級数を扱う方針，指数型の係数列に限ること，
  微分を項ごとの微分として定義することは，このプロジェクトでの構成（STRUCTURE.md §4）で，特定の文献には依っていない．
- `GelfondSchneider.Analysis.Exponential.Definitions` の `is-limit-partial-sum-exp-prop-ℂ`
  — 値（部分和の極限）の $\varepsilon$–$N$ 形の書き方をそのまま使った（`is-value-prop-series-ℂ`）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/sums-of-finite-sequences-of-real-numbers`（`sum-fin-sequence-ℝ`），
  `real-numbers/powers-real-numbers`（`power-ℝ`），
  `elementary-number-theory/factorials`（`factorial-ℕ`），
  `complex-numbers/complex-numbers`（`complex-ℕ`）．
