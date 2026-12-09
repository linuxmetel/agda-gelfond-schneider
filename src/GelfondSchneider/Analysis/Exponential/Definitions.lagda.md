# 複素指数函数の特徴づけ

unimath には複素数の指数函数がまだない．そこで主定理の主張では，指数函数を
**部分和の極限としての特徴づけ** `is-exponential-function-ℂ` で指定する．

$$
E(z) = \lim_{n \to \infty} \sum_{k < n} \frac{z^k}{k!}
$$

極限は一意なので，この性質をもつ $E$ はただ一つに決まる．主定理を「この性質をもつ任意の $E$ について」と述べても，内容は変わらない．
$\exp$ を実際に構成すること（存在）は `GelfondSchneider.Analysis.Exponential.Existence` の `exists-exponential-function-ℂ` で，
一意性と加法公式はそれぞれ `…Uniqueness`，`…Addition` で示す．

このモジュールには定義だけを置き，証明は書かない．
複素数は宇宙レベル `lzero` のもの（`ℂ lzero`）に限る．

```agda
module GelfondSchneider.Analysis.Exponential.Definitions where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.dependent-pair-types
open import foundation.propositions
open import foundation.existential-quantification
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.unit-fractions-rational-numbers
open import elementary-number-theory.positive-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types
```

</details>

## 部分和

```agda
commutative-ring-ℂ₀ : Commutative-Ring (lsuc lzero)
commutative-ring-ℂ₀ = commutative-ring-Heyting-Field (heyting-field-ℂ lzero)

inverse-factorial-ℂ : ℕ → ℂ lzero
inverse-factorial-ℂ k =
  complex-ℝ (real-ℚ (reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k)))

term-exp-ℂ : ℂ lzero → ℕ → ℂ lzero
term-exp-ℂ z k =
  mul-ℂ (inverse-factorial-ℂ k) (power-Commutative-Ring commutative-ring-ℂ₀ k z)

partial-sum-exp-ℂ : ℂ lzero → ℕ → ℂ lzero
partial-sum-exp-ℂ z n =
  sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
    ( λ k → term-exp-ℂ z (nat-Fin n k))
```

## 特徴づけ

$E(z)$ が部分和の極限であること：任意の $\varepsilon \in \mathbb{Q}^+$ に対して，ある $N$ があり，
$n \geq N$ なら $\lvert E(z) - S_n(z)\rvert \leq \varepsilon$．

```agda
is-limit-partial-sum-exp-prop-ℂ : ℂ lzero → ℂ lzero → Prop lzero
is-limit-partial-sum-exp-prop-ℂ z w =
  Π-Prop ℚ⁺
    ( λ ε →
      ∃ ℕ
        ( λ N →
          Π-Prop ℕ
            ( λ n →
              hom-Prop
                ( leq-ℕ-Prop N n)
                ( leq-prop-ℝ
                  ( magnitude-ℂ (add-ℂ w (neg-ℂ (partial-sum-exp-ℂ z n))))
                  ( real-ℚ⁺ ε)))))

is-exponential-function-prop-ℂ : (ℂ lzero → ℂ lzero) → Prop (lsuc lzero)
is-exponential-function-prop-ℂ E =
  Π-Prop (ℂ lzero) (λ z → is-limit-partial-sum-exp-prop-ℂ z (E z))

is-exponential-function-ℂ : (ℂ lzero → ℂ lzero) → UU (lsuc lzero)
is-exponential-function-ℂ E = type-Prop (is-exponential-function-prop-ℂ E)
```

## 参考文献

- 指数函数を冪級数 $\sum_k z^k / k!$ の極限として定義するのは標準的なもの．
  構成的な扱いは E. Bishop, D. Bridges, *Constructive Analysis*（Springer, 1985）の冪級数と指数函数の章にある（未確認：章番号は未確認）．
- agda-unimath, *Limits of sequences in metric spaces*,
  https://unimath.github.io/agda-unimath/metric-spaces.limits-of-sequences-metric-spaces.html
  — 極限の $\varepsilon$–$N$ 形の定義．ここでは $\mathbb{C}$ の距離空間の構造が unimath にないので，絶対値 `magnitude-ℂ` で直接書いた．
