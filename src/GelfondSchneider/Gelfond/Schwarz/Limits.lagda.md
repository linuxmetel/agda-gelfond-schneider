# 冪級数の評価の補助：複素数列の極限

`GelfondSchneider.Gelfond.Schwarz` の補助モジュール．
複素数列の極限（`is-limit-magnitude-sequence-ℂ`，$\varepsilon$–$N$ 形）についての基本的な補題を置く．

- 和・定数倍・添字のずらし・定数列の極限
- 極限の一意性から「極限をもつこと」が命題になること
- $c \ge 0$ と，すべての $n$ で $c\lvert s_n\rvert \le B$ なら $c\lvert w\rvert \le B$
- 絶対値が収束する実級数で抑えられる複素級数は，部分和が収束すること

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz.Limits where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.propositions
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.existential-quantification
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.dependent-products-propositions
open import foundation.subtypes

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.multiplication-positive-rational-numbers
open import elementary-number-theory.addition-positive-rational-numbers
open import elementary-number-theory.multiplicative-group-of-positive-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-analysis.series-real-numbers
open import real-analysis.convergent-series-real-numbers
open import real-analysis.absolute-convergence-series-real-numbers
open import real-analysis.comparison-test-series-real-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.distance-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.metric-space-of-real-numbers
open import real-numbers.saturation-inequality-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.Homomorphisms
open import GelfondSchneider.Analysis.Exponential.Uniqueness
open import GelfondSchneider.Analysis.Exponential.Addition
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
```

</details>

## 正の係数を掛けた飽和

$c \ge 0$ で，任意の $\delta \in \mathbb{Q}^+$ について $x \le y + \delta c$ なら $x \le y$．

```agda
abstract
  saturated-leq-mul-ℝ :
    (c : ℝ⁰⁺ lzero) (x y : ℝ lzero) →
    ((δ : ℚ⁺) → leq-ℝ x (y +ℝ real-ℚ⁺ δ *ℝ real-ℝ⁰⁺ c)) →
    leq-ℝ x y
  saturated-leq-mul-ℝ c x y H =
    saturated-leq-ℝ x y
      ( λ ε →
        rec-trunc-Prop
          ( leq-prop-ℝ x (y +ℝ real-ℚ⁺ ε))
          ( λ (q , c<q) →
            transitive-leq-ℝ x _ _
              ( preserves-leq-left-add-ℝ y _ _
                ( transitive-leq-ℝ _
                  ( real-ℚ⁺ (ε *ℚ⁺ inv-ℚ⁺ q) *ℝ real-ℚ⁺ q)
                  ( real-ℚ⁺ ε)
                  ( leq-eq-ℝ
                    ( ( mul-real-ℚ _ _) ∙
                      ( ap real-ℚ (is-section-right-div-ℚ⁺ q (rational-ℚ⁺ ε)))))
                  ( preserves-leq-left-mul-ℝ⁰⁺
                    ( nonnegative-real-ℚ⁺ (ε *ℚ⁺ inv-ℚ⁺ q))
                    ( leq-le-ℝ c<q))))
              ( H (ε *ℚ⁺ inv-ℚ⁺ q)))
          ( exists-greater-positive-rational-ℝ (real-ℝ⁰⁺ c)))
```

## 極限の基本的な性質

```agda
is-limit-htpy-sequence-ℂ :
  (s t : ℕ → ℂ lzero) (w : ℂ lzero) → ((n : ℕ) → s n ＝ t n) →
  is-limit-magnitude-sequence-ℂ s w → is-limit-magnitude-sequence-ℂ t w
is-limit-htpy-sequence-ℂ s t w K H ε =
  map-trunc-Prop
    ( λ (N , HN) →
      ( N ,
        λ n N≤n →
          tr
            ( λ x → leq-ℝ (magnitude-ℂ (add-ℂ w (neg-ℂ x))) (real-ℚ⁺ ε))
            ( K n)
            ( HN n N≤n)))
    ( H ε)

is-limit-eq-sequence-ℂ :
  (s : ℕ → ℂ lzero) (w w' : ℂ lzero) → w ＝ w' →
  is-limit-magnitude-sequence-ℂ s w → is-limit-magnitude-sequence-ℂ s w'
is-limit-eq-sequence-ℂ s w w' p = tr (is-limit-magnitude-sequence-ℂ s) p

is-limit-constant-sequence-ℂ :
  (w : ℂ lzero) → is-limit-magnitude-sequence-ℂ (λ _ → w) w
is-limit-constant-sequence-ℂ w ε =
  intro-exists 0
    ( λ n _ →
      transitive-leq-ℝ _ _ _
        ( is-nonnegative-real-ℝ⁰⁺ (nonnegative-real-ℚ⁺ ε))
        ( transitive-leq-ℝ _ _ _
          ( leq-sim-ℝ (symmetric-sim-ℝ (sim-raise-ℝ lzero zero-ℝ)))
          ( leq-eq-ℝ
            ( ( ap magnitude-ℂ (right-inverse-law-add-Commutative-Ring ℂ₀ w)) ∙
              ( magnitude-zero-ℂ₀)))))

is-limit-succ-sequence-ℂ :
  (s : ℕ → ℂ lzero) (w : ℂ lzero) →
  is-limit-magnitude-sequence-ℂ s w →
  is-limit-magnitude-sequence-ℂ (s ∘ succ-ℕ) w
is-limit-succ-sequence-ℂ s w H ε =
  map-trunc-Prop
    ( λ (N , HN) →
      ( N ,
        λ n N≤n →
          HN (succ-ℕ n)
            ( transitive-leq-ℕ N n (succ-ℕ n) (succ-leq-ℕ n) N≤n)))
    ( H ε)

is-limit-is-limit-succ-sequence-ℂ :
  (s : ℕ → ℂ lzero) (w : ℂ lzero) →
  is-limit-magnitude-sequence-ℂ (s ∘ succ-ℕ) w →
  is-limit-magnitude-sequence-ℂ s w
is-limit-is-limit-succ-sequence-ℂ s w H ε =
  map-trunc-Prop
    ( λ (N , HN) →
      ( succ-ℕ N , λ { zero-ℕ () ; (succ-ℕ n) N≤n → HN n N≤n}))
    ( H ε)
```

### 和の極限

```agda
abstract
  diff-add-add-ℂ :
    (w v s t : ℂ lzero) →
    add-ℂ (add-ℂ w v) (neg-ℂ (add-ℂ s t)) ＝
    add-ℂ (add-ℂ w (neg-ℂ s)) (add-ℂ v (neg-ℂ t))
  diff-add-add-ℂ w v s t =
    ( ap (add-ℂ (add-ℂ w v)) (distributive-neg-add-Commutative-Ring ℂ₀ s t)) ∙
    ( interchange-add-add-Commutative-Ring ℂ₀ w v (neg-ℂ s) (neg-ℂ t))

is-limit-add-sequence-ℂ :
  (s t : ℕ → ℂ lzero) (w v : ℂ lzero) →
  is-limit-magnitude-sequence-ℂ s w →
  is-limit-magnitude-sequence-ℂ t v →
  is-limit-magnitude-sequence-ℂ (λ n → add-ℂ (s n) (t n)) (add-ℂ w v)
is-limit-add-sequence-ℂ s t w v Hs Ht ε =
  let
    (δ₁ , δ₂ , δ₁+δ₂=ε) = split-ℚ⁺ ε
  in
    rec-trunc-Prop
      ( is-limit-prop-at ε)
      ( λ (N₁ , H₁) →
        map-trunc-Prop
          ( λ (N₂ , H₂) →
            ( max-ℕ N₁ N₂ ,
              λ n N≤n →
                transitive-leq-ℝ _ _ _
                  ( leq-eq-ℝ
                    ( add-real-ℚ _ _ ∙ ap real-ℚ (ap rational-ℚ⁺ δ₁+δ₂=ε)))
                  ( transitive-leq-ℝ _ _ _
                    ( preserves-leq-add-ℝ
                      ( H₁ n (leq-left-leq-max-ℕ n N₁ N₂ N≤n))
                      ( H₂ n (leq-right-leq-max-ℕ n N₁ N₂ N≤n)))
                    ( tr
                      ( λ x →
                        leq-ℝ
                          ( magnitude-ℂ x)
                          ( magnitude-ℂ (add-ℂ w (neg-ℂ (s n))) +ℝ
                            magnitude-ℂ (add-ℂ v (neg-ℂ (t n)))))
                      ( inv (diff-add-add-ℂ w v (s n) (t n)))
                      ( triangle-inequality-magnitude-ℂ _ _)))))
          ( Ht δ₂))
      ( Hs δ₁)
  where
  is-limit-prop-at : ℚ⁺ → Prop lzero
  is-limit-prop-at ε =
    ∃ ℕ
      ( λ N →
        Π-Prop ℕ
          ( λ n →
            hom-Prop
              ( leq-ℕ-Prop N n)
              ( leq-prop-ℝ
                ( magnitude-ℂ
                  ( add-ℂ (add-ℂ w v) (neg-ℂ (add-ℂ (s n) (t n)))))
                ( real-ℚ⁺ ε))))
```

### 定数倍の極限

```agda
abstract
  is-limit-left-mul-sequence-ℂ :
    (c : ℂ lzero) (s : ℕ → ℂ lzero) (w : ℂ lzero) →
    is-limit-magnitude-sequence-ℂ s w →
    is-limit-magnitude-sequence-ℂ (λ n → mul-ℂ c (s n)) (mul-ℂ c w)
  is-limit-left-mul-sequence-ℂ c s w H ε =
    rec-trunc-Prop
      ( P)
      ( λ (q , c<q) →
        map-trunc-Prop
          ( λ (N , HN) →
            ( N ,
              λ n N≤n →
                transitive-leq-ℝ _
                  ( real-ℚ⁺ (ε *ℚ⁺ inv-ℚ⁺ q) *ℝ real-ℚ⁺ q)
                  ( real-ℚ⁺ ε)
                  ( leq-eq-ℝ
                    ( ( mul-real-ℚ _ _) ∙
                      ( ap real-ℚ (is-section-right-div-ℚ⁺ q (rational-ℚ⁺ ε)))))
                  ( transitive-leq-ℝ _
                    ( real-ℚ⁺ (ε *ℚ⁺ inv-ℚ⁺ q) *ℝ magnitude-ℂ c)
                    ( _)
                    ( preserves-leq-left-mul-ℝ⁰⁺
                      ( nonnegative-real-ℚ⁺ (ε *ℚ⁺ inv-ℚ⁺ q))
                      ( leq-le-ℝ c<q))
                    ( tr
                      ( λ x → leq-ℝ x _)
                      ( inv
                        ( ( ap magnitude-ℂ
                            ( inv
                              ( left-distributive-mul-right-subtraction-Commutative-Ring
                                ℂ₀ c w (s n)))) ∙
                          ( distributive-magnitude-mul-ℂ c _) ∙
                          ( commutative-mul-ℝ _ _)))
                      ( preserves-leq-right-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ c)
                        ( HN n N≤n))))))
          ( H (ε *ℚ⁺ inv-ℚ⁺ q)))
      ( exists-greater-positive-rational-ℝ (magnitude-ℂ c))
    where
    P : Prop lzero
    P =
      ∃ ℕ
        ( λ N →
          Π-Prop ℕ
            ( λ n →
              hom-Prop
                ( leq-ℕ-Prop N n)
                ( leq-prop-ℝ
                  ( magnitude-ℂ
                    ( add-ℂ (mul-ℂ c w) (neg-ℂ (mul-ℂ c (s n)))))
                  ( real-ℚ⁺ ε))))
```

## 極限の一意性と，極限をもつことが命題であること

```agda
has-limit-sequence-ℂ : (ℕ → ℂ lzero) → UU (lsuc lzero)
has-limit-sequence-ℂ s = Σ (ℂ lzero) (is-limit-magnitude-sequence-ℂ s)

abstract
  is-prop-has-limit-sequence-ℂ :
    (s : ℕ → ℂ lzero) → is-prop (has-limit-sequence-ℂ s)
  is-prop-has-limit-sequence-ℂ s =
    is-prop-all-elements-equal
      ( λ (w , H) (w' , H') →
        eq-type-subtype
          ( is-limit-magnitude-prop-sequence-ℂ s)
          ( eq-limit-sequence-ℂ s w w' H H'))

has-limit-prop-sequence-ℂ : (ℕ → ℂ lzero) → Prop (lsuc lzero)
has-limit-prop-sequence-ℂ s =
  ( has-limit-sequence-ℂ s , is-prop-has-limit-sequence-ℂ s)
```

## 極限の絶対値の上界

```agda
abstract
  leq-mul-magnitude-limit-sequence-ℂ :
    (s : ℕ → ℂ lzero) (w : ℂ lzero) →
    is-limit-magnitude-sequence-ℂ s w →
    (c : ℝ⁰⁺ lzero) (B : ℝ lzero) →
    ((n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ magnitude-ℂ (s n)) B) →
    leq-ℝ (real-ℝ⁰⁺ c *ℝ magnitude-ℂ w) B
  leq-mul-magnitude-limit-sequence-ℂ s w H c B K =
    saturated-leq-mul-ℝ c _ B
      ( λ δ →
        rec-trunc-Prop
          ( leq-prop-ℝ (real-ℝ⁰⁺ c *ℝ magnitude-ℂ w) _)
          ( λ (N , HN) →
            transitive-leq-ℝ _
              ( real-ℝ⁰⁺ c *ℝ magnitude-ℂ (s N) +ℝ
                real-ℝ⁰⁺ c *ℝ dist-ℂ w (s N))
              ( _)
              ( preserves-leq-add-ℝ
                ( K N)
                ( tr
                  ( leq-ℝ _)
                  ( commutative-mul-ℝ _ _)
                  ( preserves-leq-left-mul-ℝ⁰⁺ c (HN N (refl-leq-ℕ N)))))
              ( tr
                ( leq-ℝ _)
                ( left-distributive-mul-add-ℝ _ _ _)
                ( preserves-leq-left-mul-ℝ⁰⁺ c
                  ( leq-magnitude-dist-ℂ w (s N)))))
          ( H δ))
```

## 優級数による収束

$\lvert a_k\rvert \le b_k$ で $\sum b_k$ が収束すれば，$\sum_{k<n} a_k$ は収束する．
証明は `Analysis/Exponential/Existence` の `exp-ℂ` と同じ組み立てを一般の列に当てた．

```agda
module _
  (a : ℕ → ℂ lzero) (b : convergent-series-ℝ lzero)
  (H : (k : ℕ) → leq-ℝ (magnitude-ℂ (a k)) (term-convergent-series-ℝ b k))
  where

  partial-sum-fin-sequence-ℂ : ℕ → ℂ lzero
  partial-sum-fin-sequence-ℂ n =
    sum-fin-sequence-type-Commutative-Ring ℂ₀ n (λ k → a (nat-Fin n k))

  re-series-majorant-ℂ : series-ℝ lzero
  re-series-majorant-ℂ = series-terms-ℝ (λ k → re-ℂ (a k))

  im-series-majorant-ℂ : series-ℝ lzero
  im-series-majorant-ℂ = series-terms-ℝ (λ k → im-ℂ (a k))

  is-convergent-re-series-majorant-ℂ :
    is-convergent-series-ℝ re-series-majorant-ℂ
  is-convergent-re-series-majorant-ℂ =
    is-convergent-is-absolutely-convergent-series-ℝ
      ( re-series-majorant-ℂ)
      ( is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ
        ( map-abs-series-ℝ re-series-majorant-ℂ)
        ( b)
        ( λ k → is-nonnegative-abs-ℝ _)
        ( λ k →
          transitive-leq-ℝ _ _ _ (H k) (leq-abs-re-magnitude-ℂ (a k))))

  is-convergent-im-series-majorant-ℂ :
    is-convergent-series-ℝ im-series-majorant-ℂ
  is-convergent-im-series-majorant-ℂ =
    is-convergent-is-absolutely-convergent-series-ℝ
      ( im-series-majorant-ℂ)
      ( is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ
        ( map-abs-series-ℝ im-series-majorant-ℂ)
        ( b)
        ( λ k → is-nonnegative-abs-ℝ _)
        ( λ k →
          transitive-leq-ℝ _ _ _ (H k) (leq-abs-im-magnitude-ℂ (a k))))

  limit-majorant-ℂ : ℂ lzero
  limit-majorant-ℂ =
    ( pr1 is-convergent-re-series-majorant-ℂ ,
      pr1 is-convergent-im-series-majorant-ℂ)

  leq-magnitude-diff-limit-majorant-ℂ :
    (δ₁ δ₂ : ℚ⁺) (n : ℕ) →
    neighborhood-ℝ lzero δ₁
      ( partial-sum-series-ℝ re-series-majorant-ℂ n)
      ( re-ℂ limit-majorant-ℂ) →
    neighborhood-ℝ lzero δ₂
      ( partial-sum-series-ℝ im-series-majorant-ℂ n)
      ( im-ℂ limit-majorant-ℂ) →
    leq-ℝ
      ( magnitude-ℂ
        ( add-ℂ limit-majorant-ℂ (neg-ℂ (partial-sum-fin-sequence-ℂ n))))
      ( real-ℚ⁺ δ₁ +ℝ real-ℚ⁺ δ₂)
  leq-magnitude-diff-limit-majorant-ℂ δ₁ δ₂ n N₁ N₂ =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-add-ℝ
        ( tr
          ( λ x → leq-ℝ (abs-ℝ (re-ℂ limit-majorant-ℂ -ℝ x)) (real-ℚ⁺ δ₁))
          ( inv (re-sum-fin-sequence-ℂ n _))
          ( leq-dist-neighborhood-ℝ δ₁ _ _
            ( is-symmetric-neighborhood-ℝ δ₁ _ _ N₁)))
        ( tr
          ( λ x → leq-ℝ (abs-ℝ (im-ℂ limit-majorant-ℂ -ℝ x)) (real-ℚ⁺ δ₂))
          ( inv (im-sum-fin-sequence-ℂ n _))
          ( leq-dist-neighborhood-ℝ δ₂ _ _
            ( is-symmetric-neighborhood-ℝ δ₂ _ _ N₂))))
      ( leq-magnitude-add-abs-re-im-ℂ _)

  is-limit-majorant-ℂ :
    is-limit-magnitude-sequence-ℂ partial-sum-fin-sequence-ℂ limit-majorant-ℂ
  is-limit-majorant-ℂ ε =
    let
      (δ₁ , δ₂ , δ₁+δ₂=ε) = split-ℚ⁺ ε
      P =
        ∃ ℕ
          ( λ N →
            Π-Prop ℕ
              ( λ n →
                hom-Prop
                  ( leq-ℕ-Prop N n)
                  ( leq-prop-ℝ
                    ( magnitude-ℂ
                      ( add-ℂ limit-majorant-ℂ
                        ( neg-ℂ (partial-sum-fin-sequence-ℂ n))))
                    ( real-ℚ⁺ ε))))
    in
      rec-trunc-Prop P
        ( λ (μ₁ , H₁) →
          rec-trunc-Prop P
            ( λ (μ₂ , H₂) →
              intro-exists
                ( max-ℕ (μ₁ δ₁) (μ₂ δ₂))
                ( λ n N≤n →
                  tr
                    ( leq-ℝ _)
                    ( add-real-ℚ _ _ ∙ ap real-ℚ (ap rational-ℚ⁺ δ₁+δ₂=ε))
                    ( leq-magnitude-diff-limit-majorant-ℂ δ₁ δ₂ n
                      ( H₁ δ₁ n (leq-left-leq-max-ℕ n _ _ N≤n))
                      ( H₂ δ₂ n (leq-right-leq-max-ℕ n _ _ N≤n)))))
            ( pr2 is-convergent-im-series-majorant-ℂ))
        ( pr2 is-convergent-re-series-majorant-ℂ)

  has-limit-majorant-ℂ : has-limit-sequence-ℂ partial-sum-fin-sequence-ℂ
  has-limit-majorant-ℂ = (limit-majorant-ℂ , is-limit-majorant-ℂ)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．
  優級数による収束は，`Analysis/Exponential/Existence` の `exp-ℂ` の組み立てを一般の列に移したもの．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-analysis/comparison-test-series-real-numbers`（`is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ`），
  `real-analysis/absolute-convergence-series-real-numbers`（`is-convergent-is-absolutely-convergent-series-ℝ`），
  `real-numbers/saturation-inequality-real-numbers`（`saturated-leq-ℝ`）．
