# 複素指数函数の存在

`is-exponential-function-ℂ`（`GelfondSchneider.Analysis.Exponential.Definitions`）を満たす函数 `exp-ℂ` を構成する．

方針：項 $a_k = z^k / k!$ について，次の順で示す．

1. $\lvert a_{k+1}\rvert = \frac{\lvert z\rvert}{k+1}\lvert a_k\rvert$（`eq-magnitude-term-succ-exp-ℂ`）．
2. $\lvert z\rvert < q < n$ となる有理数 $q$ と $n \in \mathbb{N}^+$ をとると，最初の $n$ 項を落とした級数
   $\sum_j \lvert a_{n+j}\rvert$ は比 $\lvert z\rvert / n < 1$ の比判定法（unimath の `is-convergent-ratio-test-series-ℝ`）で収束する．
   よって $\sum_k \lvert a_k\rvert$ も収束する（`is-convergent-magnitude-series-exp-ℂ`）．
3. $\lvert \operatorname{Re} a_k\rvert, \lvert \operatorname{Im} a_k\rvert \le \lvert a_k\rvert$ なので，
   実部・虚部の級数は比較判定法と絶対収束から収束する．その和を $\exp(z)$ の実部・虚部とする（`exp-ℂ`）．
4. $\lvert w\rvert \le \lvert \operatorname{Re} w\rvert + \lvert \operatorname{Im} w\rvert$ と，
   実部・虚部の部分和が ℂ の部分和の実部・虚部であること（`re-sum-fin-sequence-ℂ₀`）から，ε–N の評価を得る．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Analysis.Exponential.Existence where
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
open import foundation.existential-quantification
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.unit-fractions-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.multiplication-positive-rational-numbers
open import elementary-number-theory.addition-positive-rational-numbers
open import elementary-number-theory.strict-inequality-rational-numbers
open import elementary-number-theory.strict-inequality-positive-rational-numbers
open import elementary-number-theory.inequality-rational-numbers
open import elementary-number-theory.nonzero-natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.archimedean-property-positive-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import group-theory.sums-of-finite-sequences-of-elements-abelian-groups

open import analysis.metric-abelian-groups

open import analysis.convergent-series-metric-abelian-groups

open import real-analysis.series-real-numbers
open import real-analysis.convergent-series-real-numbers
open import real-analysis.absolute-convergence-series-real-numbers
open import real-analysis.comparison-test-series-real-numbers
open import real-analysis.ratio-test-series-real-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.negation-real-numbers
open import real-numbers.metric-additive-group-of-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.square-roots-nonnegative-real-numbers
open import real-numbers.squares-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.multiplication-positive-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.strict-inequality-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.distance-real-numbers
open import real-numbers.metric-space-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.Homomorphisms
```

</details>

## 実部・虚部と有限和

```agda
sum-ℝ₀ : (n : ℕ) → (Fin n → ℝ lzero) → ℝ lzero
sum-ℝ₀ = sum-fin-sequence-type-Ab (ab-Metric-Ab (metric-ab-add-ℝ lzero))

re-sum-fin-sequence-ℂ₀ :
  (n : ℕ) (f : Fin n → ℂ lzero) →
  re-ℂ (sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n f) ＝
  sum-ℝ₀ n (re-ℂ ∘ f)
re-sum-fin-sequence-ℂ₀ = re-sum-fin-sequence-ℂ

im-sum-fin-sequence-ℂ₀ :
  (n : ℕ) (f : Fin n → ℂ lzero) →
  im-ℂ (sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n f) ＝
  sum-ℝ₀ n (im-ℂ ∘ f)
im-sum-fin-sequence-ℂ₀ = im-sum-fin-sequence-ℂ
```

## 絶対値と実部・虚部の不等式

`leq-abs-re-magnitude-ℂ`，`leq-abs-im-magnitude-ℂ`，`leq-magnitude-add-abs-re-im-ℂ` は
`GelfondSchneider.Analysis.Magnitude` に移した．

## 項の絶対値の比

```agda
inverse-factorial-ℝ : ℕ → ℝ lzero
inverse-factorial-ℝ k = real-ℚ (reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k))

inverse-succ-ℝ : ℕ → ℝ lzero
inverse-succ-ℝ k = real-ℚ (reciprocal-rational-ℕ⁺ (succ-nonzero-ℕ' k))

inverse-factorial-succ-ℝ :
  (k : ℕ) →
  inverse-factorial-ℝ (succ-ℕ k) ＝ inverse-factorial-ℝ k *ℝ inverse-succ-ℝ k
inverse-factorial-succ-ℝ k =
  ( ap
    ( real-ℚ)
    ( ( ap
        ( reciprocal-rational-ℕ⁺)
        ( eq-nonzero-ℕ
          { nonzero-factorial-ℕ (succ-ℕ k)}
          { nonzero-factorial-ℕ k *ℕ⁺ succ-nonzero-ℕ' k}
          ( refl))) ∙
      ( distributive-reciprocal-mul-ℕ⁺
        ( nonzero-factorial-ℕ k)
        ( succ-nonzero-ℕ' k)))) ∙
  ( inv (mul-real-ℚ _ _))

module _
  (z : ℂ lzero)
  where

  power-ℂ₀ : ℕ → ℂ lzero
  power-ℂ₀ k = power-Commutative-Ring commutative-ring-ℂ₀ k z

  magnitude-term-exp-ℂ : ℕ → ℝ lzero
  magnitude-term-exp-ℂ k = magnitude-ℂ (term-exp-ℂ z k)

  eq-magnitude-term-exp-ℂ :
    (k : ℕ) →
    magnitude-term-exp-ℂ k ＝
    inverse-factorial-ℝ k *ℝ magnitude-ℂ (power-ℂ₀ k)
  eq-magnitude-term-exp-ℂ k =
    ( magnitude-left-mul-complex-ℝ _ _) ∙
    ( ap-mul-ℝ
      ( abs-real-ℝ⁺
        ( positive-real-ℚ⁺
          ( positive-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k))))
      ( refl))

  magnitude-power-succ-ℂ₀ :
    (k : ℕ) →
    magnitude-ℂ (power-ℂ₀ (succ-ℕ k)) ＝ magnitude-ℂ (power-ℂ₀ k) *ℝ magnitude-ℂ z
  magnitude-power-succ-ℂ₀ k =
    ( ap magnitude-ℂ (power-succ-Commutative-Ring commutative-ring-ℂ₀ k z)) ∙
    ( distributive-magnitude-mul-ℂ _ _)

  eq-magnitude-term-succ-exp-ℂ :
    (k : ℕ) →
    magnitude-term-exp-ℂ (succ-ℕ k) ＝
    (inverse-succ-ℝ k *ℝ magnitude-ℂ z) *ℝ magnitude-term-exp-ℂ k
  eq-magnitude-term-succ-exp-ℂ k =
    equational-reasoning
      magnitude-term-exp-ℂ (succ-ℕ k)
      ＝ inverse-factorial-ℝ (succ-ℕ k) *ℝ magnitude-ℂ (power-ℂ₀ (succ-ℕ k))
        by eq-magnitude-term-exp-ℂ (succ-ℕ k)
      ＝
        ( inverse-factorial-ℝ k *ℝ inverse-succ-ℝ k) *ℝ
        ( magnitude-ℂ (power-ℂ₀ k) *ℝ magnitude-ℂ z)
        by ap-mul-ℝ (inverse-factorial-succ-ℝ k) (magnitude-power-succ-ℂ₀ k)
      ＝
        ( inverse-factorial-ℝ k *ℝ magnitude-ℂ (power-ℂ₀ k)) *ℝ
        ( inverse-succ-ℝ k *ℝ magnitude-ℂ z)
        by interchange-law-mul-mul-ℝ _ _ _ _
      ＝ (inverse-succ-ℝ k *ℝ magnitude-ℂ z) *ℝ magnitude-term-exp-ℂ k
        by
          ( commutative-mul-ℝ _ _) ∙
          ( ap-mul-ℝ refl (inv (eq-magnitude-term-exp-ℂ k)))
```

## 絶対値の級数の収束（比判定法）

```agda
  magnitude-series-exp-ℂ : series-ℝ lzero
  magnitude-series-exp-ℂ = series-terms-ℝ magnitude-term-exp-ℂ

  ratio-magnitude-term-exp-ℂ : ℕ⁺ → ℝ⁰⁺ lzero
  ratio-magnitude-term-exp-ℂ n =
    mul-ℝ⁰⁺
      ( nonnegative-real-ℚ⁺ (positive-reciprocal-rational-ℕ⁺ n))
      ( nonnegative-magnitude-ℂ z)

  leq-ratio-magnitude-term-exp-ℂ :
    (n : ℕ⁺) (j : ℕ) →
    leq-ℝ
      ( magnitude-term-exp-ℂ (succ-ℕ (nat-ℕ⁺ n +ℕ j)))
      ( real-ℝ⁰⁺ (ratio-magnitude-term-exp-ℂ n) *ℝ
        magnitude-term-exp-ℂ (nat-ℕ⁺ n +ℕ j))
  leq-ratio-magnitude-term-exp-ℂ n j =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-right-mul-ℝ⁰⁺
        ( nonnegative-magnitude-ℂ (term-exp-ℂ z (nat-ℕ⁺ n +ℕ j)))
        ( preserves-leq-right-mul-ℝ⁰⁺
          ( nonnegative-magnitude-ℂ z)
          ( preserves-leq-real-ℚ
            ( leq-reciprocal-rational-ℕ⁺ n
              ( succ-nonzero-ℕ' (nat-ℕ⁺ n +ℕ j))
              ( transitive-leq-ℕ
                ( nat-ℕ⁺ n)
                ( nat-ℕ⁺ n +ℕ j)
                ( succ-ℕ (nat-ℕ⁺ n +ℕ j))
                ( succ-leq-ℕ (nat-ℕ⁺ n +ℕ j))
                ( leq-add-ℕ (nat-ℕ⁺ n) j))))))
      ( leq-eq-ℝ (eq-magnitude-term-succ-exp-ℂ (nat-ℕ⁺ n +ℕ j)))

  le-one-ratio-magnitude-term-exp-ℂ :
    (q : ℚ⁺) → le-ℝ (magnitude-ℂ z) (real-ℚ⁺ q) →
    (n : ℕ⁺) → le-ℚ⁺ q (positive-rational-ℕ⁺ n *ℚ⁺ one-ℚ⁺) →
    le-ℝ⁰⁺ (ratio-magnitude-term-exp-ℂ n) one-ℝ⁰⁺
  le-one-ratio-magnitude-term-exp-ℂ q m<q n q<n =
    transitive-le-ℝ _ _ _
      ( concatenate-leq-le-ℝ _ _ _
        ( leq-eq-ℝ (mul-real-ℚ _ _))
        ( preserves-le-real-ℚ
          ( tr
            ( le-ℚ _)
            ( ( ap
                ( mul-ℚ (reciprocal-rational-ℕ⁺ n))
                ( right-unit-law-mul-ℚ _)) ∙
              ( left-inverse-law-reciprocal-rational-ℕ⁺ n))
            ( preserves-le-left-mul-ℚ⁺
              ( positive-reciprocal-rational-ℕ⁺ n)
              ( _)
              ( _)
              ( q<n)))))
      ( preserves-le-left-mul-ℝ⁺
        ( positive-real-ℚ⁺ (positive-reciprocal-rational-ℕ⁺ n))
        ( m<q))

  is-convergent-magnitude-series-exp-ℂ :
    is-convergent-series-ℝ magnitude-series-exp-ℂ
  is-convergent-magnitude-series-exp-ℂ =
    rec-trunc-Prop
      ( is-convergent-prop-series-ℝ magnitude-series-exp-ℂ)
      ( λ (q , m<q) →
        let
          (n , q<n) = bound-archimedean-property-ℚ⁺ one-ℚ⁺ q
        in
          is-convergent-is-convergent-drop-series-ℝ
            ( magnitude-series-exp-ℂ)
            ( nat-ℕ⁺ n)
            ( is-convergent-ratio-test-series-ℝ
              ( drop-series-ℝ (nat-ℕ⁺ n) magnitude-series-exp-ℂ)
              ( intro-exists
                ( ratio-magnitude-term-exp-ℂ n)
                ( le-one-ratio-magnitude-term-exp-ℂ q m<q n q<n ,
                  λ j →
                  binary-tr
                    ( leq-ℝ)
                    ( inv (abs-real-ℝ⁰⁺ (nonnegative-magnitude-ℂ _)))
                    ( ap-mul-ℝ
                      ( refl)
                      ( inv (abs-real-ℝ⁰⁺ (nonnegative-magnitude-ℂ _))))
                    ( leq-ratio-magnitude-term-exp-ℂ n j)))))
      ( exists-greater-positive-rational-ℝ (magnitude-ℂ z))
```

## 実部・虚部の級数の収束

```agda
  re-series-exp-ℂ : series-ℝ lzero
  re-series-exp-ℂ = series-terms-ℝ (λ k → re-ℂ (term-exp-ℂ z k))

  im-series-exp-ℂ : series-ℝ lzero
  im-series-exp-ℂ = series-terms-ℝ (λ k → im-ℂ (term-exp-ℂ z k))

  convergent-magnitude-series-exp-ℂ : convergent-series-ℝ lzero
  convergent-magnitude-series-exp-ℂ =
    ( magnitude-series-exp-ℂ , is-convergent-magnitude-series-exp-ℂ)

  is-convergent-re-series-exp-ℂ : is-convergent-series-ℝ re-series-exp-ℂ
  is-convergent-re-series-exp-ℂ =
    is-convergent-is-absolutely-convergent-series-ℝ
      ( re-series-exp-ℂ)
      ( is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ
        ( map-abs-series-ℝ re-series-exp-ℂ)
        ( convergent-magnitude-series-exp-ℂ)
        ( λ k → is-nonnegative-abs-ℝ _)
        ( λ k → leq-abs-re-magnitude-ℂ (term-exp-ℂ z k)))

  is-convergent-im-series-exp-ℂ : is-convergent-series-ℝ im-series-exp-ℂ
  is-convergent-im-series-exp-ℂ =
    is-convergent-is-absolutely-convergent-series-ℝ
      ( im-series-exp-ℂ)
      ( is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ
        ( map-abs-series-ℝ im-series-exp-ℂ)
        ( convergent-magnitude-series-exp-ℂ)
        ( λ k → is-nonnegative-abs-ℝ _)
        ( λ k → leq-abs-im-magnitude-ℂ (term-exp-ℂ z k)))
```

## 指数函数

```agda
exp-ℂ : ℂ lzero → ℂ lzero
exp-ℂ z =
  ( pr1 (is-convergent-re-series-exp-ℂ z) ,
    pr1 (is-convergent-im-series-exp-ℂ z))

module _
  (z : ℂ lzero)
  where

  leq-magnitude-diff-exp-partial-sum-ℂ :
    (δ₁ δ₂ : ℚ⁺) (n : ℕ) →
    neighborhood-ℝ lzero δ₁
      ( partial-sum-series-ℝ (re-series-exp-ℂ z) n)
      ( re-ℂ (exp-ℂ z)) →
    neighborhood-ℝ lzero δ₂
      ( partial-sum-series-ℝ (im-series-exp-ℂ z) n)
      ( im-ℂ (exp-ℂ z)) →
    leq-ℝ
      ( magnitude-ℂ (add-ℂ (exp-ℂ z) (neg-ℂ (partial-sum-exp-ℂ z n))))
      ( real-ℚ⁺ δ₁ +ℝ real-ℚ⁺ δ₂)
  leq-magnitude-diff-exp-partial-sum-ℂ δ₁ δ₂ n N₁ N₂ =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-add-ℝ
        ( tr
          ( λ x → leq-ℝ (abs-ℝ (re-ℂ (exp-ℂ z) -ℝ x)) (real-ℚ⁺ δ₁))
          ( inv (re-sum-fin-sequence-ℂ₀ n _))
          ( leq-dist-neighborhood-ℝ δ₁ _ _
            ( is-symmetric-neighborhood-ℝ δ₁ _ _ N₁)))
        ( tr
          ( λ x → leq-ℝ (abs-ℝ (im-ℂ (exp-ℂ z) -ℝ x)) (real-ℚ⁺ δ₂))
          ( inv (im-sum-fin-sequence-ℂ₀ n _))
          ( leq-dist-neighborhood-ℝ δ₂ _ _
            ( is-symmetric-neighborhood-ℝ δ₂ _ _ N₂))))
      ( leq-magnitude-add-abs-re-im-ℂ _)

is-exponential-function-exp-ℂ : is-exponential-function-ℂ exp-ℂ
is-exponential-function-exp-ℂ z ε =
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
                    ( add-ℂ (exp-ℂ z) (neg-ℂ (partial-sum-exp-ℂ z n))))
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
                  ( leq-magnitude-diff-exp-partial-sum-ℂ z δ₁ δ₂ n
                    ( H₁ δ₁ n (leq-left-leq-max-ℕ n _ _ N≤n))
                    ( H₂ δ₂ n (leq-right-leq-max-ℕ n _ _ N≤n)))))
          ( pr2 (is-convergent-im-series-exp-ℂ z)))
      ( pr2 (is-convergent-re-series-exp-ℂ z))

exists-exponential-function-ℂ :
  Σ (ℂ lzero → ℂ lzero) is-exponential-function-ℂ
exists-exponential-function-ℂ = (exp-ℂ , is-exponential-function-exp-ℂ)
```

## 参考文献

以下の agda-unimath のモジュールは，ソース（使った版は HTML 版のドキュメントに含まれている）を読んで確かめた．

- agda-unimath, *The ratio test for series in the real numbers*,
  https://unimath.github.io/agda-unimath/real-analysis.ratio-test-series-real-numbers.html
  — `is-convergent-ratio-test-series-ℝ`（`is-convergent-magnitude-series-exp-ℂ` で使用）．
- agda-unimath, *Comparison test for series in the real numbers*,
  https://unimath.github.io/agda-unimath/real-analysis.comparison-test-series-real-numbers.html
  — `is-convergent-is-nonnegative-is-bounded-by-convergent-series-ℝ`（`is-convergent-re-series-exp-ℂ` / `is-convergent-im-series-exp-ℂ`）．
- agda-unimath, *Convergent series in metric abelian groups*,
  https://unimath.github.io/agda-unimath/analysis.convergent-series-metric-abelian-groups.html
  —「有限個の項を落として収束すれば元の級数も収束する」`is-convergent-is-convergent-drop-series-ℝ`．
- agda-unimath, *Magnitude of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.magnitude-complex-numbers.html
  — 定義 $\lvert a+bi\rvert = \sqrt{a^2+b^2}$ と `distributive-magnitude-mul-ℂ`，`magnitude-left-mul-complex-ℝ`
  （`eq-magnitude-term-exp-ℂ`．`leq-abs-re-magnitude-ℂ`，`leq-magnitude-add-abs-re-im-ℂ` は
  `GelfondSchneider.Analysis.Magnitude` に移した）．
- 実部・虚部と有限和の交換（`re/im-sum-fin-sequence-ℂ₀`）は `GelfondSchneider.Sums.Homomorphisms` の
  `re/im-sum-fin-sequence-ℂ` に移した（出典はそちらを見る）．
- agda-unimath, *Limits of sequences in metric spaces*,
  https://unimath.github.io/agda-unimath/metric-spaces.limits-of-sequences-metric-spaces.html
  — 極限の modulus の形（`is-exponential-function-exp-ℂ` で使用）．
- 指数函数の級数が比判定法で絶対収束することは標準的な議論で，ここでの組み立て（$\lvert z\rvert < q < n$ による比 $\lvert z\rvert/n$ の選び方，
  実部・虚部への分解）は自前の構成で，特定の文献には依っていない．
