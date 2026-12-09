# 実数を上から抑える自然数

核の定理 `gelfond-core` の第 1 段で使う補題：実数 $x$ には $x \le n$ となる自然数 $n$ がある（実数のアルキメデス性）．
$x$ の上の切断に入る有理数 $q$ を取り，有理数のアルキメデス性で $q < n \cdot 1$ となる $n$ を取る．

```agda
module GelfondSchneider.Gelfond.Core.Archimedean where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.conjunction
open import foundation.existential-quantification

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.strict-inequality-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.archimedean-property-rational-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
```

</details>

## 一つの実数

```agda
exists-leq-real-ℕ-ℝ :
  (x : ℝ lzero) → exists ℕ (λ n → leq-prop-ℝ x (real-ℕ n))
exists-leq-real-ℕ-ℝ x =
  map-trunc-Prop
    ( λ (q , x<q) →
      let
        (n , q<n) =
          bound-archimedean-property-ℚ one-ℚ q (is-positive-rational-ℚ⁺ one-ℚ⁺)
      in
        ( n ,
          transitive-leq-ℝ x (real-ℚ q) (real-ℕ n)
            ( transitive-leq-ℝ
              ( real-ℚ q)
              ( real-ℚ (rational-ℤ (int-ℕ n) *ℚ one-ℚ))
              ( real-ℕ n)
              ( leq-eq-ℝ (ap real-ℚ (right-unit-law-mul-ℚ _)))
              ( preserves-leq-real-ℚ (leq-le-ℚ q<n)))
            ( leq-real-is-in-upper-cut-ℝ x x<q)))
    ( is-inhabited-upper-cut-ℝ x)
```

## 二つの実数

```agda
exists-leq-real-ℕ-pair-ℝ :
  (x y : ℝ lzero) →
  exists ℕ (λ n → leq-prop-ℝ x (real-ℕ n) ∧ leq-prop-ℝ y (real-ℕ n))
exists-leq-real-ℕ-pair-ℝ x y =
  rec-trunc-Prop
    ( ∃ ℕ (λ n → leq-prop-ℝ x (real-ℕ n) ∧ leq-prop-ℝ y (real-ℕ n)))
    ( λ (m , x≤m) →
      map-trunc-Prop
        ( λ (n , y≤n) →
          ( max-ℕ m n ,
            transitive-leq-ℝ x (real-ℕ m) (real-ℕ (max-ℕ m n))
              ( preserves-leq-real-ℕ (left-leq-max-ℕ m n))
              ( x≤m) ,
            transitive-leq-ℝ y (real-ℕ n) (real-ℕ (max-ℕ m n))
              ( preserves-leq-real-ℕ (right-leq-max-ℕ m n))
              ( y≤n)))
        ( exists-leq-real-ℕ-ℝ y))
    ( exists-leq-real-ℕ-ℝ x)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/archimedean-property-rational-numbers`（`bound-archimedean-property-ℚ`），
  `real-numbers/dedekind-real-numbers`（`is-inhabited-upper-cut-ℝ`），
  `real-numbers/strict-inequality-real-numbers`（`leq-real-is-in-upper-cut-ℝ`），
  `real-numbers/rational-real-numbers`（`real-ℕ n = real-ℚ (rational-ℤ (int-ℕ n))`）．
