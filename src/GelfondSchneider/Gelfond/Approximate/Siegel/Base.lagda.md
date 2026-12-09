# 基底の場合 $(\mathrm{II}')^{\Delta}$ の補助

`Gelfond.Approximate.Siegel` の基底の場合（`approximately-vanishes-siegel-approximate`）で使う補題．

| 名前 | 内容 |
|---|---|
| `leq-one-denominator-auxiliary-coordinate-data` | $D_{t,h} = c_\beta^{\,t}(c_\alpha c_\gamma)^{Lh} \ge 1$（データ版） |
| `linear-combination-zero-ℂ` | $\sum_l 0\cdot e_l = 0$（零ベクトルの値は $0$） |
| `leq-mul-magnitude-leq-one-ℕ` | $1 \le D \Rightarrow \lvert z\rvert \le D\lvert z\rvert$ |

```agda
module GelfondSchneider.Gelfond.Approximate.Siegel.Base where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.transport-along-identifications
open import foundation.function-extensionality

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions using (commutative-ring-ℂ₀)
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (eq-zero-commutative-ring-ℂ₀ ; zero-complex-ℤ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (leq-one-exp-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using (eq-mul-real-ℕ ; magnitude-mul-complex-ℕ)
```

</details>

## 分母は $1$ 以上

段階 A の `leq-one-denominator-auxiliary`（`Gelfond/Siegel`）のデータ版．

```agda
module _
  (𝒟 : coordinate-data 3)
  where

  abstract
    leq-one-denominator-auxiliary-coordinate-data :
      (L t h : ℕ) → 1 ≤-ℕ denominator-auxiliary-coordinate-data 𝒟 L t h
    leq-one-denominator-auxiliary-coordinate-data L t h =
      preserves-leq-mul-ℕ 1 (exp-ℕ cβ t) 1 (exp-ℕ (cα *ℕ cγ) (L *ℕ h))
        ( leq-one-exp-ℕ cβ t
          ( is-positive-denominator-coordinate-data 𝒟 index-β-Fin-3))
        ( leq-one-exp-ℕ (cα *ℕ cγ) (L *ℕ h)
          ( preserves-leq-mul-ℕ 1 cα 1 cγ
            ( is-positive-denominator-coordinate-data 𝒟 index-α-Fin-3)
            ( is-positive-denominator-coordinate-data 𝒟 index-γ-Fin-3)))
      where
      cα cβ cγ : ℕ
      cα = denominator-α-coordinate-data 𝒟
      cβ = denominator-β-coordinate-data 𝒟
      cγ = denominator-γ-coordinate-data 𝒟
```

## 零ベクトルの値と，実数の小さな補題

```agda
abstract
  linear-combination-zero-ℂ :
    (d : ℕ) (e : Fin d → ℂ lzero) →
    linear-combination-ℂ d e (λ _ → zero-ℤ) ＝ zero-ℂ
  linear-combination-zero-ℂ d e =
    ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
      ( λ l →
        ( ap (λ z → mul-ℂ z (e l)) zero-complex-ℤ) ∙
        ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ (e l)))) ∙
    ( sum-zero-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d) ∙
    ( eq-zero-commutative-ring-ℂ₀)

  leq-mul-magnitude-leq-one-ℕ :
    (D : ℕ) → 1 ≤-ℕ D → (z : ℂ lzero) →
    leq-ℝ (magnitude-ℂ z) (real-ℕ D *ℝ magnitude-ℂ z)
  leq-mul-magnitude-leq-one-ℕ D H z =
    tr
      ( λ y → leq-ℝ y (real-ℕ D *ℝ magnitude-ℂ z))
      ( left-unit-law-mul-ℝ (magnitude-ℂ z))
      ( preserves-leq-right-mul-ℝ⁰⁺
        ( nonnegative-magnitude-ℂ z)
        ( preserves-leq-real-ℕ {x = 1} {y = D} H))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．
- 段階 A の `Gelfond/Siegel` の `leq-one-denominator-auxiliary` と，`Gelfond/Liouville` の
  `ev-zero-vector-coordinate-system-ℂ` — データ版・近似座標系版に移した元．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-left-mul-ℝ⁰⁺`，`preserves-leq-right-mul-ℝ⁰⁺`），
  `real-numbers/inequality-real-numbers`（`transitive-leq-ℝ`，`preserves-leq-real-ℕ`），
  `complex-numbers/magnitude-complex-numbers`（`magnitude-neg-ℂ`，`nonnegative-magnitude-ℂ`），
  `complex-numbers/addition-complex-numbers`（`left-unit-law-add-ℂ`），
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`（`sum-zero-fin-sequence-type-Commutative-Ring`）．
