# 核の定理（段階 B）：実数の小さな補題

核の定理 `gelfond-core-approximate` の組み立て（`Gelfond.Approximate.Core`）で使う実数の不等式．

- 誤差 $\eta = C\lvert z\rvert$ は $0$ 以上（`is-nonnegative-error-core`）．
- $(\mathcal E C + 1)\,x < 1$，$x \ge 0$，$K \le \mathcal E$ なら $K\cdot(Cx) \le 1$（`leq-one-mul-error-core`）．
  $Q := \mathcal E\cdot C$ についての仮定 $(Q+1)\lvert f(\gamma)\rvert < 1$ から，予算 $\mathcal E$ 以下の
  すべての係数 $K$ について $K\eta \le 1$ を出すのに使う．

```agda
module GelfondSchneider.Gelfond.Approximate.Core.Arithmetic where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using (eq-mul-real-ℕ)
```

</details>

## 誤差は $0$ 以上

```agda
abstract
  is-nonnegative-error-core :
    (C : ℕ) (z : ℂ lzero) →
    leq-ℝ zero-ℝ (mul-ℝ (real-ℕ C) (magnitude-ℂ z))
  is-nonnegative-error-core C z =
    is-nonnegative-mul-ℝ
      ( pr2 (nonnegative-real-ℕ C))
      ( pr2 (nonnegative-magnitude-ℂ z))
```

## 予算以下の係数

$K\cdot(Cx) = (KC)x \le (\mathcal E C + 1)x < 1$．

```agda
abstract
  leq-one-mul-error-core :
    (K 𝓔 C : ℕ) (x : ℝ⁰⁺ lzero) → leq-ℕ K 𝓔 →
    le-ℝ (mul-ℝ (real-ℕ (succ-ℕ (𝓔 *ℕ C))) (real-ℝ⁰⁺ x)) one-ℝ →
    leq-ℝ (mul-ℝ (real-ℕ K) (mul-ℝ (real-ℕ C) (real-ℝ⁰⁺ x))) one-ℝ
  leq-one-mul-error-core K 𝓔 C x K≤𝓔 H =
    transitive-leq-ℝ
      ( mul-ℝ (real-ℕ K) (mul-ℝ (real-ℕ C) (real-ℝ⁰⁺ x)))
      ( mul-ℝ (real-ℕ (succ-ℕ (𝓔 *ℕ C))) (real-ℝ⁰⁺ x))
      ( one-ℝ)
      ( leq-le-ℝ H)
      ( transitive-leq-ℝ
        ( mul-ℝ (real-ℕ K) (mul-ℝ (real-ℕ C) (real-ℝ⁰⁺ x)))
        ( mul-ℝ (real-ℕ (K *ℕ C)) (real-ℝ⁰⁺ x))
        ( mul-ℝ (real-ℕ (succ-ℕ (𝓔 *ℕ C))) (real-ℝ⁰⁺ x))
        ( preserves-leq-right-mul-ℝ⁰⁺ x
          ( preserves-leq-real-ℕ
            ( transitive-leq-ℕ
              ( K *ℕ C)
              ( 𝓔 *ℕ C)
              ( succ-ℕ (𝓔 *ℕ C))
              ( succ-leq-ℕ (𝓔 *ℕ C))
              ( preserves-leq-left-mul-ℕ C K 𝓔 K≤𝓔))))
        ( leq-eq-ℝ
          ( ( inv (associative-mul-ℝ (real-ℕ K) (real-ℕ C) (real-ℝ⁰⁺ x))) ∙
            ( ap (λ y → mul-ℝ y (real-ℝ⁰⁺ x)) (eq-mul-real-ℕ K C)))))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（$Q := \mathcal E\cdot C$ の選び方は `Gelfond.Approximate.Core` と STRUCTURE.md §5.3 の 7）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-nonnegative-real-numbers`（`is-nonnegative-mul-ℝ`，`preserves-leq-right-mul-ℝ⁰⁺`），
  `real-numbers/multiplication-real-numbers`（`associative-mul-ℝ`），
  `real-numbers/inequality-real-numbers`（`preserves-leq-real-ℕ`，`leq-eq-ℝ`，`transitive-leq-ℝ`），
  `real-numbers/strict-inequality-real-numbers`（`leq-le-ℝ`），
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-left-mul-ℕ`，`succ-leq-ℕ`）．
