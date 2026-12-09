# 座標系の構成のための基本的な補題

`complex-ℤ : ℤ → ℂ` が環準同型であること（和・積・符号・冪・$0$・$1$ を保つ）と，
自然数で添字づけた和の先頭を切り出す補題 `cons-sum-ℕ-Commutative-Ring` を置く．

```agda
module GelfondSchneider.Gelfond.Coordinates.Basics where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.similarity-complex-numbers
open import complex-numbers.raising-universe-levels-complex-numbers

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Transcendence.Complex.Evaluation
```

</details>

## `complex-ℤ` は環準同型

```agda
hom-complex-ℤ : hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
hom-complex-ℤ = hom-ring-complex-ℤ

abstract
  compute-hom-complex-ℤ :
    (k : ℤ) →
    map-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      hom-complex-ℤ k ＝
    complex-ℤ k
  compute-hom-complex-ℤ k =
    ( inv
      ( htpy-initial-hom-Ring
        ( ring-Commutative-Ring commutative-ring-ℂ₀)
        ( hom-ring-complex-ℤ)
        ( k))) ∙
    ( compute-map-initial-hom-ring-ℂ k)

  mul-complex-ℤ :
    (a b : ℤ) → complex-ℤ (mul-ℤ a b) ＝ mul-ℂ (complex-ℤ a) (complex-ℤ b)
  mul-complex-ℤ a b =
    ( inv (compute-hom-complex-ℤ (mul-ℤ a b))) ∙
    ( preserves-mul-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      ( hom-complex-ℤ)) ∙
    ( ap-mul-Commutative-Ring commutative-ring-ℂ₀
      ( compute-hom-complex-ℤ a)
      ( compute-hom-complex-ℤ b))

  add-complex-ℤ :
    (a b : ℤ) → complex-ℤ (add-ℤ a b) ＝ add-ℂ (complex-ℤ a) (complex-ℤ b)
  add-complex-ℤ a b =
    ( inv (compute-hom-complex-ℤ (add-ℤ a b))) ∙
    ( preserves-add-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      ( hom-complex-ℤ)) ∙
    ( ap-add-Commutative-Ring commutative-ring-ℂ₀
      ( compute-hom-complex-ℤ a)
      ( compute-hom-complex-ℤ b))

  neg-complex-ℤ :
    (a : ℤ) →
    complex-ℤ (neg-ℤ a) ＝ neg-Commutative-Ring commutative-ring-ℂ₀ (complex-ℤ a)
  neg-complex-ℤ a =
    ( inv (compute-hom-complex-ℤ (neg-ℤ a))) ∙
    ( preserves-neg-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      ( hom-complex-ℤ)) ∙
    ( ap (neg-Commutative-Ring commutative-ring-ℂ₀) (compute-hom-complex-ℤ a))

  zero-complex-ℤ :
    complex-ℤ zero-ℤ ＝ zero-Commutative-Ring commutative-ring-ℂ₀
  zero-complex-ℤ =
    ( inv (compute-hom-complex-ℤ zero-ℤ)) ∙
    ( preserves-zero-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      ( hom-complex-ℤ))

  one-complex-ℤ :
    complex-ℤ one-ℤ ＝ one-Commutative-Ring commutative-ring-ℂ₀
  one-complex-ℤ =
    ( inv (compute-hom-complex-ℤ one-ℤ)) ∙
    ( preserves-one-hom-Commutative-Ring ℤ-Commutative-Ring commutative-ring-ℂ₀
      ( hom-complex-ℤ))

  power-complex-ℤ :
    (n : ℕ) (a : ℤ) →
    complex-ℤ (power-Commutative-Ring ℤ-Commutative-Ring n a) ＝
    power-ℂ₀ n (complex-ℤ a)
  power-complex-ℤ n a =
    ( inv
      ( compute-hom-complex-ℤ (power-Commutative-Ring ℤ-Commutative-Ring n a))) ∙
    ( preserves-powers-hom-Commutative-Ring ℤ-Commutative-Ring
      ( commutative-ring-ℂ₀)
      ( hom-complex-ℤ)
      ( n)
      ( a)) ∙
    ( ap (power-ℂ₀ n) (compute-hom-complex-ℤ a))
```

可換環 `commutative-ring-ℂ₀` の $1$ は `raise-ℂ lzero one-ℂ` で，`one-ℂ` とは定義的には一致しない．

```agda
abstract
  eq-one-ℂ-commutative-ring-ℂ₀ :
    one-Commutative-Ring commutative-ring-ℂ₀ ＝ one-ℂ
  eq-one-ℂ-commutative-ring-ℂ₀ = eq-sim-ℂ (sim-raise-ℂ' lzero one-ℂ)
```

## 和の先頭の切り出し（`Sums/` 候補）

$\sum_{k < n+1} g(k) = g(0) + \sum_{k < n} g(k+1)$．

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  where

  abstract
    cons-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g : ℕ → type-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R (succ-ℕ n) g ＝
      add-Commutative-Ring R (g zero-ℕ) (sum-ℕ-Commutative-Ring R n (g ∘ succ-ℕ))
    cons-sum-ℕ-Commutative-Ring zero-ℕ g =
      ( left-unit-law-add-Commutative-Ring R (g zero-ℕ)) ∙
      ( inv (right-unit-law-add-Commutative-Ring R (g zero-ℕ)))
    cons-sum-ℕ-Commutative-Ring (succ-ℕ n) g =
      ( ap
        ( λ t → add-Commutative-Ring R t (g (succ-ℕ n)))
        ( cons-sum-ℕ-Commutative-Ring n g)) ∙
      ( associative-add-Commutative-Ring R _ _ _)
```

## 参考文献

- agda-unimath, *The ring of integers*（`htpy-initial-hom-Ring`）と
  `GelfondSchneider.Transcendence.Complex.Evaluation` の `hom-ring-complex-ℤ`，`compute-map-initial-hom-ring-ℂ`
  — `compute-hom-complex-ℤ` と，それによる `mul-complex-ℤ` などに使用．
- agda-unimath, *Powers of elements in commutative rings*（ソース `commutative-algebra/powers-of-elements-commutative-rings.lagda.md`）
  — `preserves-powers-hom-Commutative-Ring`（`power-complex-ℤ`）．
- agda-unimath, *Raising universe levels of complex numbers* — `sim-raise-ℂ'`
  （`eq-one-ℂ-commutative-ring-ℂ₀`）．
- `cons-sum-ℕ-Commutative-Ring` は自前の補題（長さについての帰納法）．
