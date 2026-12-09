# 近似 Liouville：値の線形性

生成元 $e_1, \dots, e_d$ を任意に固定したときの値 $\mathrm{ev}(v) = \sum_l v_l e_l$（`linear-combination-ℂ d e`）は，
和・整数倍と厳密に両立する．構造定数を使わないので，近似座標系でもそのまま成り立つ．
段階 A の `Gelfond/CoordinateArithmetic` の `ev-sum-vector-coordinate-system-ℂ` などと同じ証明を，
座標系ではなく生成元の列の上で述べ直した．

```agda
module GelfondSchneider.Gelfond.Approximate.Liouville.Linearity where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-extensionality

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.Homomorphisms
  using (preserves-sum-fin-sequence-additive-map-Commutative-Ring)
open import GelfondSchneider.Sums.Reindexing
  using (commute-sum-fin-sequence-type-Commutative-Ring)
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using
    ( add-complex-ℤ
    ; mul-complex-ℤ
    ; zero-complex-ℤ
    ; eq-zero-commutative-ring-ℂ₀)
```

</details>

## 和・整数倍・零

```agda
module _
  (d : ℕ) (e : Fin d → ℂ lzero)
  where

  abstract
    ev-sum-linear-combination-ℂ :
      (n : ℕ) (f : Fin n → Fin d → ℤ) →
      linear-combination-ℂ d e (λ l → sum-ℤ n (λ j → f j l)) ＝
      sum-ℂ₀ n (λ j → linear-combination-ℂ d e (f j))
    ev-sum-linear-combination-ℂ n f =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ l →
          ( ap
            ( λ z → mul-ℂ z (e l))
            ( preserves-sum-fin-sequence-additive-map-Commutative-Ring
              ( ℤ-Commutative-Ring)
              ( commutative-ring-ℂ₀)
              ( complex-ℤ)
              ( zero-complex-ℤ)
              ( add-complex-ℤ)
              ( n)
              ( λ j → f j l))) ∙
          ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring
            ( commutative-ring-ℂ₀)
            ( n)
            ( λ j → complex-ℤ (f j l))
            ( e l)))) ∙
      ( commute-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d n
        ( λ l j → mul-ℂ (complex-ℤ (f j l)) (e l)))

    ev-right-scalar-mul-linear-combination-ℂ :
      (k : ℤ) (v : Fin d → ℤ) →
      linear-combination-ℂ d e (λ l → mul-ℤ (v l) k) ＝
      mul-ℂ (complex-ℤ k) (linear-combination-ℂ d e v)
    ev-right-scalar-mul-linear-combination-ℂ k v =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ l →
          ( ap
            ( λ z → mul-ℂ z (e l))
            ( ( mul-complex-ℤ (v l) k) ∙
              ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
                ( complex-ℤ (v l))
                ( complex-ℤ k)))) ∙
          ( associative-mul-Commutative-Ring commutative-ring-ℂ₀
            ( complex-ℤ k)
            ( complex-ℤ (v l))
            ( e l)))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d)
          ( complex-ℤ k)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (e l))))

    ev-zero-linear-combination-ℂ :
      linear-combination-ℂ d e (λ _ → zero-ℤ) ＝
      zero-Commutative-Ring commutative-ring-ℂ₀
    ev-zero-linear-combination-ℂ =
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d)
          ( complex-ℤ zero-ℤ)
          ( e))) ∙
      ( ap
        ( λ z → mul-ℂ z (sum-ℂ₀ d e))
        ( zero-complex-ℤ)) ∙
      ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ (sum-ℂ₀ d e))
```

## 零になる一次結合の値

$\sum_j w_{j,l}\,q_j = 0$（座標ごと）なら $\sum_j q_j\,\mathrm{ev}(w_j) = 0$．

```agda
  abstract
    ev-vanishing-linear-combination-ℂ :
      (n : ℕ) (q : Fin n → ℤ) (w : Fin n → Fin d → ℤ) →
      ( (l : Fin d) → sum-ℤ n (λ j → mul-ℤ (w j l) (q j)) ＝ zero-ℤ) →
      sum-ℂ₀ n
        ( λ j → mul-ℂ (complex-ℤ (q j)) (linear-combination-ℂ d e (w j))) ＝
      zero-Commutative-Ring commutative-ring-ℂ₀
    ev-vanishing-linear-combination-ℂ n q w Z =
      ( inv
        ( ( ev-sum-linear-combination-ℂ n (λ j l → mul-ℤ (w j l) (q j))) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
            ( λ j → ev-right-scalar-mul-linear-combination-ℂ (q j) (w j))))) ∙
      ( ap (linear-combination-ℂ d e) (eq-htpy Z)) ∙
      ( ev-zero-linear-combination-ℂ)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（段階 A の `Gelfond/CoordinateArithmetic` の線形性の証明を，
  生成元の列の上で述べ直したもの）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`
  （`htpy-`・`left-`・`right-distributive-mul-sum-fin-sequence-type-Commutative-Ring`）．
