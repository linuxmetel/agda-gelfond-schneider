# 主係数によるモニックな関係の欠損（根の仮定なし）

段階 A の `Gelfond/Coordinates/Leading` の「モニックな関係」の節を，仮定 $\sum_{n \le D} c_n x^n = 0$ を外して一般化する．
段階 A の補題は（証明では使わないが）その仮定をモジュールの引数に取っているので，ここに写して書き直す．

$a = c_D$，$A = a$（複素数として），$z = a x$，
$r_0 = 0$，$r_{n+1} = -c_n a^{D-1-n}$（`relation-coefficient-defect-ℂ`，段階 A と同じ式）とおく．
$T_n = c_n a^{D-1-n} z^{n+1}$ とすると，段階 A と同じ計算で

$$
\sum_{n<D} T_n + z^{D+1} = a^D x \cdot \sum_{n \le D} c_n x^n =: \Delta \qquad(\texttt{defect-ℂ}),
$$

$\sum_n r_n z^n = -\sum_{n<D} T_n$ なので

$$
z^{D+1} = \sum_{n \le D} r_n z^n + \Delta \qquad(\texttt{monic-relation-defect-ℂ}).
$$

段階 A の `monic-relation-leading-ℂ` は $\Delta = 0$ の場合にあたる．

```agda
module GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Defect where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Gelfond.Coordinates.Basics
  using
    ( mul-complex-ℤ ; neg-complex-ℤ ; zero-complex-ℤ ; power-complex-ℤ ;
      cons-sum-ℕ-Commutative-Ring)
open import GelfondSchneider.Gelfond.Coordinates.Reduction
  using (ev-power-basis-ℂ)
```

</details>

## 関係の係数と欠損

```agda
module _
  (x : ℂ lzero) (D : ℕ) (c : ℕ → ℤ)
  where

  element-defect-ℂ : ℂ lzero
  element-defect-ℂ = mul-ℂ (complex-ℤ (c D)) x

  relation-coefficient-defect-ℂ : ℕ → ℤ
  relation-coefficient-defect-ℂ zero-ℕ = zero-ℤ
  relation-coefficient-defect-ℂ (succ-ℕ n) =
    neg-ℤ
      ( mul-ℤ
        ( c n)
        ( power-Commutative-Ring ℤ-Commutative-Ring
          ( truncated-diff-ℕ D (succ-ℕ n))
          ( c D)))

  defect-ℂ : ℂ lzero
  defect-ℂ =
    mul-ℂ
      ( mul-ℂ (power-ℂ₀ D (complex-ℤ (c D))) x)
      ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n → mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)))

  private
    A : ℂ lzero
    A = complex-ℤ (c D)

    z : ℂ lzero
    z = element-defect-ℂ

    T : ℕ → ℂ lzero
    T n =
      mul-ℂ
        ( complex-ℤ (c n))
        ( mul-ℂ
          ( power-ℂ₀ (truncated-diff-ℕ D (succ-ℕ n)) A)
          ( power-ℂ₀ (succ-ℕ n) z))

  abstract
    ev-relation-coefficient-defect-ℂ :
      ev-power-basis-ℂ z D relation-coefficient-defect-ℂ ＝
      neg-Commutative-Ring commutative-ring-ℂ₀
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
    ev-relation-coefficient-defect-ℂ =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D _) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ z)) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))
        ( ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
            ( λ n →
              ( ap
                ( λ t → mul-ℂ t (power-ℂ₀ (succ-ℕ n) z))
                ( ( neg-complex-ℤ _) ∙
                  ( ap
                    ( neg-Commutative-Ring commutative-ring-ℂ₀)
                    ( ( mul-complex-ℤ _ _) ∙
                      ( ap
                        ( mul-ℂ (complex-ℤ (c n)))
                        ( power-complex-ℤ
                          ( truncated-diff-ℕ D (succ-ℕ n))
                          ( c D))))))) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ _) ∙
              ( ap
                ( neg-Commutative-Ring commutative-ring-ℂ₀)
                ( associative-mul-Commutative-Ring commutative-ring-ℂ₀
                  _ _ _)))) ∙
          ( neg-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

    pointwise-defect-ℂ :
      (n : ℕ) → leq-ℕ (succ-ℕ n) D →
      mul-ℂ
        ( mul-ℂ (power-ℂ₀ D A) x)
        ( mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)) ＝
      T n
    pointwise-defect-ℂ n K =
      ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
        ( power-ℂ₀ D A)
        ( x)
        ( complex-ℤ (c n))
        ( power-ℂ₀ n x)) ∙
      ( ap-mul-ℂ
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( power-ℂ₀ D A)
          ( complex-ℤ (c n)))
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( x)
          ( power-ℂ₀ n x))) ∙
      ( associative-mul-Commutative-Ring commutative-ring-ℂ₀
        ( complex-ℤ (c n))
        ( power-ℂ₀ D A)
        ( mul-ℂ (power-ℂ₀ n x) x)) ∙
      ( ap
        ( mul-ℂ (complex-ℤ (c n)))
        ( inv
          ( ( ap
              ( mul-ℂ (power-ℂ₀ (truncated-diff-ℕ D (succ-ℕ n)) A))
              ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                ( succ-ℕ n)
                ( A)
                ( x))) ∙
            ( inv (associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _)) ∙
            ( ap
              ( λ t → mul-ℂ t (power-ℂ₀ (succ-ℕ n) x))
              ( ( inv
                  ( distributive-power-add-Commutative-Ring commutative-ring-ℂ₀
                    ( truncated-diff-ℕ D (succ-ℕ n))
                    ( succ-ℕ n))) ∙
                ( ap
                  ( λ m → power-ℂ₀ m A)
                  ( add-truncated-diff-ℕ D (succ-ℕ n) K)))) ∙
            ( ap
              ( mul-ℂ (power-ℂ₀ D A))
              ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n x)))))

    top-defect-ℂ :
      mul-ℂ
        ( mul-ℂ (power-ℂ₀ D A) x)
        ( mul-ℂ A (power-ℂ₀ D x)) ＝
      power-ℂ₀ (succ-ℕ D) z
    top-defect-ℂ =
      ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
        ( power-ℂ₀ D A)
        ( x)
        ( A)
        ( power-ℂ₀ D x)) ∙
      ( ap
        ( mul-ℂ (mul-ℂ (power-ℂ₀ D A) A))
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( x)
          ( power-ℂ₀ D x))) ∙
      ( inv
        ( ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ D)
            ( A)
            ( x)) ∙
          ( ap-mul-ℂ
            ( power-succ-Commutative-Ring commutative-ring-ℂ₀ D A)
            ( power-succ-Commutative-Ring commutative-ring-ℂ₀ D x))))

    sum-top-defect-ℂ :
      add-Commutative-Ring commutative-ring-ℂ₀
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
        ( power-ℂ₀ (succ-ℕ D) z) ＝
      defect-ℂ
    sum-top-defect-ℂ =
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( inv
          ( htpy-bounded-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
            ( pointwise-defect-ℂ)))
        ( inv top-defect-ℂ)) ∙
      ( inv
        ( left-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( mul-ℂ (power-ℂ₀ D A) x)
          ( λ n → mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x))))

    monic-relation-defect-ℂ :
      power-ℂ₀ (succ-ℕ D) z ＝
      add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D relation-coefficient-defect-ℂ)
        ( defect-ℂ)
    monic-relation-defect-ℂ =
      ( inv
        ( is-retraction-left-subtraction-Commutative-Ring commutative-ring-ℂ₀
          ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
          ( power-ℂ₀ (succ-ℕ D) z))) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( inv ev-relation-coefficient-defect-ℂ)
        ( sum-top-defect-ℂ))
```

## 参考文献

- `GelfondSchneider.Gelfond.Coordinates.Leading`（段階 A，このプロジェクト）の「モニックな関係」の節
  （`relation-coefficient-leading-ℂ`，`ev-relation-coefficient-leading-ℂ`，`pointwise-leading-ℂ`，`top-leading-ℂ`，
  `sum-top-leading-ℂ`，`monic-relation-leading-ℂ`）— 式と証明をそのまま写し，仮定 $f(x) = 0$ を使う最後の段を外した．
  自前の構成で，特定の文献には依っていない．
- $\Delta_f = a^{D}\gamma f(\gamma)$ の形は自前の構成で，特定の文献には依っていない（STRUCTURE.md §5）．
