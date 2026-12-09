# 厳密な座標系と近似座標系のテンソル積

$x_1, \dots, x_k$ の（厳密な）座標系 $S$（生成元 $e_i$，$\lvert e_i\rvert \le G$）と，
$x_{k+1}$ だけの近似座標系 $T$（生成元 $f_j$，誤差 $C F$）から，
$x_1, \dots, x_{k+1}$ の近似座標系（誤差 $G^2 C F$）を作る（`approximate-tensor-coordinate-system-ℂ`）．

データ（構造定数・$1$ の座標・分母・分子）と生成元 $e_i f_j$ は段階 A の `Gelfond/Coordinates/Tensor` と同じ．
$1$ と分子の等式は厳密で，証明も段階 A と同じ（`linear-combination-tensor-ℂ` を使う）．
構造定数は，$S$ が厳密なので

$$
(e_if_j)(e_{i'}f_{j'}) - \sum s\,t\,e f
  = (e_ie_{i'})(f_jf_{j'}) - \Bigl(\sum_m s_{ii'm}e_m\Bigr)\Bigl(\sum_n t_{jj'n}f_n\Bigr)
  = (e_ie_{i'})\Bigl(f_jf_{j'} - \sum_n t_{jj'n} f_n\Bigr)
$$

（`eq-defect-approximate-tensor-ℂ`）で，大きさは $G^2 \cdot CF$ 以下．生成元の上界は $G \cdot G_T$．

```agda
module GelfondSchneider.Gelfond.Approximate.Coordinates.Tensor where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers

open import commutative-algebra.commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Coordinates.Basics
  using (eq-one-ℂ-commutative-ring-ℂ₀)
open import GelfondSchneider.Gelfond.Coordinates.Tensor
  using
    ( index-tensor-ℂ ; tensor-vector-ℂ ; generator-tensor-ℂ ;
      linear-combination-tensor-ℂ)
open import GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Reduction
  using (leq-mul-magnitude-real-ℕ-ℂ ; leq-mul-magnitude-scaled-ℂ)
```

</details>

## 構成

```agda
module _
  {k : ℕ} (x : Fin (succ-ℕ k) → ℂ lzero)
  (S : coordinate-system-ℂ k (x ∘ inl))
  (G : ℕ)
  (HG :
    (i : Fin (dim-coordinate-system-ℂ S)) →
    leq-ℝ (magnitude-ℂ (generator-coordinate-system-ℂ S i)) (real-ℕ G))
  (C : ℕ) (F : ℝ⁰⁺ lzero)
  (T :
    approximate-coordinate-system-ℂ 1
      ( λ _ → x (inr star))
      ( real-ℕ C *ℝ real-ℝ⁰⁺ F))
  where

  private
    d₁ : ℕ
    d₁ = dim-coordinate-system-ℂ S

    d₂ : ℕ
    d₂ = dim-approximate-coordinate-system-ℂ T

    𝒯 : coordinate-data 1
    𝒯 = data-approximate-coordinate-system-ℂ T

    e : Fin d₁ → ℂ lzero
    e = generator-coordinate-system-ℂ S

    f : Fin d₂ → ℂ lzero
    f = generator-approximate-coordinate-system-ℂ T

    ι : Fin (d₁ *ℕ d₂) → Fin d₁ × Fin d₂
    ι = index-tensor-ℂ d₁ d₂

    ⊗ : (Fin d₁ → ℤ) → (Fin d₂ → ℤ) → Fin (d₁ *ℕ d₂) → ℤ
    ⊗ = tensor-vector-ℂ d₁ d₂

    g : Fin (d₁ *ℕ d₂) → ℂ lzero
    g = generator-tensor-ℂ d₁ d₂ e f

    lc⊗ :
      (v : Fin d₁ → ℤ) (w : Fin d₂ → ℤ) →
      linear-combination-ℂ (d₁ *ℕ d₂) g (⊗ v w) ＝
      mul-ℂ (linear-combination-ℂ d₁ e v) (linear-combination-ℂ d₂ f w)
    lc⊗ = linear-combination-tensor-ℂ d₁ d₂ e f

    unit-S :
      linear-combination-ℂ d₁ e (unit-coordinate-system-ℂ S) ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    unit-S =
      eq-unit-coordinate-system-ℂ S ∙ inv eq-one-ℂ-commutative-ring-ℂ₀

    unit-T :
      linear-combination-ℂ d₂ f (unit-coordinate-data 𝒯) ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    unit-T =
      eq-unit-approximate-coordinate-system-ℂ T ∙
      inv eq-one-ℂ-commutative-ring-ℂ₀

  structure-constant-approximate-tensor-ℂ :
    Fin (d₁ *ℕ d₂) → Fin (d₁ *ℕ d₂) → Fin (d₁ *ℕ d₂) → ℤ
  structure-constant-approximate-tensor-ℂ l l' =
    ⊗ ( structure-constant-coordinate-system-ℂ S (pr1 (ι l)) (pr1 (ι l')))
      ( structure-constant-coordinate-data 𝒯 (pr2 (ι l)) (pr2 (ι l')))

  unit-approximate-tensor-ℂ : Fin (d₁ *ℕ d₂) → ℤ
  unit-approximate-tensor-ℂ =
    ⊗ (unit-coordinate-system-ℂ S) (unit-coordinate-data 𝒯)

  denominator-approximate-tensor-ℂ : Fin (succ-ℕ k) → ℕ
  denominator-approximate-tensor-ℂ (inl i) =
    denominator-coordinate-system-ℂ S i
  denominator-approximate-tensor-ℂ (inr _) =
    denominator-coordinate-data 𝒯 (inr star)

  is-positive-denominator-approximate-tensor-ℂ :
    (i : Fin (succ-ℕ k)) → leq-ℕ 1 (denominator-approximate-tensor-ℂ i)
  is-positive-denominator-approximate-tensor-ℂ (inl i) =
    is-positive-denominator-coordinate-system-ℂ S i
  is-positive-denominator-approximate-tensor-ℂ (inr _) =
    is-positive-denominator-coordinate-data 𝒯 (inr star)

  numerator-approximate-tensor-ℂ : Fin (succ-ℕ k) → Fin (d₁ *ℕ d₂) → ℤ
  numerator-approximate-tensor-ℂ (inl i) =
    ⊗ (numerator-coordinate-system-ℂ S i) (unit-coordinate-data 𝒯)
  numerator-approximate-tensor-ℂ (inr _) =
    ⊗ (unit-coordinate-system-ℂ S) (numerator-coordinate-data 𝒯 (inr star))

  data-approximate-tensor-ℂ : coordinate-data (succ-ℕ k)
  data-approximate-tensor-ℂ =
    make-coordinate-data
      ( d₁ *ℕ d₂)
      ( structure-constant-approximate-tensor-ℂ)
      ( unit-approximate-tensor-ℂ)
      ( denominator-approximate-tensor-ℂ)
      ( is-positive-denominator-approximate-tensor-ℂ)
      ( numerator-approximate-tensor-ℂ)

  generator-bound-approximate-tensor-ℂ : ℕ
  generator-bound-approximate-tensor-ℂ =
    G *ℕ generator-bound-approximate-coordinate-system-ℂ T

  abstract
    eq-defect-approximate-tensor-ℂ :
      (l l' : Fin (d₁ *ℕ d₂)) →
      add-ℂ
        ( mul-ℂ (g l) (g l'))
        ( neg-ℂ
          ( linear-combination-ℂ (d₁ *ℕ d₂) g
            ( structure-constant-approximate-tensor-ℂ l l'))) ＝
      mul-ℂ
        ( mul-ℂ (e (pr1 (ι l))) (e (pr1 (ι l'))))
        ( add-ℂ
          ( mul-ℂ (f (pr2 (ι l))) (f (pr2 (ι l'))))
          ( neg-ℂ
            ( linear-combination-ℂ d₂ f
              ( structure-constant-coordinate-data 𝒯 (pr2 (ι l)) (pr2 (ι l'))))))
    eq-defect-approximate-tensor-ℂ l l' =
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _ _)
        ( ap
          ( neg-Commutative-Ring commutative-ring-ℂ₀)
          ( ( lc⊗ _ _) ∙
            ( ap
              ( λ t →
                mul-ℂ t
                  ( linear-combination-ℂ d₂ f
                    ( structure-constant-coordinate-data 𝒯
                      ( pr2 (ι l))
                      ( pr2 (ι l')))))
              ( inv
                ( eq-structure-constant-coordinate-system-ℂ S
                  ( pr1 (ι l))
                  ( pr1 (ι l')))))))) ∙
      ( ap
        ( add-Commutative-Ring commutative-ring-ℂ₀ _)
        ( inv
          ( right-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀ _ _))) ∙
      ( inv
        ( left-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀ _ _ _))

    leq-structure-constant-approximate-tensor-ℂ :
      (l l' : Fin (d₁ *ℕ d₂)) →
      leq-ℝ
        ( magnitude-ℂ
          ( add-ℂ
            ( mul-ℂ (g l) (g l'))
            ( neg-ℂ
              ( linear-combination-ℂ (d₁ *ℕ d₂) g
                ( structure-constant-approximate-tensor-ℂ l l')))))
        ( real-ℕ ((G *ℕ G) *ℕ C) *ℝ real-ℝ⁰⁺ F)
    leq-structure-constant-approximate-tensor-ℂ l l' =
      transitive-leq-ℝ _ _ _
        ( leq-mul-magnitude-scaled-ℂ
          ( mul-ℂ (e (pr1 (ι l))) (e (pr1 (ι l'))))
          ( _)
          ( G *ℕ G)
          ( C)
          ( F)
          ( leq-mul-magnitude-real-ℕ-ℂ
            ( e (pr1 (ι l)))
            ( e (pr1 (ι l')))
            ( G)
            ( G)
            ( HG (pr1 (ι l)))
            ( HG (pr1 (ι l'))))
          ( leq-structure-constant-approximate-coordinate-system-ℂ T
            ( pr2 (ι l))
            ( pr2 (ι l'))))
        ( leq-eq-ℝ (ap magnitude-ℂ (eq-defect-approximate-tensor-ℂ l l')))

    eq-unit-approximate-tensor-ℂ :
      linear-combination-ℂ (d₁ *ℕ d₂) g unit-approximate-tensor-ℂ ＝ one-ℂ
    eq-unit-approximate-tensor-ℂ =
      ( lc⊗ _ _) ∙
      ( ap-mul-ℂ unit-S unit-T) ∙
      ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _) ∙
      ( eq-one-ℂ-commutative-ring-ℂ₀)

    eq-numerator-approximate-tensor-ℂ :
      (i : Fin (succ-ℕ k)) →
      mul-ℂ (complex-ℕ (denominator-approximate-tensor-ℂ i)) (x i) ＝
      linear-combination-ℂ (d₁ *ℕ d₂) g (numerator-approximate-tensor-ℂ i)
    eq-numerator-approximate-tensor-ℂ (inl i) =
      ( eq-numerator-coordinate-system-ℂ S i) ∙
      ( inv (right-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)) ∙
      ( ap (mul-ℂ _) (inv unit-T)) ∙
      ( inv (lc⊗ _ _))
    eq-numerator-approximate-tensor-ℂ (inr star) =
      ( eq-numerator-approximate-coordinate-system-ℂ T (inr star)) ∙
      ( inv (left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)) ∙
      ( ap
        ( λ t →
          mul-ℂ t
            ( linear-combination-ℂ d₂ f
              ( numerator-coordinate-data 𝒯 (inr star))))
        ( inv unit-S)) ∙
      ( inv
        ( lc⊗
          ( unit-coordinate-system-ℂ S)
          ( numerator-coordinate-data 𝒯 (inr star))))

    leq-generator-bound-approximate-tensor-ℂ :
      (l : Fin (d₁ *ℕ d₂)) →
      leq-ℝ
        ( magnitude-ℂ (g l))
        ( real-ℕ generator-bound-approximate-tensor-ℂ)
    leq-generator-bound-approximate-tensor-ℂ l =
      leq-mul-magnitude-real-ℕ-ℂ
        ( e (pr1 (ι l)))
        ( f (pr2 (ι l)))
        ( G)
        ( generator-bound-approximate-coordinate-system-ℂ T)
        ( HG (pr1 (ι l)))
        ( leq-generator-bound-approximate-coordinate-system-ℂ T (pr2 (ι l)))

  approximate-tensor-coordinate-system-ℂ :
    approximate-coordinate-system-ℂ (succ-ℕ k) x
      ( real-ℕ ((G *ℕ G) *ℕ C) *ℝ real-ℝ⁰⁺ F)
  approximate-tensor-coordinate-system-ℂ =
    make-approximate-coordinate-system-ℂ
      ( data-approximate-tensor-ℂ)
      ( g)
      ( leq-structure-constant-approximate-tensor-ℂ)
      ( eq-unit-approximate-tensor-ℂ)
      ( eq-numerator-approximate-tensor-ℂ)
      ( generator-bound-approximate-tensor-ℂ)
      ( leq-generator-bound-approximate-tensor-ℂ)
```

## 参考文献

- `exists-approximate-coordinate-system-ℂ`（`Gelfond.Approximate.Coordinates`）の説明と STRUCTURE.md §5 — 近似のテンソル積と，
  構造定数の誤差が $G_S^2\eta_T$ 以下になることの説明（自前の構成）．
- 段階 A の `GelfondSchneider.Gelfond.Coordinates.Tensor`（このプロジェクト）— データ・生成元・
  `linear-combination-tensor-ℂ` を再利用し，$1$ と分子の等式の証明をそのまま移した（自前の構成）．
- `GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Reduction`（このプロジェクト）—
  `leq-mul-magnitude-real-ℕ-ℂ`，`leq-mul-magnitude-scaled-ℂ`．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/commutative-rings`（`interchange-mul-mul-Commutative-Ring`，
  `right-negative-law-mul-Commutative-Ring`，`left-distributive-mul-add-Commutative-Ring`）．
