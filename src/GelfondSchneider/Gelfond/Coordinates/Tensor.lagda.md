# 座標系のテンソル積

$x_1, \dots, x_k$ の座標系 $S$（生成元 $e_i$，$i < d_1$）と，$x_{k+1}$ だけの座標系 $T$（生成元 $f_j$，$j < d_2$）から，
$x_1, \dots, x_{k+1}$ の座標系を作る（`tensor-coordinate-system-ℂ`）．

- 生成元は $e_i f_j$．添字は unimath の同値 `product-Fin d₁ d₂ : Fin d₁ × Fin d₂ ≃ Fin (d₁ d₂)` の逆で $(i, j)$ に戻す．
- 整数ベクトル $v$（$S$ の座標）と $w$（$T$ の座標）のテンソル $(v \otimes w)_{(i,j)} = v_i w_j$ の値は
  $\mathrm{ev}_S(v)\,\mathrm{ev}_T(w)$（`linear-combination-tensor-coordinate-system-ℂ`，Fubini と分配法則）．
- 構造定数・$1$ の座標・$c_i x_i$ の座標は，それぞれ $S$ と $T$ のもののテンソル（$S$ 側の $x_i$ には $T$ の $1$ の座標，
  $T$ 側の $x_{k+1}$ には $S$ の $1$ の座標を組み合わせる）．

$k = 0$ のときの座標系（生成元 $1$ だけ）は `base-coordinate-system-ℂ`．

```agda
module GelfondSchneider.Gelfond.Coordinates.Tensor where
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
open import foundation.equivalences

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.cartesian-product-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.Reindexing
open import GelfondSchneider.Gelfond.Coordinates.Basics
```

</details>

## テンソルの値

```agda
module _
  (d₁ d₂ : ℕ)
  where

  index-tensor-ℂ : Fin (d₁ *ℕ d₂) → Fin d₁ × Fin d₂
  index-tensor-ℂ = map-inv-equiv (product-Fin d₁ d₂)

  tensor-vector-ℂ : (Fin d₁ → ℤ) → (Fin d₂ → ℤ) → Fin (d₁ *ℕ d₂) → ℤ
  tensor-vector-ℂ v w l =
    mul-ℤ (v (pr1 (index-tensor-ℂ l))) (w (pr2 (index-tensor-ℂ l)))

module _
  (d₁ d₂ : ℕ) (e : Fin d₁ → ℂ lzero) (f : Fin d₂ → ℂ lzero)
  where

  generator-tensor-ℂ : Fin (d₁ *ℕ d₂) → ℂ lzero
  generator-tensor-ℂ l =
    mul-ℂ
      ( e (pr1 (index-tensor-ℂ d₁ d₂ l)))
      ( f (pr2 (index-tensor-ℂ d₁ d₂ l)))

  abstract
    linear-combination-tensor-ℂ :
      (v : Fin d₁ → ℤ) (w : Fin d₂ → ℤ) →
      linear-combination-ℂ (d₁ *ℕ d₂) generator-tensor-ℂ
        ( tensor-vector-ℂ d₁ d₂ v w) ＝
      mul-ℂ (linear-combination-ℂ d₁ e v) (linear-combination-ℂ d₂ f w)
    linear-combination-tensor-ℂ v w =
      ( fubini-sum-fin-sequence-type-Commutative-Ring' commutative-ring-ℂ₀ d₁ d₂
        ( λ i j → mul-ℂ (complex-ℤ (mul-ℤ (v i) (w j))) (mul-ℂ (e i) (f j)))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d₁
        ( λ i →
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d₂
            ( λ j →
              ( ap (λ t → mul-ℂ t (mul-ℂ (e i) (f j))) (mul-complex-ℤ (v i) (w j))) ∙
              ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _ _))) ∙
          ( inv
            ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( d₂)
              ( mul-ℂ (complex-ℤ (v i)) (e i))
              ( λ j → mul-ℂ (complex-ℤ (w j)) (f j)))))) ∙
      ( inv
        ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d₁)
          ( λ i → mul-ℂ (complex-ℤ (v i)) (e i))
          ( linear-combination-ℂ d₂ f w)))
```

## テンソル積の座標系

```agda
module _
  {k : ℕ} (x : Fin (succ-ℕ k) → ℂ lzero)
  (S : coordinate-system-ℂ k (x ∘ inl))
  (T : coordinate-system-ℂ 1 (λ _ → x (inr star)))
  where

  private
    d₁ : ℕ
    d₁ = dim-coordinate-system-ℂ S

    d₂ : ℕ
    d₂ = dim-coordinate-system-ℂ T

    e : Fin d₁ → ℂ lzero
    e = generator-coordinate-system-ℂ S

    f : Fin d₂ → ℂ lzero
    f = generator-coordinate-system-ℂ T

    ι : Fin (d₁ *ℕ d₂) → Fin d₁ × Fin d₂
    ι = index-tensor-ℂ d₁ d₂

    ⊗ : (Fin d₁ → ℤ) → (Fin d₂ → ℤ) → Fin (d₁ *ℕ d₂) → ℤ
    ⊗ = tensor-vector-ℂ d₁ d₂

    lc⊗ :
      (v : Fin d₁ → ℤ) (w : Fin d₂ → ℤ) →
      linear-combination-ℂ (d₁ *ℕ d₂) (generator-tensor-ℂ d₁ d₂ e f) (⊗ v w) ＝
      mul-ℂ (linear-combination-ℂ d₁ e v) (linear-combination-ℂ d₂ f w)
    lc⊗ = linear-combination-tensor-ℂ d₁ d₂ e f

    unit-S :
      linear-combination-ℂ d₁ e (unit-coordinate-system-ℂ S) ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    unit-S =
      eq-unit-coordinate-system-ℂ S ∙ inv eq-one-ℂ-commutative-ring-ℂ₀

    unit-T :
      linear-combination-ℂ d₂ f (unit-coordinate-system-ℂ T) ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    unit-T =
      eq-unit-coordinate-system-ℂ T ∙ inv eq-one-ℂ-commutative-ring-ℂ₀

  denominator-tensor-coordinate-system-ℂ : Fin (succ-ℕ k) → ℕ
  denominator-tensor-coordinate-system-ℂ (inl i) =
    denominator-coordinate-system-ℂ S i
  denominator-tensor-coordinate-system-ℂ (inr _) =
    denominator-coordinate-system-ℂ T (inr star)

  is-positive-denominator-tensor-coordinate-system-ℂ :
    (i : Fin (succ-ℕ k)) →
    leq-ℕ 1 (denominator-tensor-coordinate-system-ℂ i)
  is-positive-denominator-tensor-coordinate-system-ℂ (inl i) =
    is-positive-denominator-coordinate-system-ℂ S i
  is-positive-denominator-tensor-coordinate-system-ℂ (inr _) =
    is-positive-denominator-coordinate-system-ℂ T (inr star)

  numerator-tensor-coordinate-system-ℂ :
    Fin (succ-ℕ k) → Fin (d₁ *ℕ d₂) → ℤ
  numerator-tensor-coordinate-system-ℂ (inl i) =
    ⊗ (numerator-coordinate-system-ℂ S i) (unit-coordinate-system-ℂ T)
  numerator-tensor-coordinate-system-ℂ (inr _) =
    ⊗ (unit-coordinate-system-ℂ S) (numerator-coordinate-system-ℂ T (inr star))

  abstract
    eq-numerator-tensor-coordinate-system-ℂ :
      (i : Fin (succ-ℕ k)) →
      mul-ℂ (complex-ℕ (denominator-tensor-coordinate-system-ℂ i)) (x i) ＝
      linear-combination-ℂ (d₁ *ℕ d₂) (generator-tensor-ℂ d₁ d₂ e f)
        ( numerator-tensor-coordinate-system-ℂ i)
    eq-numerator-tensor-coordinate-system-ℂ (inl i) =
      ( eq-numerator-coordinate-system-ℂ S i) ∙
      ( inv (right-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)) ∙
      ( ap (mul-ℂ _) (inv unit-T)) ∙
      ( inv (lc⊗ _ _))
    eq-numerator-tensor-coordinate-system-ℂ (inr star) =
      ( eq-numerator-coordinate-system-ℂ T (inr star)) ∙
      ( inv (left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)) ∙
      ( ap
        ( λ t →
          mul-ℂ t
            ( linear-combination-ℂ d₂ f
              ( numerator-coordinate-system-ℂ T (inr star))))
        ( inv unit-S)) ∙
      ( inv
        ( lc⊗
          ( unit-coordinate-system-ℂ S)
          ( numerator-coordinate-system-ℂ T (inr star))))

    eq-structure-constant-tensor-coordinate-system-ℂ :
      (l l' : Fin (d₁ *ℕ d₂)) →
      mul-ℂ (generator-tensor-ℂ d₁ d₂ e f l) (generator-tensor-ℂ d₁ d₂ e f l') ＝
      linear-combination-ℂ (d₁ *ℕ d₂) (generator-tensor-ℂ d₁ d₂ e f)
        ( ⊗
          ( structure-constant-coordinate-system-ℂ S
            ( pr1 (ι l))
            ( pr1 (ι l')))
          ( structure-constant-coordinate-system-ℂ T
            ( pr2 (ι l))
            ( pr2 (ι l'))))
    eq-structure-constant-tensor-coordinate-system-ℂ l l' =
      ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _ _) ∙
      ( ap-mul-ℂ
        ( eq-structure-constant-coordinate-system-ℂ S (pr1 (ι l)) (pr1 (ι l')))
        ( eq-structure-constant-coordinate-system-ℂ T (pr2 (ι l)) (pr2 (ι l')))) ∙
      ( inv (lc⊗ _ _))

    eq-unit-tensor-coordinate-system-ℂ :
      linear-combination-ℂ (d₁ *ℕ d₂) (generator-tensor-ℂ d₁ d₂ e f)
        ( ⊗ (unit-coordinate-system-ℂ S) (unit-coordinate-system-ℂ T)) ＝
      one-ℂ
    eq-unit-tensor-coordinate-system-ℂ =
      ( lc⊗ _ _) ∙
      ( ap-mul-ℂ unit-S unit-T) ∙
      ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _) ∙
      ( eq-one-ℂ-commutative-ring-ℂ₀)

  tensor-coordinate-system-ℂ : coordinate-system-ℂ (succ-ℕ k) x
  tensor-coordinate-system-ℂ =
    make-coordinate-system-ℂ
      ( d₁ *ℕ d₂)
      ( generator-tensor-ℂ d₁ d₂ e f)
      ( λ l l' →
        ⊗
          ( structure-constant-coordinate-system-ℂ S
            ( pr1 (ι l))
            ( pr1 (ι l')))
          ( structure-constant-coordinate-system-ℂ T
            ( pr2 (ι l))
            ( pr2 (ι l'))))
      ( eq-structure-constant-tensor-coordinate-system-ℂ)
      ( ⊗ (unit-coordinate-system-ℂ S) (unit-coordinate-system-ℂ T))
      ( eq-unit-tensor-coordinate-system-ℂ)
      ( denominator-tensor-coordinate-system-ℂ)
      ( is-positive-denominator-tensor-coordinate-system-ℂ)
      ( numerator-tensor-coordinate-system-ℂ)
      ( eq-numerator-tensor-coordinate-system-ℂ)
```

## $k = 0$ の座標系

生成元は $1$ だけ，構造定数も $1$ の座標も $1$．

```agda
abstract
  linear-combination-one-ℂ :
    linear-combination-ℂ 1 (λ _ → one-ℂ) (λ _ → one-ℤ) ＝ one-ℂ
  linear-combination-one-ℂ =
    ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _) ∙
    ( ap (λ t → mul-ℂ t one-ℂ) one-complex-ℤ) ∙
    ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ one-ℂ)

  mul-one-one-ℂ : mul-ℂ one-ℂ one-ℂ ＝ one-ℂ
  mul-one-one-ℂ =
    ( ap (λ t → mul-ℂ t one-ℂ) (inv eq-one-ℂ-commutative-ring-ℂ₀)) ∙
    ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ one-ℂ)

base-coordinate-system-ℂ :
  (x : Fin zero-ℕ → ℂ lzero) → coordinate-system-ℂ zero-ℕ x
base-coordinate-system-ℂ x =
  make-coordinate-system-ℂ
    ( 1)
    ( λ _ → one-ℂ)
    ( λ _ _ _ → one-ℤ)
    ( λ _ _ → mul-one-one-ℂ ∙ inv linear-combination-one-ℂ)
    ( λ _ → one-ℤ)
    ( linear-combination-one-ℂ)
    ( λ ())
    ( λ ())
    ( λ ())
    ( λ ())
```

## 参考文献

- agda-unimath, *Cartesian products of finite types*（ソース `univalent-combinatorics/cartesian-product-types.lagda.md`）— `product-Fin`．
  テンソル積の添字（`index-tensor-ℂ`）に使用．
- `GelfondSchneider.Sums.Reindexing` の `fubini-sum-fin-sequence-type-Commutative-Ring'`（このプロジェクト）．
- テンソル積による座標系の構成は自前の構成で，特定の文献には依っていない．
