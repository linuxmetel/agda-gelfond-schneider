# 欠損つきの関係による冪の簡約と，一つの数の近似座標系

$z \in \mathbb{C}$ が，整数係数のモニックな関係を**欠損 $\Delta$ つきで**満たすとする：

$$
z^{D+1} = \sum_{n < D+1} r_n z^n + \Delta .
$$

段階 A の `Gelfond/Coordinates/Reduction` の簡約 $R_N$ は整数の再帰なので，同じ式で定義し直す
（段階 A の定義は関係の等式をモジュールの引数に取っているので，そのままでは使えない）．

- $R_0 = (1, 0, \dots, 0)$，$R_{N+1}(n) = R_N(n-1) + R_N(D)\,r_n$（`reduce-power-approximate`）．
- 値の誤差 $\mathrm{err}_0 = 0$，$\mathrm{err}_{N+1} = z\,\mathrm{err}_N + R_N(D)\,\Delta$（`error-approximate-reduction-ℂ`）とおくと
  $z^N = \sum_n R_N(n) z^n + \mathrm{err}_N$（`ev-approximate-reduce-power-ℂ`）．
- $\lvert z\rvert \le K = k+1$，$\lvert\Delta\rvert \le P F$ なら $\lvert\mathrm{err}_N\rvert \le C_N F$．
  ここで $C_0 = 0$，$C_{N+1} = K C_N + \lvert R_N(D)\rvert P$（`bound-error-approximate-reduction`）．$C_N$ は $N$ について単調．
- 生成元 $1, z, \dots, z^D$，構造定数 $R_{j+l}(m)$ で，誤差 $C_{2D} F$ の近似座標系になる
  （`approximate-single-coordinate-system-reduction-ℂ`）．生成元の上界は $K^D$．

```agda
module GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Reduction where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
  using (magnitude-zero-commutative-ring-ℂ)
open import GelfondSchneider.Analysis.Magnitude
  using (triangle-inequality-magnitude-ℂ)
open import GelfondSchneider.Gelfond.Coordinates.Basics
  using
    ( mul-complex-ℤ ; add-complex-ℤ ; zero-complex-ℤ ; one-complex-ℤ ;
      cons-sum-ℕ-Commutative-Ring ; eq-one-ℂ-commutative-ring-ℂ₀)
open import GelfondSchneider.Gelfond.Coordinates.Reduction
  using (ev-power-basis-ℂ)
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using (leq-magnitude-complex-ℤ)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
  using (mul-real-ℕ)
```

</details>

## 絶対値の評価の小さな補題

```agda
abstract
  leq-mul-magnitude-real-ℕ-ℂ :
    (u v : ℂ lzero) (A B : ℕ) →
    leq-ℝ (magnitude-ℂ u) (real-ℕ A) →
    leq-ℝ (magnitude-ℂ v) (real-ℕ B) →
    leq-ℝ (magnitude-ℂ (mul-ℂ u v)) (real-ℕ (A *ℕ B))
  leq-mul-magnitude-real-ℕ-ℂ u v A B Hu Hv =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (mul-real-ℕ A B))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-right-mul-ℝ⁰⁺ (nonnegative-real-ℕ B) Hu)
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ u) Hv)
          ( leq-eq-ℝ (distributive-magnitude-mul-ℂ u v))))

  leq-mul-magnitude-scaled-ℂ :
    (u v : ℂ lzero) (A B : ℕ) (F : ℝ⁰⁺ lzero) →
    leq-ℝ (magnitude-ℂ u) (real-ℕ A) →
    leq-ℝ (magnitude-ℂ v) (real-ℕ B *ℝ real-ℝ⁰⁺ F) →
    leq-ℝ (magnitude-ℂ (mul-ℂ u v)) (real-ℕ (A *ℕ B) *ℝ real-ℝ⁰⁺ F)
  leq-mul-magnitude-scaled-ℂ u v A B F Hu Hv =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( ( inv (associative-mul-ℝ (real-ℕ A) (real-ℕ B) (real-ℝ⁰⁺ F))) ∙
          ( ap-mul-ℝ (mul-real-ℕ A B) refl)))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-right-mul-ℝ⁰⁺
          ( mul-ℝ⁰⁺ (nonnegative-real-ℕ B) F)
          ( Hu))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ u) Hv)
          ( leq-eq-ℝ (distributive-magnitude-mul-ℂ u v))))

  leq-magnitude-power-ℂ₀ :
    (w : ℂ lzero) (K : ℕ) → leq-ℝ (magnitude-ℂ w) (real-ℕ K) →
    (n : ℕ) → leq-ℝ (magnitude-ℂ (power-ℂ₀ n w)) (real-ℕ (exp-ℕ K n))
  leq-magnitude-power-ℂ₀ w K H zero-ℕ =
    leq-eq-ℝ
      ( ( ap magnitude-ℂ eq-one-ℂ-commutative-ring-ℂ₀) ∙
        ( magnitude-one-ℂ))
  leq-magnitude-power-ℂ₀ w K H (succ-ℕ n) =
    transitive-leq-ℝ _ _ _
      ( leq-mul-magnitude-real-ℕ-ℂ (power-ℂ₀ n w) w (exp-ℕ K n) K
        ( leq-magnitude-power-ℂ₀ w K H n)
        ( H))
      ( leq-eq-ℝ
        ( ap magnitude-ℂ
          ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n w)))

  leq-magnitude-zero-scaled-ℂ :
    (F : ℝ⁰⁺ lzero) →
    leq-ℝ
      ( magnitude-ℂ (zero-Commutative-Ring commutative-ring-ℂ₀))
      ( real-ℕ zero-ℕ *ℝ real-ℝ⁰⁺ F)
  leq-magnitude-zero-scaled-ℂ F =
    transitive-leq-ℝ _ _ _
      ( leq-sim-ℝ' (left-zero-law-mul-ℝ (real-ℝ⁰⁺ F)))
      ( transitive-leq-ℝ _ _ _
        ( leq-sim-ℝ (sim-raise-ℝ' lzero zero-ℝ))
        ( leq-eq-ℝ (magnitude-zero-commutative-ring-ℂ lzero)))
```

## 簡約（整数の再帰）

```agda
unit-vector-approximate-reduction : ℕ → ℤ
unit-vector-approximate-reduction zero-ℕ = one-ℤ
unit-vector-approximate-reduction (succ-ℕ n) = zero-ℤ

shift-vector-approximate-reduction : (ℕ → ℤ) → ℕ → ℤ
shift-vector-approximate-reduction v zero-ℕ = zero-ℤ
shift-vector-approximate-reduction v (succ-ℕ n) = v n

module _
  (D : ℕ) (r : ℕ → ℤ)
  where

  step-approximate-reduction : (ℕ → ℤ) → ℕ → ℤ
  step-approximate-reduction v n =
    add-ℤ (shift-vector-approximate-reduction v n) (mul-ℤ (v D) (r n))

  reduce-power-approximate : ℕ → ℕ → ℤ
  reduce-power-approximate zero-ℕ = unit-vector-approximate-reduction
  reduce-power-approximate (succ-ℕ N) =
    step-approximate-reduction (reduce-power-approximate N)
```

### 誤差の係数

```agda
module _
  (D : ℕ) (r : ℕ → ℤ) (k P : ℕ)
  where

  bound-error-approximate-reduction : ℕ → ℕ
  bound-error-approximate-reduction zero-ℕ = zero-ℕ
  bound-error-approximate-reduction (succ-ℕ N) =
    ( succ-ℕ k *ℕ bound-error-approximate-reduction N) +ℕ
    ( abs-ℤ (reduce-power-approximate D r N D) *ℕ P)

  abstract
    leq-succ-bound-error-approximate-reduction :
      (N : ℕ) →
      leq-ℕ
        ( bound-error-approximate-reduction N)
        ( bound-error-approximate-reduction (succ-ℕ N))
    leq-succ-bound-error-approximate-reduction N =
      transitive-leq-ℕ
        ( bound-error-approximate-reduction N)
        ( succ-ℕ k *ℕ bound-error-approximate-reduction N)
        ( bound-error-approximate-reduction (succ-ℕ N))
        ( leq-add-ℕ
          ( succ-ℕ k *ℕ bound-error-approximate-reduction N)
          ( abs-ℤ (reduce-power-approximate D r N D) *ℕ P))
        ( leq-mul-ℕ' k (bound-error-approximate-reduction N))

    leq-bound-error-approximate-reduction :
      (N M : ℕ) → leq-ℕ N M →
      leq-ℕ
        ( bound-error-approximate-reduction N)
        ( bound-error-approximate-reduction M)
    leq-bound-error-approximate-reduction zero-ℕ M H =
      leq-zero-ℕ (bound-error-approximate-reduction M)
    leq-bound-error-approximate-reduction (succ-ℕ N) zero-ℕ ()
    leq-bound-error-approximate-reduction (succ-ℕ N) (succ-ℕ M) H
      with cases-leq-succ-ℕ {succ-ℕ N} {M} H
    ... | inl K =
      transitive-leq-ℕ
        ( bound-error-approximate-reduction (succ-ℕ N))
        ( bound-error-approximate-reduction M)
        ( bound-error-approximate-reduction (succ-ℕ M))
        ( leq-succ-bound-error-approximate-reduction M)
        ( leq-bound-error-approximate-reduction (succ-ℕ N) M K)
    ... | inr refl = refl-leq-ℕ (bound-error-approximate-reduction (succ-ℕ M))
```

## 冪の基底での値の性質

```agda
module _
  (z : ℂ lzero) (D : ℕ)
  where

  abstract
    add-ev-power-basis-approximate-ℂ :
      (v w : ℕ → ℤ) →
      ev-power-basis-ℂ z D (λ n → add-ℤ (v n) (w n)) ＝
      add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D v)
        ( ev-power-basis-ℂ z D w)
    add-ev-power-basis-approximate-ℂ v w =
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( ap (λ t → mul-ℂ t (power-ℂ₀ n z)) (add-complex-ℤ (v n) (w n))) ∙
          ( right-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀
            _ _ _))) ∙
      ( add-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) _ _)

    scalar-mul-ev-power-basis-approximate-ℂ :
      (a : ℤ) (v : ℕ → ℤ) →
      ev-power-basis-ℂ z D (λ n → mul-ℤ a (v n)) ＝
      mul-ℂ (complex-ℤ a) (ev-power-basis-ℂ z D v)
    scalar-mul-ev-power-basis-approximate-ℂ a v =
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( ap (λ t → mul-ℂ t (power-ℂ₀ n z)) (mul-complex-ℤ a (v n))) ∙
          ( associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _))) ∙
      ( inv
        ( left-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( complex-ℤ a)
          ( _)))

    ev-shift-vector-approximate-reduction-ℂ :
      (v : ℕ → ℤ) →
      ev-power-basis-ℂ z D (shift-vector-approximate-reduction v) ＝
      sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
        ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ (succ-ℕ n) z))
    ev-shift-vector-approximate-reduction-ℂ v =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D _) ∙
      ( ap
        ( λ t →
          add-Commutative-Ring commutative-ring-ℂ₀ t
            ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
              ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ (succ-ℕ n) z))))
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ z)) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

    ev-unit-vector-approximate-reduction-ℂ :
      ev-power-basis-ℂ z D unit-vector-approximate-reduction ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    ev-unit-vector-approximate-reduction-ℂ =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D _) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ z)) one-complex-ℤ) ∙
          ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))
        ( ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
            ( λ n →
              ( ap (λ t → mul-ℂ t (power-ℂ₀ (succ-ℕ n) z)) zero-complex-ℤ) ∙
              ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))) ∙
          ( sum-zero-ℕ-Commutative-Ring commutative-ring-ℂ₀ D))) ∙
      ( right-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)
```

## 欠損つきの関係のもとでの簡約の値

```agda
module _
  (z : ℂ lzero) (D : ℕ) (r : ℕ → ℤ) (Δ : ℂ lzero)
  (H :
    power-ℂ₀ (succ-ℕ D) z ＝
    add-Commutative-Ring commutative-ring-ℂ₀ (ev-power-basis-ℂ z D r) Δ)
  where

  error-approximate-reduction-ℂ : ℕ → ℂ lzero
  error-approximate-reduction-ℂ zero-ℕ =
    zero-Commutative-Ring commutative-ring-ℂ₀
  error-approximate-reduction-ℂ (succ-ℕ N) =
    add-Commutative-Ring commutative-ring-ℂ₀
      ( mul-ℂ z (error-approximate-reduction-ℂ N))
      ( mul-ℂ (complex-ℤ (reduce-power-approximate D r N D)) Δ)

  abstract
    ev-step-approximate-reduction-ℂ :
      (v : ℕ → ℤ) →
      mul-ℂ (ev-power-basis-ℂ z D v) z ＝
      add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D (step-approximate-reduction D r v))
        ( mul-ℂ (complex-ℤ (v D)) Δ)
    ev-step-approximate-reduction-ℂ v =
      ( right-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) _ z) ∙
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _) ∙
          ( ap
            ( mul-ℂ (complex-ℤ (v n)))
            ( inv (power-succ-Commutative-Ring commutative-ring-ℂ₀ n z))))) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( inv (ev-shift-vector-approximate-reduction-ℂ z D v))
        ( ( ap (mul-ℂ (complex-ℤ (v D))) H) ∙
          ( left-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀
            _ _ _) ∙
          ( ap
            ( λ t →
              add-Commutative-Ring commutative-ring-ℂ₀ t
                ( mul-ℂ (complex-ℤ (v D)) Δ))
            ( inv (scalar-mul-ev-power-basis-approximate-ℂ z D (v D) r))))) ∙
      ( inv (associative-add-Commutative-Ring commutative-ring-ℂ₀ _ _ _)) ∙
      ( ap
        ( λ t →
          add-Commutative-Ring commutative-ring-ℂ₀ t
            ( mul-ℂ (complex-ℤ (v D)) Δ))
        ( inv
          ( add-ev-power-basis-approximate-ℂ z D
            ( shift-vector-approximate-reduction v)
            ( λ n → mul-ℤ (v D) (r n)))))

    ev-approximate-reduce-power-ℂ :
      (N : ℕ) →
      power-ℂ₀ N z ＝
      add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D (reduce-power-approximate D r N))
        ( error-approximate-reduction-ℂ N)
    ev-approximate-reduce-power-ℂ zero-ℕ =
      ( inv (ev-unit-vector-approximate-reduction-ℂ z D)) ∙
      ( inv (right-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _))
    ev-approximate-reduce-power-ℂ (succ-ℕ N) =
      ( power-succ-Commutative-Ring commutative-ring-ℂ₀ N z) ∙
      ( ap (λ t → mul-ℂ t z) (ev-approximate-reduce-power-ℂ N)) ∙
      ( right-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀ _ _ z) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-step-approximate-reduction-ℂ (reduce-power-approximate D r N))
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀ _ z)) ∙
      ( associative-add-Commutative-Ring commutative-ring-ℂ₀ _ _ _) ∙
      ( ap
        ( add-Commutative-Ring commutative-ring-ℂ₀
          ( ev-power-basis-ℂ z D (reduce-power-approximate D r (succ-ℕ N))))
        ( commutative-add-Commutative-Ring commutative-ring-ℂ₀ _ _))

    diff-ev-approximate-reduce-power-ℂ :
      (N : ℕ) →
      add-ℂ
        ( power-ℂ₀ N z)
        ( neg-ℂ (ev-power-basis-ℂ z D (reduce-power-approximate D r N))) ＝
      error-approximate-reduction-ℂ N
    diff-ev-approximate-reduce-power-ℂ N =
      ( ap
        ( λ t →
          add-ℂ t
            ( neg-ℂ (ev-power-basis-ℂ z D (reduce-power-approximate D r N))))
        ( ( ev-approximate-reduce-power-ℂ N) ∙
          ( commutative-add-Commutative-Ring commutative-ring-ℂ₀ _ _))) ∙
      ( is-retraction-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D (reduce-power-approximate D r N))
        ( error-approximate-reduction-ℂ N))
```

### 誤差の評価

$\lvert z\rvert \le k+1$，$\lvert\Delta\rvert \le P F$ なら $\lvert\mathrm{err}_N\rvert \le C_N F$．

```agda
  module _
    (k P : ℕ) (F : ℝ⁰⁺ lzero)
    (Hz : leq-ℝ (magnitude-ℂ z) (real-ℕ (succ-ℕ k)))
    (HΔ : leq-ℝ (magnitude-ℂ Δ) (real-ℕ P *ℝ real-ℝ⁰⁺ F))
    where

    abstract
      leq-error-approximate-reduction-ℂ :
        (N : ℕ) →
        leq-ℝ
          ( magnitude-ℂ (error-approximate-reduction-ℂ N))
          ( real-ℕ (bound-error-approximate-reduction D r k P N) *ℝ
            real-ℝ⁰⁺ F)
      leq-error-approximate-reduction-ℂ zero-ℕ = leq-magnitude-zero-scaled-ℂ F
      leq-error-approximate-reduction-ℂ (succ-ℕ N) =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ( inv (right-distributive-mul-add-ℝ _ _ (real-ℝ⁰⁺ F))) ∙
              ( ap-mul-ℝ (add-real-ℕ _ _) refl)))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-add-ℝ
              ( leq-mul-magnitude-scaled-ℂ z
                ( error-approximate-reduction-ℂ N)
                ( succ-ℕ k)
                ( bound-error-approximate-reduction D r k P N)
                ( F)
                ( Hz)
                ( leq-error-approximate-reduction-ℂ N))
              ( leq-mul-magnitude-scaled-ℂ
                ( complex-ℤ (reduce-power-approximate D r N D))
                ( Δ)
                ( abs-ℤ (reduce-power-approximate D r N D))
                ( P)
                ( F)
                ( leq-magnitude-complex-ℤ (reduce-power-approximate D r N D))
                ( HΔ)))
            ( triangle-inequality-magnitude-ℂ _ _))
```

## 一つの数の近似座標系

```agda
    generator-approximate-single-coordinate-system-ℂ :
      Fin (succ-ℕ D) → ℂ lzero
    generator-approximate-single-coordinate-system-ℂ l =
      power-ℂ₀ (nat-Fin (succ-ℕ D) l) z

    abstract
      linear-combination-approximate-single-coordinate-system-ℂ :
        (v : ℕ → ℤ) →
        linear-combination-ℂ (succ-ℕ D)
          ( generator-approximate-single-coordinate-system-ℂ)
          ( v ∘ nat-Fin (succ-ℕ D)) ＝
        ev-power-basis-ℂ z D v
      linear-combination-approximate-single-coordinate-system-ℂ v =
        eq-sum-fin-sequence-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
          ( succ-ℕ D)
          ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ n z))

      leq-structure-constant-approximate-single-coordinate-system-ℂ :
        (j l : Fin (succ-ℕ D)) →
        leq-ℝ
          ( magnitude-ℂ
            ( add-ℂ
              ( mul-ℂ
                ( generator-approximate-single-coordinate-system-ℂ j)
                ( generator-approximate-single-coordinate-system-ℂ l))
              ( neg-ℂ
                ( linear-combination-ℂ (succ-ℕ D)
                  ( generator-approximate-single-coordinate-system-ℂ)
                  ( λ m →
                    reduce-power-approximate D r
                      ( nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l)
                      ( nat-Fin (succ-ℕ D) m))))))
          ( real-ℕ (bound-error-approximate-reduction D r k P (D +ℕ D)) *ℝ
            real-ℝ⁰⁺ F)
      leq-structure-constant-approximate-single-coordinate-system-ℂ j l =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-right-mul-ℝ⁰⁺ F
            ( preserves-leq-real-ℕ
              { bound-error-approximate-reduction D r k P S}
              { bound-error-approximate-reduction D r k P (D +ℕ D)}
              ( leq-bound-error-approximate-reduction D r k P S (D +ℕ D)
                ( preserves-leq-add-ℕ
                  { nat-Fin (succ-ℕ D) j} {D} {nat-Fin (succ-ℕ D) l} {D}
                  ( upper-bound-nat-Fin D j)
                  ( upper-bound-nat-Fin D l)))))
          ( transitive-leq-ℝ _ _ _
            ( leq-error-approximate-reduction-ℂ S)
            ( leq-eq-ℝ
              ( ap magnitude-ℂ
                ( ( ap-add-ℂ
                    ( inv
                      ( distributive-power-add-Commutative-Ring
                        commutative-ring-ℂ₀
                        ( nat-Fin (succ-ℕ D) j)
                        ( nat-Fin (succ-ℕ D) l)))
                    ( ap neg-ℂ
                      ( linear-combination-approximate-single-coordinate-system-ℂ
                        ( reduce-power-approximate D r S)))) ∙
                  ( diff-ev-approximate-reduce-power-ℂ S)))))
        where
        S : ℕ
        S = nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l

      leq-generator-approximate-single-coordinate-system-ℂ :
        (l : Fin (succ-ℕ D)) →
        leq-ℝ
          ( magnitude-ℂ (generator-approximate-single-coordinate-system-ℂ l))
          ( real-ℕ (exp-ℕ (succ-ℕ k) D))
      leq-generator-approximate-single-coordinate-system-ℂ l =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-real-ℕ
            { exp-ℕ (succ-ℕ k) (nat-Fin (succ-ℕ D) l)}
            { exp-ℕ (succ-ℕ k) D}
            ( preserves-leq-exp-exponent-approximate-ℕ
              ( nat-Fin (succ-ℕ D) l)
              ( D)
              ( upper-bound-nat-Fin D l)))
          ( leq-magnitude-power-ℂ₀ z (succ-ℕ k) Hz (nat-Fin (succ-ℕ D) l))
        where
        preserves-leq-exp-exponent-approximate-ℕ :
          (a b : ℕ) → leq-ℕ a b → leq-ℕ (exp-ℕ (succ-ℕ k) a) (exp-ℕ (succ-ℕ k) b)
        preserves-leq-exp-exponent-approximate-ℕ zero-ℕ zero-ℕ K = refl-leq-ℕ 1
        preserves-leq-exp-exponent-approximate-ℕ zero-ℕ (succ-ℕ b) K =
          transitive-leq-ℕ 1
            ( exp-ℕ (succ-ℕ k) b)
            ( exp-ℕ (succ-ℕ k) (succ-ℕ b))
            ( leq-mul-ℕ k (exp-ℕ (succ-ℕ k) b))
            ( preserves-leq-exp-exponent-approximate-ℕ zero-ℕ b star)
        preserves-leq-exp-exponent-approximate-ℕ (succ-ℕ a) zero-ℕ ()
        preserves-leq-exp-exponent-approximate-ℕ (succ-ℕ a) (succ-ℕ b) K
          with cases-leq-succ-ℕ {succ-ℕ a} {b} K
        ... | inl K' =
          transitive-leq-ℕ
            ( exp-ℕ (succ-ℕ k) (succ-ℕ a))
            ( exp-ℕ (succ-ℕ k) b)
            ( exp-ℕ (succ-ℕ k) (succ-ℕ b))
            ( leq-mul-ℕ k (exp-ℕ (succ-ℕ k) b))
            ( preserves-leq-exp-exponent-approximate-ℕ (succ-ℕ a) b K')
        ... | inr refl = refl-leq-ℕ (exp-ℕ (succ-ℕ k) (succ-ℕ b))

    approximate-single-coordinate-system-reduction-ℂ :
      (x : ℂ lzero) (c : ℕ) → leq-ℕ 1 c → (w : ℕ → ℤ) →
      mul-ℂ (complex-ℕ c) x ＝ ev-power-basis-ℂ z D w →
      approximate-coordinate-system-ℂ 1 (λ _ → x)
        ( real-ℕ (bound-error-approximate-reduction D r k P (D +ℕ D)) *ℝ
          real-ℝ⁰⁺ F)
    approximate-single-coordinate-system-reduction-ℂ x c Pc w E =
      make-approximate-coordinate-system-ℂ
        ( make-coordinate-data
          ( succ-ℕ D)
          ( λ j l m →
            reduce-power-approximate D r
              ( nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l)
              ( nat-Fin (succ-ℕ D) m))
          ( reduce-power-approximate D r zero-ℕ ∘ nat-Fin (succ-ℕ D))
          ( λ _ → c)
          ( λ _ → Pc)
          ( λ _ → w ∘ nat-Fin (succ-ℕ D)))
        ( generator-approximate-single-coordinate-system-ℂ)
        ( leq-structure-constant-approximate-single-coordinate-system-ℂ)
        ( ( linear-combination-approximate-single-coordinate-system-ℂ
            ( reduce-power-approximate D r zero-ℕ)) ∙
          ( ev-unit-vector-approximate-reduction-ℂ z D) ∙
          ( eq-one-ℂ-commutative-ring-ℂ₀))
        ( λ _ →
          E ∙ inv (linear-combination-approximate-single-coordinate-system-ℂ w))
        ( exp-ℕ (succ-ℕ k) D)
        ( leq-generator-approximate-single-coordinate-system-ℂ)
```

## 参考文献

- `GelfondSchneider.Gelfond.Coordinates.Reduction`（段階 A，このプロジェクト）— 簡約 $R_N$ の式と，
  `add-ev-power-basis-ℂ`・`ev-shift-vector-reduction-ℂ`・`ev-step-reduction-ℂ`・`ev-unit-vector-reduction-ℂ`・
  `single-coordinate-system-ℂ` の証明を写し，関係の等式の代わりに欠損 $\Delta$ を残した．
- 漸化式 $\mathrm{err}_{N+1} = z\,\mathrm{err}_N + R_N(D)\Delta$ は自前の構成で，特定の文献には依っていない（STRUCTURE.md §5）．
  誤差の係数は閉じた式 $N((\lvert a\rvert\Lambda+1)(1+\lVert r\rVert_1))^N\cdots$ の代わりに，
  漸化式 $C_{N+1} = K C_N + \lvert R_N(D)\rvert P$ のまま取った（このファイルでの自前の選択）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `complex-numbers/magnitude-complex-numbers`（`distributive-magnitude-mul-ℂ`，`magnitude-one-ℂ`），
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-left-mul-ℝ⁰⁺`，`preserves-leq-right-mul-ℝ⁰⁺`），
  `elementary-number-theory/inequality-natural-numbers`（`cases-leq-succ-ℕ`，`leq-mul-ℕ'`）．
