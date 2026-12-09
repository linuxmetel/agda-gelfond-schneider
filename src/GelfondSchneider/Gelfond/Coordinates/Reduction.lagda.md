# モニックな関係による冪の簡約と，一つの数の座標系

$z \in \mathbb{C}$ が整数係数のモニックな関係

$$
z^{D+1} = \sum_{n < D+1} r_n z^n \qquad (r_n \in \mathbb{Z})
$$

を満たすとする．このとき，すべての $N$ について $z^N = \sum_{n < D+1} R_N(n) z^n$ となる
整数ベクトル $R_N$ を，$N$ についての再帰で作る（`reduce-power-ℂ`）．

- $R_0 = (1, 0, \dots, 0)$
- $R_{N+1} = \mathrm{step}(R_N)$：$z \cdot \sum_n v_n z^n = \sum_{n<D} v_n z^{n+1} + v_D z^{D+1}$ に関係を代入して
  $\mathrm{step}(v)_n = v_{n-1} + v_D r_n$（$v_{-1} = 0$）．

これを使い，$1, z, \dots, z^D$ を生成元とする座標系を作る（`single-coordinate-system-ℂ`）．
構造定数は $s_{jlm} = R_{j+l}(m)$，$1$ の座標は $R_0$．

```agda
module GelfondSchneider.Gelfond.Coordinates.Reduction where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Gelfond.Coordinates.Basics
```

</details>

## 冪の基底での値

```agda
ev-power-basis-ℂ : (z : ℂ lzero) (D : ℕ) → (ℕ → ℤ) → ℂ lzero
ev-power-basis-ℂ z D v =
  sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
    ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ n z))
```

## 簡約

```agda
module _
  (z : ℂ lzero) (D : ℕ) (r : ℕ → ℤ)
  (H : power-ℂ₀ (succ-ℕ D) z ＝ ev-power-basis-ℂ z D r)
  where

  shift-vector-reduction-ℂ : (ℕ → ℤ) → ℕ → ℤ
  shift-vector-reduction-ℂ v zero-ℕ = zero-ℤ
  shift-vector-reduction-ℂ v (succ-ℕ n) = v n

  step-reduction-ℂ : (ℕ → ℤ) → ℕ → ℤ
  step-reduction-ℂ v n =
    add-ℤ (shift-vector-reduction-ℂ v n) (mul-ℤ (v D) (r n))

  unit-vector-reduction-ℂ : ℕ → ℤ
  unit-vector-reduction-ℂ zero-ℕ = one-ℤ
  unit-vector-reduction-ℂ (succ-ℕ n) = zero-ℤ

  reduce-power-ℂ : ℕ → ℕ → ℤ
  reduce-power-ℂ zero-ℕ = unit-vector-reduction-ℂ
  reduce-power-ℂ (succ-ℕ N) = step-reduction-ℂ (reduce-power-ℂ N)

  abstract
    add-ev-power-basis-ℂ :
      (v w : ℕ → ℤ) →
      ev-power-basis-ℂ z D (λ n → add-ℤ (v n) (w n)) ＝
      add-Commutative-Ring commutative-ring-ℂ₀
        ( ev-power-basis-ℂ z D v)
        ( ev-power-basis-ℂ z D w)
    add-ev-power-basis-ℂ v w =
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( ap (λ t → mul-ℂ t (power-ℂ₀ n z)) (add-complex-ℤ (v n) (w n))) ∙
          ( right-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀
            _ _ _))) ∙
      ( add-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) _ _)

    ev-shift-vector-reduction-ℂ :
      (v : ℕ → ℤ) →
      ev-power-basis-ℂ z D (shift-vector-reduction-ℂ v) ＝
      sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
        ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ (succ-ℕ n) z))
    ev-shift-vector-reduction-ℂ v =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D _) ∙
      ( ap
        ( λ t →
          add-Commutative-Ring commutative-ring-ℂ₀ t
            ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
              ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ (succ-ℕ n) z))))
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ z)) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

    ev-tail-reduction-ℂ :
      (v : ℕ → ℤ) →
      ev-power-basis-ℂ z D (λ n → mul-ℤ (v D) (r n)) ＝
      mul-ℂ (complex-ℤ (v D)) (power-ℂ₀ (succ-ℕ D) z)
    ev-tail-reduction-ℂ v =
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( ap (λ t → mul-ℂ t (power-ℂ₀ n z)) (mul-complex-ℤ (v D) (r n))) ∙
          ( associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _))) ∙
      ( inv
        ( left-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( complex-ℤ (v D))
          ( _))) ∙
      ( ap (mul-ℂ (complex-ℤ (v D))) (inv H))

    ev-step-reduction-ℂ :
      (v : ℕ → ℤ) →
      mul-ℂ (ev-power-basis-ℂ z D v) z ＝
      ev-power-basis-ℂ z D (step-reduction-ℂ v)
    ev-step-reduction-ℂ v =
      ( right-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) _ z) ∙
      ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n →
          ( associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _) ∙
          ( ap
            ( mul-ℂ (complex-ℤ (v n)))
            ( inv (power-succ-Commutative-Ring commutative-ring-ℂ₀ n z))))) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( inv (ev-shift-vector-reduction-ℂ v))
        ( inv (ev-tail-reduction-ℂ v))) ∙
      ( inv
        ( add-ev-power-basis-ℂ
          ( shift-vector-reduction-ℂ v)
          ( λ n → mul-ℤ (v D) (r n))))

    ev-unit-vector-reduction-ℂ :
      ev-power-basis-ℂ z D unit-vector-reduction-ℂ ＝
      one-Commutative-Ring commutative-ring-ℂ₀
    ev-unit-vector-reduction-ℂ =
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

    ev-reduce-power-ℂ :
      (N : ℕ) → power-ℂ₀ N z ＝ ev-power-basis-ℂ z D (reduce-power-ℂ N)
    ev-reduce-power-ℂ zero-ℕ = inv ev-unit-vector-reduction-ℂ
    ev-reduce-power-ℂ (succ-ℕ N) =
      ( power-succ-Commutative-Ring commutative-ring-ℂ₀ N z) ∙
      ( ap (λ t → mul-ℂ t z) (ev-reduce-power-ℂ N)) ∙
      ( ev-step-reduction-ℂ (reduce-power-ℂ N))
```

## 一つの数の座標系

```agda
  generator-single-coordinate-system-ℂ : Fin (succ-ℕ D) → ℂ lzero
  generator-single-coordinate-system-ℂ l = power-ℂ₀ (nat-Fin (succ-ℕ D) l) z

  abstract
    linear-combination-single-coordinate-system-ℂ :
      (v : ℕ → ℤ) →
      linear-combination-ℂ (succ-ℕ D) generator-single-coordinate-system-ℂ
        ( v ∘ nat-Fin (succ-ℕ D)) ＝
      ev-power-basis-ℂ z D v
    linear-combination-single-coordinate-system-ℂ v =
      eq-sum-fin-sequence-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
        ( succ-ℕ D)
        ( λ n → mul-ℂ (complex-ℤ (v n)) (power-ℂ₀ n z))

  single-coordinate-system-ℂ :
    (x : ℂ lzero) (c : ℕ) → leq-ℕ 1 c → (w : ℕ → ℤ) →
    mul-ℂ (complex-ℕ c) x ＝ ev-power-basis-ℂ z D w →
    coordinate-system-ℂ 1 (λ _ → x)
  single-coordinate-system-ℂ x c P w E =
    make-coordinate-system-ℂ
      ( succ-ℕ D)
      ( generator-single-coordinate-system-ℂ)
      ( λ j l m →
        reduce-power-ℂ
          ( nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l)
          ( nat-Fin (succ-ℕ D) m))
      ( λ j l →
        ( inv
          ( distributive-power-add-Commutative-Ring commutative-ring-ℂ₀
            ( nat-Fin (succ-ℕ D) j)
            ( nat-Fin (succ-ℕ D) l))) ∙
        ( ev-reduce-power-ℂ (nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l)) ∙
        ( inv
          ( linear-combination-single-coordinate-system-ℂ
            ( reduce-power-ℂ
              ( nat-Fin (succ-ℕ D) j +ℕ nat-Fin (succ-ℕ D) l)))))
      ( reduce-power-ℂ zero-ℕ ∘ nat-Fin (succ-ℕ D))
      ( ( linear-combination-single-coordinate-system-ℂ (reduce-power-ℂ zero-ℕ)) ∙
        ( ev-unit-vector-reduction-ℂ) ∙
        ( eq-one-ℂ-commutative-ring-ℂ₀))
      ( λ _ → c)
      ( λ _ → P)
      ( λ _ → w ∘ nat-Fin (succ-ℕ D))
      ( λ _ → E ∙ inv (linear-combination-single-coordinate-system-ℂ w))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（モニックな多項式で冪を割った余りを，$z$ を掛ける操作の繰り返しで求める標準的な方法）．
