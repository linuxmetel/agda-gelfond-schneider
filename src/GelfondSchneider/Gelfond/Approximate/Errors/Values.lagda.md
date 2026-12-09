# 値の誤差：近似座標系の値の算術

`Gelfond.Approximate.Errors` の補助モジュール．誤差 $\eta$ の近似座標系 $\mathcal A$
（`approximate-coordinate-system-ℂ`，`Gelfond/Approximate/Definitions`）の値 $\mathrm{ev}$ について：

| 名前 | 内容 |
|---|---|
| `ev-add-vector-approximate-coordinate-system-ℂ` など | 和・整数倍・有限和・線形結合とは厳密に両立する（段階 A の `Gelfond/CoordinateArithmetic` の証明をそのまま移した） |
| `ev-unit-approximate-coordinate-system-ℂ`，`ev-numerator-approximate-coordinate-system-ℂ` | $\mathrm{ev}(u) = 1$，$\mathrm{ev}(g_i) = c_ix_i$ |
| `leq-magnitude-ev-approximate-coordinate-system-ℂ` | $\lvert\mathrm{ev}(v)\rvert \le G\lVert v\rVert_1$ |
| `leq-error-mul-vector-approximate-coordinate-system-ℂ` | $\lvert\mathrm{ev}(vw) - \mathrm{ev}(v)\mathrm{ev}(w)\rvert \le \lVert v\rVert_1\lVert w\rVert_1\eta$ |
| `leq-error-power-vector-approximate-coordinate-system-ℂ` | $\lvert\mathrm{ev}(v^n) - \mathrm{ev}(v)^n\rvert \le nY_a^n\eta$ |
| `leq-l1-norm-add-vector-coordinate-data`，`l1-norm-scalar-mul-vector-coordinate-data` | ℓ¹ ノルムの劣加法性と整数倍 |

```agda
module GelfondSchneider.Gelfond.Approximate.Errors.Values where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using (leq-l1-norm-power-vector-coordinate-data)
open import GelfondSchneider.Sums
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using
    ( add-complex-ℤ ;
      mul-complex-ℤ ;
      zero-complex-ℤ ;
      eq-one-commutative-ring-ℂ₀ ;
      mul-complex-ℕ ;
      right-distributive-mul-sum-fin-sequence-ℕ ;
      interchange-add-sum-fin-sequence-ℕ)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using
    ( preserves-leq-sum-fin-sequence-ℕ ;
      left-distributive-mul-sum-fin-sequence-ℕ)
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using (leq-magnitude-complex-ℤ)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
  using (mul-real-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Errors.Real
open import GelfondSchneider.Gelfond.Approximate.Errors.Arithmetic
```

</details>

## 整数倍の差

```agda
module _
  (η : ℝ lzero)
  where

  abstract
    leq-magnitude-diff-left-mul-complex-ℤ :
      (m : ℤ) (z w : ℂ lzero) →
      leq-ℝ (magnitude-ℂ (diff-ℂ₀ z w)) η →
      leq-ℝ
        ( magnitude-ℂ
          ( diff-ℂ₀ (mul-ℂ (complex-ℤ m) z) (mul-ℂ (complex-ℤ m) w)))
        ( real-ℕ (abs-ℤ m) *ℝ η)
    leq-magnitude-diff-left-mul-complex-ℤ m z w H =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ (abs-ℤ m)) H)
          ( preserves-leq-right-mul-ℝ⁰⁺
            ( nonnegative-magnitude-ℂ (diff-ℂ₀ z w))
            ( leq-magnitude-complex-ℤ m)))
        ( leq-eq-ℝ
          ( ( ap magnitude-ℂ
              ( inv
                ( left-distributive-mul-right-subtraction-Commutative-Ring
                  ( commutative-ring-ℂ₀)
                  ( complex-ℤ m)
                  ( z)
                  ( w)))) ∙
            ( distributive-magnitude-mul-ℂ (complex-ℤ m) (diff-ℂ₀ z w))))
```

## ℓ¹ ノルム

```agda
module _
  {k : ℕ} (𝒟 : coordinate-data k)
  where

  abstract
    leq-l1-norm-add-vector-coordinate-data :
      (v w : vector-coordinate-data 𝒟) →
      leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (add-vector-coordinate-data 𝒟 v w))
        ( l1-norm-vector-coordinate-data 𝒟 v +ℕ
          l1-norm-vector-coordinate-data 𝒟 w)
    leq-l1-norm-add-vector-coordinate-data v w =
      concatenate-leq-eq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (add-vector-coordinate-data 𝒟 v w))
        ( preserves-leq-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( λ l → abs-ℤ (v l +ℤ w l))
          ( λ l → abs-ℤ (v l) +ℕ abs-ℤ (w l))
          ( λ l → subadditive-abs-ℤ (v l) (w l)))
        ( inv
          ( interchange-add-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( λ l → abs-ℤ (v l))
            ( λ l → abs-ℤ (w l))))

    l1-norm-scalar-mul-vector-coordinate-data :
      (n : ℤ) (v : vector-coordinate-data 𝒟) →
      l1-norm-vector-coordinate-data 𝒟 (scalar-mul-vector-coordinate-data 𝒟 n v) ＝
      abs-ℤ n *ℕ l1-norm-vector-coordinate-data 𝒟 v
    l1-norm-scalar-mul-vector-coordinate-data n v =
      ( htpy-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
        ( λ l → multiplicative-abs-ℤ n (v l))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( abs-ℤ n)
          ( λ l → abs-ℤ (v l))))

    eq-l1-norm-double-sum-coordinate-data :
      (v w : vector-coordinate-data 𝒟) →
      sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
        ( λ j →
          sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( λ l → abs-ℤ (v j *ℤ w l))) ＝
      l1-norm-vector-coordinate-data 𝒟 v *ℕ l1-norm-vector-coordinate-data 𝒟 w
    eq-l1-norm-double-sum-coordinate-data v w =
      ( htpy-sum-fin-sequence-ℕ d
        ( λ j →
          ( htpy-sum-fin-sequence-ℕ d (λ l → multiplicative-abs-ℤ (v j) (w l))) ∙
          ( inv
            ( left-distributive-mul-sum-fin-sequence-ℕ d
              ( abs-ℤ (v j))
              ( λ l → abs-ℤ (w l)))))) ∙
      ( inv
        ( right-distributive-mul-sum-fin-sequence-ℕ d
          ( λ j → abs-ℤ (v j))
          ( l1-norm-vector-coordinate-data 𝒟 w)))
      where
      d : ℕ
      d = dim-coordinate-data 𝒟
```

## 値の線形性（厳密）

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} {η : ℝ lzero}
  (𝒜 : approximate-coordinate-system-ℂ k x η)
  where

  private
    𝒟 : coordinate-data k
    𝒟 = data-approximate-coordinate-system-ℂ 𝒜

    d : ℕ
    d = dim-approximate-coordinate-system-ℂ 𝒜

    e : Fin d → ℂ lzero
    e = generator-approximate-coordinate-system-ℂ 𝒜

    ev : vector-coordinate-data 𝒟 → ℂ lzero
    ev = ev-approximate-coordinate-system-ℂ 𝒜

  abstract
    ev-unit-approximate-coordinate-system-ℂ :
      ev (unit-coordinate-data 𝒟) ＝ one-ℂ
    ev-unit-approximate-coordinate-system-ℂ =
      eq-unit-approximate-coordinate-system-ℂ 𝒜

    ev-numerator-approximate-coordinate-system-ℂ :
      (i : Fin k) →
      ev (numerator-coordinate-data 𝒟 i) ＝
      mul-ℂ (complex-ℕ (denominator-coordinate-data 𝒟 i)) (x i)
    ev-numerator-approximate-coordinate-system-ℂ i =
      inv (eq-numerator-approximate-coordinate-system-ℂ 𝒜 i)

    ev-add-vector-approximate-coordinate-system-ℂ :
      (v w : vector-coordinate-data 𝒟) →
      ev (add-vector-coordinate-data 𝒟 v w) ＝ add-ℂ (ev v) (ev w)
    ev-add-vector-approximate-coordinate-system-ℂ v w =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ l →
          ( ap (λ z → mul-ℂ z (e l)) (add-complex-ℤ (v l) (w l))) ∙
          ( right-distributive-mul-add-ℂ
            ( complex-ℤ (v l))
            ( complex-ℤ (w l))
            ( e l)))) ∙
      ( inv
        ( interchange-add-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (e l))
          ( λ l → mul-ℂ (complex-ℤ (w l)) (e l))))

    ev-scalar-mul-vector-approximate-coordinate-system-ℂ :
      (n : ℤ) (v : vector-coordinate-data 𝒟) →
      ev (scalar-mul-vector-coordinate-data 𝒟 n v) ＝
      mul-ℂ (complex-ℤ n) (ev v)
    ev-scalar-mul-vector-approximate-coordinate-system-ℂ n v =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ l →
          ( ap (λ z → mul-ℂ z (e l)) (mul-complex-ℤ n (v l))) ∙
          ( associative-mul-ℂ (complex-ℤ n) (complex-ℤ (v l)) (e l)))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d)
          ( complex-ℤ n)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (e l))))

    ev-sum-vector-approximate-coordinate-system-ℂ :
      (n : ℕ) (f : Fin n → vector-coordinate-data 𝒟) →
      ev (λ l → sum-ℤ n (λ j → f j l)) ＝ sum-ℂ₀ n (λ j → ev (f j))
    ev-sum-vector-approximate-coordinate-system-ℂ n f =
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

    ev-linear-combination-vector-approximate-coordinate-system-ℂ :
      (n : ℕ) (p : Fin n → ℤ) (v : Fin n → vector-coordinate-data 𝒟) →
      ev (λ l → sum-ℤ n (λ j → mul-ℤ (p j) (v j l))) ＝
      sum-ℂ₀ n (λ j → mul-ℂ (complex-ℤ (p j)) (ev (v j)))
    ev-linear-combination-vector-approximate-coordinate-system-ℂ n p v =
      ( ev-sum-vector-approximate-coordinate-system-ℂ n
        ( λ j → scalar-mul-vector-coordinate-data 𝒟 (p j) (v j))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
        ( λ j → ev-scalar-mul-vector-approximate-coordinate-system-ℂ (p j) (v j)))
```

## 値の大きさ

$\lvert\mathrm{ev}(v)\rvert \le \sum_l \lvert v_l\rvert\,G$．

```agda
  abstract
    leq-magnitude-ev-approximate-coordinate-system-ℂ :
      (v : vector-coordinate-data 𝒟) →
      leq-ℝ
        ( magnitude-ℂ (ev v))
        ( real-ℕ
          ( generator-bound-approximate-coordinate-system-ℂ 𝒜 *ℕ
            l1-norm-vector-coordinate-data 𝒟 v))
    leq-magnitude-ev-approximate-coordinate-system-ℂ v =
      transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ
          ( ( mul-real-ℕ (l1-norm-vector-coordinate-data 𝒟 v) G) ∙
            ( ap real-ℕ (commutative-mul-ℕ (l1-norm-vector-coordinate-data 𝒟 v) G))))
        ( leq-magnitude-sum-ℂ₀ (real-ℕ G)
          ( is-nonnegative-real-ℝ⁰⁺ (nonnegative-real-ℕ G))
          ( d)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (e l))
          ( λ l → abs-ℤ (v l))
          ( λ l →
            transitive-leq-ℝ _ _ _
              ( transitive-leq-ℝ _ _ _
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-real-ℕ (abs-ℤ (v l)))
                  ( leq-generator-bound-approximate-coordinate-system-ℂ 𝒜 l))
                ( preserves-leq-right-mul-ℝ⁰⁺
                  ( nonnegative-magnitude-ℂ (e l))
                  ( leq-magnitude-complex-ℤ (v l))))
              ( leq-eq-ℝ (distributive-magnitude-mul-ℂ (complex-ℤ (v l)) (e l)))))
      where
      G : ℕ
      G = generator-bound-approximate-coordinate-system-ℂ 𝒜
```

## 積の誤差

$\mathrm{ev}(vw) = \sum_j\sum_l v_jw_l\,\mathrm{ev}(s_{jl\cdot})$，$\mathrm{ev}(v)\mathrm{ev}(w) = \sum_j\sum_l v_jw_l\,e_je_l$ で，
各項の差は $\lvert v_jw_l\rvert\eta$ 以下．

```agda
  abstract
    eq-ev-mul-vector-approximate-coordinate-system-ℂ :
      (v w : vector-coordinate-data 𝒟) →
      ev (mul-vector-coordinate-data 𝒟 v w) ＝
      sum-ℂ₀ d
        ( λ j →
          sum-ℂ₀ d
            ( λ l →
              mul-ℂ
                ( complex-ℤ (v j *ℤ w l))
                ( linear-combination-ℂ d e
                  ( structure-constant-coordinate-data 𝒟 j l))))
    eq-ev-mul-vector-approximate-coordinate-system-ℂ v w =
      ( ev-sum-vector-approximate-coordinate-system-ℂ d
        ( λ j m →
          sum-ℤ d
            ( λ l →
              mul-ℤ
                ( mul-ℤ (v j) (w l))
                ( structure-constant-coordinate-data 𝒟 j l m)))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ j →
          ev-linear-combination-vector-approximate-coordinate-system-ℂ d
            ( λ l → mul-ℤ (v j) (w l))
            ( structure-constant-coordinate-data 𝒟 j)))

    eq-mul-ev-approximate-coordinate-system-ℂ :
      (v w : vector-coordinate-data 𝒟) →
      mul-ℂ (ev v) (ev w) ＝
      sum-ℂ₀ d
        ( λ j →
          sum-ℂ₀ d
            ( λ l → mul-ℂ (complex-ℤ (v j *ℤ w l)) (mul-ℂ (e j) (e l))))
    eq-mul-ev-approximate-coordinate-system-ℂ v w =
      ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring
        ( commutative-ring-ℂ₀)
        ( d)
        ( λ j → mul-ℂ (complex-ℤ (v j)) (e j))
        ( ev w)) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ j →
          ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
            ( commutative-ring-ℂ₀)
            ( d)
            ( mul-ℂ (complex-ℤ (v j)) (e j))
            ( λ l → mul-ℂ (complex-ℤ (w l)) (e l))) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
            ( λ l →
              ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
                ( complex-ℤ (v j))
                ( e j)
                ( complex-ℤ (w l))
                ( e l)) ∙
              ( ap
                ( λ z → mul-ℂ z (mul-ℂ (e j) (e l)))
                ( inv (mul-complex-ℤ (v j) (w l))))))))

  module _
    (Hη : leq-ℝ zero-ℝ η)
    where

    abstract
      leq-error-mul-vector-approximate-coordinate-system-ℂ :
        (v w : vector-coordinate-data 𝒟) →
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀ (ev (mul-vector-coordinate-data 𝒟 v w)) (mul-ℂ (ev v) (ev w))))
          ( real-ℕ
            ( l1-norm-vector-coordinate-data 𝒟 v *ℕ
              l1-norm-vector-coordinate-data 𝒟 w) *ℝ
            ( η))
      leq-error-mul-vector-approximate-coordinate-system-ℂ v w =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ap
              ( λ n → real-ℕ n *ℝ η)
              ( eq-l1-norm-double-sum-coordinate-data 𝒟 v w)))
          ( transitive-leq-ℝ _ _ _
            ( leq-magnitude-diff-sum-ℂ₀ η Hη d
              ( λ j → sum-ℂ₀ d (λ l → mul-ℂ (c j l) (A j l)))
              ( λ j → sum-ℂ₀ d (λ l → mul-ℂ (c j l) (B j l)))
              ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (v j *ℤ w l)))
              ( λ j →
                leq-magnitude-diff-sum-ℂ₀ η Hη d
                  ( λ l → mul-ℂ (c j l) (A j l))
                  ( λ l → mul-ℂ (c j l) (B j l))
                  ( λ l → abs-ℤ (v j *ℤ w l))
                  ( λ l →
                    leq-magnitude-diff-left-mul-complex-ℤ η (v j *ℤ w l)
                      ( A j l)
                      ( B j l)
                      ( transitive-leq-ℝ _ _ _
                        ( leq-structure-constant-approximate-coordinate-system-ℂ
                          𝒜 j l)
                        ( leq-eq-ℝ (magnitude-swap-diff-ℂ₀ (A j l) (B j l)))))))
            ( leq-eq-ℝ
              ( ap magnitude-ℂ
                ( ap-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
                  ( eq-ev-mul-vector-approximate-coordinate-system-ℂ v w)
                  ( eq-mul-ev-approximate-coordinate-system-ℂ v w)))))
        where
        c : Fin d → Fin d → ℂ lzero
        c j l = complex-ℤ (v j *ℤ w l)
        A B : Fin d → Fin d → ℂ lzero
        A j l =
          linear-combination-ℂ d e (structure-constant-coordinate-data 𝒟 j l)
        B j l = mul-ℂ (e j) (e l)
```

## 冪の誤差

$\lVert v\rVert_1 \le a$，$Y_a = U(a+1)(G+1)$ なら $\lvert\mathrm{ev}(v^n) - \mathrm{ev}(v)^n\rvert \le nY_a^n\eta$．
$\lVert v^n\rVert_1 \le U(U\lVert v\rVert_1)^n$（`leq-l1-norm-power-vector-coordinate-data`）を使う．

```agda
    abstract
      leq-error-power-vector-approximate-coordinate-system-ℂ :
        (v : vector-coordinate-data 𝒟) (a : ℕ) →
        leq-ℕ (l1-norm-vector-coordinate-data 𝒟 v) a →
        (n : ℕ) →
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀
              ( ev (power-vector-coordinate-data 𝒟 n v))
              ( power-ℂ₀ n (ev v))))
          ( real-ℕ
            ( n *ℕ
              exp-ℕ
                ( power-error-base-approximate
                  ( size-coordinate-data 𝒟)
                  ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
                  ( a))
                ( n)) *ℝ
            ( η))
      leq-error-power-vector-approximate-coordinate-system-ℂ v a Ha zero-ℕ =
        transitive-leq-ℝ _ _ _
          ( is-nonnegative-right-mul-real-ℕ η Hη zero-ℕ)
          ( leq-eq-ℝ
            ( ( ap
                ( λ z →
                  magnitude-ℂ
                    ( diff-ℂ₀ z (one-Commutative-Ring commutative-ring-ℂ₀)))
                ( ev-unit-approximate-coordinate-system-ℂ ∙
                  eq-one-commutative-ring-ℂ₀)) ∙
              ( magnitude-diff-self-ℂ₀
                ( one-Commutative-Ring commutative-ring-ℂ₀))))
      leq-error-power-vector-approximate-coordinate-system-ℂ v a Ha (succ-ℕ n) =
        transitive-leq-ℝ _ _ _
          ( leq-right-mul-real-ℕ η Hη _ _
            ( leq-step-power-error-approximate U G a star n
              ( l1-norm-vector-coordinate-data 𝒟 v)
              ( l1-norm-vector-coordinate-data 𝒟
                ( power-vector-coordinate-data 𝒟 n v))
              ( exp-ℕ (G *ℕ a) n)
              ( leq-l1-norm-power-vector-coordinate-data k 𝒟 n v)
              ( Ha)))
          ( transitive-leq-ℝ _ _ _
            ( leq-magnitude-diff-mul-ℂ₀ η Hη
              ( ev (power-vector-coordinate-data 𝒟 (succ-ℕ n) v))
              ( ev (power-vector-coordinate-data 𝒟 n v))
              ( ev v)
              ( power-ℂ₀ n (ev v))
              ( ev v)
              ( l1-norm-vector-coordinate-data 𝒟
                  ( power-vector-coordinate-data 𝒟 n v) *ℕ
                l1-norm-vector-coordinate-data 𝒟 v)
              ( n *ℕ exp-ℕ (power-error-base-approximate U G a) n)
              ( G *ℕ a)
              ( exp-ℕ (G *ℕ a) n)
              ( 0)
              ( leq-error-mul-vector-approximate-coordinate-system-ℂ
                ( power-vector-coordinate-data 𝒟 n v)
                ( v))
              ( leq-error-power-vector-approximate-coordinate-system-ℂ v a Ha n)
              ( HW)
              ( leq-magnitude-power-ℂ₀ n (ev v) (G *ℕ a) HW)
              ( transitive-leq-ℝ _ _ _
                ( is-nonnegative-right-mul-real-ℕ η Hη zero-ℕ)
                ( leq-eq-ℝ (magnitude-diff-self-ℂ₀ (ev v)))))
            ( leq-eq-ℝ
              ( ap
                ( λ z →
                  magnitude-ℂ
                    ( diff-ℂ₀ (ev (power-vector-coordinate-data 𝒟 (succ-ℕ n) v)) z))
                ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n (ev v)))))
        where
        U G : ℕ
        U = size-coordinate-data 𝒟
        G = generator-bound-approximate-coordinate-system-ℂ 𝒜
        HW : leq-ℝ (magnitude-ℂ (ev v)) (real-ℕ (G *ℕ a))
        HW =
          transitive-leq-ℝ _ _ _
            ( preserves-leq-real-ℕ
              ( preserves-leq-right-mul-ℕ G
                ( l1-norm-vector-coordinate-data 𝒟 v)
                ( a)
                ( Ha)))
            ( leq-magnitude-ev-approximate-coordinate-system-ℂ v)
```

## 参考文献

- 段階 A の `Gelfond/CoordinateArithmetic`（自前の構成）— 線形性の証明（`ev-add-…`，`ev-scalar-mul-…`，`ev-sum-…`，
  `ev-linear-combination-…`，`ev-mul-…` の前半）をそのまま移した．
- 積・冪の誤差の評価は自前の構成で，特定の文献には依っていない（導出は `Gelfond.Approximate.Errors` の冪の誤差の節）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`（分配則・`interchange-add-…`），
  `commutative-algebra/commutative-rings`（`interchange-mul-mul-Commutative-Ring`，`ap-right-subtraction-Commutative-Ring`）．
