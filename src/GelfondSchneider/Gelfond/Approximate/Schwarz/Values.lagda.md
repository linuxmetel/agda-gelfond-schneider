# 近似零点の Schwarz–Cauchy の補助：割り算での既知の値の上界（差分商）

`approximate-schwarz-cauchy-series-ℂ`（`GelfondSchneider.Gelfond.Approximate.Schwarz`）の補助モジュール．

$\Delta \ge 0$ を固定する．「$g$ の $b$ での，$k < n$ 階の微分の値はすべて $\Delta\lvert\cdot\rvert \le \mu$」を
`bounded-values-series-ℂ Δ g b n μ` と書く．$q$ を $g$ の $a$ での商（`Schwarz/Newton`）とする．

- **割った点**（`bounded-values-quotient-center-series-ℂ`）：$D^{k+1}g(a) = (k+1)D^kq(a)$ なので，
  $g$ の $a$ での $n+1$ 階までの上界 $\mu$ は，そのまま $q$ の $n$ 階までの上界になる．
- **ほかの点**（`bounded-values-quotient-apart-series-ℂ`）：$s\lvert b - a\rvert \ge 1$，$n \le T$ とする．
  $(b-a)q(b) = g(b) - c$，$(b-a)D^{k+1}q(b) = D^{k+1}g(b) - (k+1)D^kq(b)$ から，$k$ の帰納法で
  $\Delta\lvert D^kq(b)\rvert \le w^{k+1}\mu$（$w = 2T(s+1)$）．よって $q$ の $b$ での上界は $\kappa\mu$，$\kappa = w^T$．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Approximate.Schwarz.Values where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers

open import commutative-algebra.commutative-rings

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
  using (ℂ₀)
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Division
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (preserves-leq-exp-exponent-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Schwarz.Newton
```

</details>

## 自然数の不等式

$w = 2T(s+1)$，$\kappa = w^T$．$1 \le T$，$j \le T$，$1 \le P$ なら $s(1 + jP) \le Pw$．

```agda
base-interpolation-ℕ : ℕ → ℕ → ℕ
base-interpolation-ℕ T s = 2 *ℕ (T *ℕ succ-ℕ s)

growth-interpolation-ℕ : ℕ → ℕ → ℕ
growth-interpolation-ℕ T s = exp-ℕ (base-interpolation-ℕ T s) T

abstract
  leq-one-base-interpolation-ℕ :
    (T s : ℕ) → leq-ℕ 1 T → leq-ℕ 1 (base-interpolation-ℕ T s)
  leq-one-base-interpolation-ℕ T s H =
    preserves-leq-mul-ℕ 1 2 1 (T *ℕ succ-ℕ s)
      ( star)
      ( preserves-leq-mul-ℕ 1 T 1 (succ-ℕ s) H (leq-zero-ℕ s))

  eq-step-interpolation-ℕ :
    (T s P : ℕ) →
    succ-ℕ s *ℕ ((T *ℕ P) +ℕ (T *ℕ P)) ＝ P *ℕ base-interpolation-ℕ T s
  eq-step-interpolation-ℕ T s P =
    ( ap (succ-ℕ s *ℕ_) (inv (left-two-law-mul-ℕ (T *ℕ P)))) ∙
    ( commutative-mul-ℕ (succ-ℕ s) _) ∙
    ( associative-mul-ℕ 2 (T *ℕ P) (succ-ℕ s)) ∙
    ( ap
      ( 2 *ℕ_)
      ( ( associative-mul-ℕ T P (succ-ℕ s)) ∙
        ( ap (T *ℕ_) (commutative-mul-ℕ P (succ-ℕ s))) ∙
        ( inv (associative-mul-ℕ T (succ-ℕ s) P)))) ∙
    ( inv (associative-mul-ℕ 2 (T *ℕ succ-ℕ s) P)) ∙
    ( commutative-mul-ℕ _ P)

  leq-step-interpolation-ℕ :
    (T s j P : ℕ) → leq-ℕ 1 T → leq-ℕ j T → leq-ℕ 1 P →
    leq-ℕ (s *ℕ succ-ℕ (j *ℕ P)) (P *ℕ base-interpolation-ℕ T s)
  leq-step-interpolation-ℕ T s j P H1 Hj HP =
    tr
      ( leq-ℕ (s *ℕ succ-ℕ (j *ℕ P)))
      ( eq-step-interpolation-ℕ T s P)
      ( transitive-leq-ℕ _ _ _
        ( preserves-leq-right-mul-ℕ (succ-ℕ s) _ _
          ( preserves-leq-add-ℕ
            { m = j *ℕ P}
            { m' = T *ℕ P}
            { n = 1}
            { n' = T *ℕ P}
            ( preserves-leq-left-mul-ℕ P j T Hj)
            ( preserves-leq-mul-ℕ 1 T 1 P H1 HP)))
        ( preserves-leq-left-mul-ℕ (succ-ℕ (j *ℕ P)) s (succ-ℕ s) (succ-leq-ℕ s)))
```

## 実数の補題

```agda
abstract
  eq-one-real-ℕ : real-ℕ 1 ＝ one-ℝ
  eq-one-real-ℕ = refl

  eq-affine-real-ℕ :
    (s A : ℕ) (μ : ℝ lzero) →
    real-ℕ s *ℝ (μ +ℝ real-ℕ A *ℝ μ) ＝ real-ℕ (s *ℕ succ-ℕ A) *ℝ μ
  eq-affine-real-ℕ s A μ =
    ( ap-mul-ℝ
      ( refl)
      ( ( commutative-add-ℝ _ _) ∙
        ( ap-add-ℝ
          ( refl)
          ( ( inv (left-unit-law-mul-ℝ μ)) ∙
            ( ap-mul-ℝ (inv eq-one-real-ℕ) refl))) ∙
        ( inv (right-distributive-mul-add-ℝ _ _ _)) ∙
        ( ap-mul-ℝ (add-real-ℕ A 1) refl))) ∙
    ( inv (associative-mul-ℝ _ _ _)) ∙
    ( ap-mul-ℝ (mul-real-ℕ s (succ-ℕ A)) refl)

  leq-mul-real-succ-ℕ :
    (k : ℕ) (x : ℝ⁰⁺ lzero) →
    leq-ℝ (real-ℝ⁰⁺ x) (real-ℕ (succ-ℕ k) *ℝ real-ℝ⁰⁺ x)
  leq-mul-real-succ-ℕ k x =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-right-mul-ℝ⁰⁺ x
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-real-ℕ {1} {succ-ℕ k} (leq-zero-ℕ k))
          ( leq-eq-ℝ (inv eq-one-real-ℕ))))
      ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ _)))
```

## 既知の値の上界

```agda
module _
  (Δ : ℝ⁰⁺ lzero)
  where

  private
    Δr : ℝ lzero
    Δr = real-ℝ⁰⁺ Δ

  bounded-values-series-ℂ :
    (ℕ → ℂ lzero) → ℂ lzero → ℕ → ℝ lzero → UU (lsuc lzero)
  bounded-values-series-ℂ g b n μ =
    (k : ℕ) → le-ℕ k n → (y : ℂ lzero) →
    is-value-series-ℂ (iterated-derivative-series-ℂ k g) b y →
    leq-ℝ (Δr *ℝ magnitude-ℂ y) μ

  abstract
    weaken-bounded-values-series-ℂ :
      (g : ℕ → ℂ lzero) (b : ℂ lzero) (n : ℕ) (μ μ' : ℝ lzero) →
      leq-ℝ μ μ' →
      bounded-values-series-ℂ g b n μ → bounded-values-series-ℂ g b n μ'
    weaken-bounded-values-series-ℂ g b n μ μ' μ≤μ' H k k<n y Hy =
      transitive-leq-ℝ _ _ _ μ≤μ' (H k k<n y Hy)

    leq-divided-difference-ℂ :
      (s : ℕ) (a b v x y : ℂ lzero) (μ ν : ℝ lzero) →
      leq-ℝ one-ℝ (real-ℕ s *ℝ magnitude-ℂ (add-ℂ b (neg-ℂ a))) →
      y ＝ add-ℂ (mul-ℂ (add-ℂ b (neg-ℂ a)) v) x →
      leq-ℝ (Δr *ℝ magnitude-ℂ y) μ →
      leq-ℝ (Δr *ℝ magnitude-ℂ x) ν →
      leq-ℝ (Δr *ℝ magnitude-ℂ v) (real-ℕ s *ℝ (μ +ℝ ν))
    leq-divided-difference-ℂ s a b v x y μ ν H p Hy Hx =
      chain-of-inequalities
        Δr *ℝ magnitude-ℂ v
        ≤ (real-ℕ s *ℝ d) *ℝ (Δr *ℝ magnitude-ℂ v)
          by
            transitive-leq-ℝ _ _ _
              ( preserves-leq-right-mul-ℝ⁰⁺
                ( Δ *ℝ⁰⁺ nonnegative-magnitude-ℂ v)
                ( H))
              ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ _)))
        ≤ real-ℕ s *ℝ (Δr *ℝ magnitude-ℂ (add-ℂ y (neg-ℂ x)))
          by
            leq-eq-ℝ
              ( ( associative-mul-ℝ _ _ _) ∙
                ( ap-mul-ℝ
                  ( refl)
                  ( ( left-swap-mul-ℝ d Δr _) ∙
                    ( ap-mul-ℝ
                      ( refl)
                      ( ( inv (distributive-magnitude-mul-ℂ _ v)) ∙
                        ( ap magnitude-ℂ
                          ( ( eq-add-neg-ℂ _ x) ∙
                            ( ap (λ z → add-ℂ z (neg-ℂ x)) (inv p)))))))))
        ≤ real-ℕ s *ℝ (Δr *ℝ magnitude-ℂ y +ℝ Δr *ℝ magnitude-ℂ x)
          by
            preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ s)
              ( transitive-leq-ℝ _ _ _
                ( leq-eq-ℝ (left-distributive-mul-add-ℝ _ _ _))
                ( preserves-leq-left-mul-ℝ⁰⁺ Δ
                  ( transitive-leq-ℝ _ _ _
                    ( leq-eq-ℝ (ap-add-ℝ refl (magnitude-neg-ℂ x)))
                    ( triangle-inequality-magnitude-ℂ y (neg-ℂ x)))))
        ≤ real-ℕ s *ℝ (μ +ℝ ν)
          by
            preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ s)
              ( preserves-leq-add-ℝ Hy Hx)
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      d : ℝ lzero
      d = magnitude-ℂ (add-ℂ b (neg-ℂ a))
```

### 割った点

```agda
  abstract
    bounded-values-quotient-center-series-ℂ :
      (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (a : ℂ lzero)
      (n : ℕ) (μ : ℝ lzero) →
      bounded-values-series-ℂ g a (succ-ℕ n) μ →
      bounded-values-series-ℂ (quotient-series-ℂ g Hg a) a n μ
    bounded-values-quotient-center-series-ℂ g Hg a n μ H k k<n v Hv =
      transitive-leq-ℝ _ _ _
        ( H (succ-ℕ k) k<n y Hy)
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ( left-swap-mul-ℝ _ _ _) ∙
              ( ap-mul-ℝ
                ( refl)
                ( ( inv (ap-mul-ℝ (magnitude-complex-ℕ (succ-ℕ k)) refl)) ∙
                  ( inv (distributive-magnitude-mul-ℂ _ v)) ∙
                  ( ap magnitude-ℂ (inv eq-y))))))
          ( leq-mul-real-succ-ℕ k (Δ *ℝ⁰⁺ nonnegative-magnitude-ℂ v)))
      where
      q : ℕ → ℂ lzero
      q = quotient-series-ℂ g Hg a
      value-y :
        has-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ k) g) a
      value-y =
        value-is-entire-series-ℂ _
          ( is-entire-iterated-derivative-series-ℂ (succ-ℕ k) g Hg)
          ( a)
      y : ℂ lzero
      y = pr1 value-y
      Hy : is-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ k) g) a y
      Hy = pr2 value-y
      value-v' :
        has-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ k) q) a
      value-v' =
        value-is-entire-series-ℂ _
          ( is-entire-iterated-derivative-series-ℂ (succ-ℕ k) q
            ( is-entire-quotient-series-ℂ g Hg a))
          ( a)
      eq-y : y ＝ mul-ℂ (complex-ℕ (succ-ℕ k)) v
      eq-y =
        ( eq-value-succ-newton-quotient-series-ℂ g Hg a k a y
          ( pr1 value-v')
          ( v)
          ( Hy)
          ( pr2 value-v')
          ( Hv)) ∙
        ( eq-mul-diff-self-add-ℂ a _ _)
```

### ほかの点

```agda
  module _
    (T s : ℕ) (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (a b : ℂ lzero)
    (n : ℕ) (μ : ℝ⁰⁺ lzero) (n≤T : leq-ℕ n T)
    (H-sep : leq-ℝ one-ℝ (real-ℕ s *ℝ magnitude-ℂ (add-ℂ b (neg-ℂ a))))
    (Hc :
      leq-ℝ
        ( Δr *ℝ magnitude-ℂ (remainder-quotient-series-ℂ g Hg a))
        ( real-ℝ⁰⁺ μ))
    (H : bounded-values-series-ℂ g b n (real-ℝ⁰⁺ μ))
    where

    private
      q : ℕ → ℂ lzero
      q = quotient-series-ℂ g Hg a

      c : ℂ lzero
      c = remainder-quotient-series-ℂ g Hg a

      w : ℕ
      w = base-interpolation-ℕ T s

      μr : ℝ lzero
      μr = real-ℝ⁰⁺ μ

      value-g :
        (k : ℕ) → has-value-series-ℂ (iterated-derivative-series-ℂ k g) b
      value-g k =
        value-is-entire-series-ℂ _
          ( is-entire-iterated-derivative-series-ℂ k g Hg)
          ( b)

      value-q :
        (k : ℕ) → has-value-series-ℂ (iterated-derivative-series-ℂ k q) b
      value-q k =
        value-is-entire-series-ℂ _
          ( is-entire-iterated-derivative-series-ℂ k q
            ( is-entire-quotient-series-ℂ g Hg a))
          ( b)

      leq-one-T : (k : ℕ) → le-ℕ k n → leq-ℕ 1 T
      leq-one-T k k<n =
        transitive-leq-ℕ 1 n T n≤T
          ( transitive-leq-ℕ 1 (succ-ℕ k) n
            ( leq-succ-le-ℕ k n k<n)
            ( leq-zero-ℕ k))

    abstract
      leq-power-bounded-values-quotient-apart-series-ℂ :
        (k : ℕ) → le-ℕ k n → (v : ℂ lzero) →
        is-value-series-ℂ (iterated-derivative-series-ℂ k q) b v →
        leq-ℝ (Δr *ℝ magnitude-ℂ v) (real-ℕ (exp-ℕ w (succ-ℕ k)) *ℝ μr)
      leq-power-bounded-values-quotient-apart-series-ℂ zero-ℕ k<n v Hv =
        transitive-leq-ℝ _ _ _
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-right-mul-ℝ⁰⁺ μ
              ( preserves-leq-real-ℕ
                { s *ℕ succ-ℕ (1 *ℕ 1)}
                { exp-ℕ w 1}
                ( leq-step-interpolation-ℕ T s 1 1
                  ( leq-one-T 0 k<n)
                  ( leq-one-T 0 k<n)
                  ( refl-leq-ℕ 1))))
            ( leq-eq-ℝ (eq-affine-real-ℕ s 1 μr)))
          ( leq-divided-difference-ℂ s a b v c (pr1 (value-g 0)) μr
            ( real-ℕ 1 *ℝ μr)
            ( H-sep)
            ( ( eq-value-newton-quotient-series-ℂ g Hg a b _ v
                ( pr2 (value-g 0))
                ( Hv)) ∙
              ( commutative-add-Commutative-Ring ℂ₀ c _))
            ( H 0 k<n _ (pr2 (value-g 0)))
            ( transitive-leq-ℝ _ _ _
              ( leq-eq-ℝ
                ( ( inv (left-unit-law-mul-ℝ μr)) ∙
                  ( ap-mul-ℝ (inv eq-one-real-ℕ) refl)))
              ( Hc)))
      leq-power-bounded-values-quotient-apart-series-ℂ (succ-ℕ k) k<n v Hv =
        transitive-leq-ℝ _ _ _
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-right-mul-ℝ⁰⁺ μ
              ( preserves-leq-real-ℕ
                { s *ℕ succ-ℕ (succ-ℕ k *ℕ P)}
                { exp-ℕ w (succ-ℕ (succ-ℕ k))}
                ( leq-step-interpolation-ℕ T s (succ-ℕ k) P
                  ( leq-one-T (succ-ℕ k) k<n)
                  ( transitive-leq-ℕ (succ-ℕ k) n T n≤T
                    ( leq-le-ℕ (succ-ℕ k) n k<n))
                  ( leq-one-exp-w))))
            ( leq-eq-ℝ (eq-affine-real-ℕ s (succ-ℕ k *ℕ P) μr)))
          ( leq-divided-difference-ℂ s a b v
            ( mul-ℂ (complex-ℕ (succ-ℕ k)) u)
            ( pr1 (value-g (succ-ℕ k)))
            ( μr)
            ( real-ℕ (succ-ℕ k *ℕ P) *ℝ μr)
            ( H-sep)
            ( eq-value-succ-newton-quotient-series-ℂ g Hg a k b _ v u
              ( pr2 (value-g (succ-ℕ k)))
              ( Hv)
              ( pr2 (value-q k)))
            ( H (succ-ℕ k) k<n _ (pr2 (value-g (succ-ℕ k))))
            ( transitive-leq-ℝ _ _ _
              ( leq-eq-ℝ
                ( ( inv (associative-mul-ℝ _ _ _)) ∙
                  ( ap-mul-ℝ (mul-real-ℕ (succ-ℕ k) P) refl)))
              ( transitive-leq-ℝ _ _ _
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-real-ℕ (succ-ℕ k))
                  ( leq-power-bounded-values-quotient-apart-series-ℂ k
                    ( transitive-le-ℕ k (succ-ℕ k) n (succ-le-ℕ k) k<n)
                    ( u)
                    ( pr2 (value-q k))))
                ( leq-eq-ℝ
                  ( ( ap-mul-ℝ
                      ( refl)
                      ( ( distributive-magnitude-mul-ℂ _ u) ∙
                        ( ap-mul-ℝ (magnitude-complex-ℕ (succ-ℕ k)) refl))) ∙
                    ( left-swap-mul-ℝ Δr _ _))))))
        where
        P : ℕ
        P = exp-ℕ w (succ-ℕ k)
        u : ℂ lzero
        u = pr1 (value-q k)
        leq-one-exp-w : leq-ℕ 1 P
        leq-one-exp-w =
          preserves-leq-exp-exponent-ℕ w 0 (succ-ℕ k)
            ( leq-one-base-interpolation-ℕ T s (leq-one-T (succ-ℕ k) k<n))
            ( leq-zero-ℕ (succ-ℕ k))

      bounded-values-quotient-apart-series-ℂ :
        bounded-values-series-ℂ q b n
          ( real-ℕ (growth-interpolation-ℕ T s) *ℝ μr)
      bounded-values-quotient-apart-series-ℂ k k<n v Hv =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-right-mul-ℝ⁰⁺ μ
            ( preserves-leq-real-ℕ
              { exp-ℕ w (succ-ℕ k)}
              { growth-interpolation-ℕ T s}
              ( preserves-leq-exp-exponent-ℕ w (succ-ℕ k) T
                ( leq-one-base-interpolation-ℕ T s (leq-one-T k k<n))
                ( transitive-leq-ℕ (succ-ℕ k) n T n≤T
                  ( leq-succ-le-ℕ k n k<n)))))
          ( leq-power-bounded-values-quotient-apart-series-ℂ k k<n v Hv)
```

## 参考文献

- $c_j$ の上界（STRUCTURE.md §5）— 割った点では $D^{k+1}g_{j-1}(a) = (k+1)D^kg_j(a)$，
  ほかの点では $(b-a)D^kg_j(b) = D^kg_{j-1}(b) - kD^{k-1}g_j(b)$ を使い，$k$ の帰納法で上界を $(2Ts)^{k+1}$ 倍に抑える議論
  （自前の構成）．ここでは $s$ の代わりに $s+1$ を使い，$T \ge 1$ を自然数の不等式で処理した．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/multiplication-natural-numbers`（`left-two-law-mul-ℕ`，`associative-mul-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-mul-ℕ`，`preserves-leq-left-mul-ℕ`），
  `real-numbers/addition-real-numbers`（`add-real-ℕ`），`complex-numbers/magnitude-complex-numbers`（`magnitude-neg-ℂ`）．
