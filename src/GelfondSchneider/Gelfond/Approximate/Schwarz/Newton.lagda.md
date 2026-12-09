# 近似零点の Schwarz–Cauchy の補助：零点を仮定しない割り算（Newton の一段）

`approximate-schwarz-cauchy-series-ℂ`（`GelfondSchneider.Gelfond.Approximate.Schwarz`）の補助モジュール．

整函数型の係数列 $g$ と点 $a$ について，段階 A の商 $q = $ `quotient-series-ℂ g Hg a`
（$q_j = \sum_i a^i g_{j+1+i}$）を考える．$g(a) = 0$ は仮定しない．$c := g_0 + a q_0$ とおく
（`remainder-quotient-series-ℂ`）．

- $c$ は $g$ の $a$ での値（`is-value-remainder-quotient-series-ℂ`）．
- 係数ごとに $g = c + (z - a)q$（`eq-newton-quotient-series-ℂ`）．定数 $c$ の係数列は `constant-series-ℂ c`．
- 値：$g(b) = c + (b - a)q(b)$，$D^{t+1}g(b) = (b - a)D^{t+1}q(b) + (t+1)D^tq(b)$
  （`eq-value-newton-quotient-series-ℂ`，`eq-value-succ-newton-quotient-series-ℂ`）．
- ノルム：$\lVert g\rVert_{r,n} \le \lvert c\rvert + (r + \lvert a\rvert)\lVert q\rVert_{r,n}$
  （`leq-partial-norm-newton-quotient-series-ℂ`）．

段階 A の `Schwarz/Division` の `eq-mul-linear-quotient-series-ℂ`・`eq-value-succ-quotient-series-ℂ`
から，零点の仮定を外したもの．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Approximate.Schwarz.Newton where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.transport-along-identifications

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers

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
open import real-numbers.powers-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.raising-universe-levels-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
  using (ℂ₀ ; ℝ₀ ; sum-ℂ₀ ; sum-ℝ₀ ; magnitude-zero-ℂ₀)
open import GelfondSchneider.Gelfond.Schwarz.Limits
  using
    ( is-limit-htpy-sequence-ℂ
    ; is-limit-constant-sequence-ℂ
    ; is-limit-is-limit-succ-sequence-ℂ)
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Division
open import GelfondSchneider.Gelfond.Schwarz.Iteration
  using (eq-partial-norm-htpy-series-ℂ)
```

</details>

## 定数の係数列

```agda
constant-series-ℂ : ℂ lzero → ℕ → ℂ lzero
constant-series-ℂ c zero-ℕ = c
constant-series-ℂ c (succ-ℕ k) = zero-Commutative-Ring ℂ₀

abstract
  sum-term-constant-series-ℂ :
    (c z : ℂ lzero) (n : ℕ) →
    sum-term-series-ℂ (constant-series-ℂ c) z (succ-ℕ n) ＝ c
  sum-term-constant-series-ℂ c z n =
    ( sum-term-cons-series-ℂ (constant-series-ℂ c) z n) ∙
    ( ap
      ( λ x → add-ℂ c (mul-ℂ z x))
      ( ( htpy-sum-ℕ-Commutative-Ring ℂ₀ n
          ( λ k → left-zero-law-mul-Commutative-Ring ℂ₀ _)) ∙
        ( sum-zero-ℕ-Commutative-Ring ℂ₀ n))) ∙
    ( ap (add-ℂ c) (right-zero-law-mul-Commutative-Ring ℂ₀ z)) ∙
    ( right-unit-law-add-Commutative-Ring ℂ₀ c)

  is-value-constant-series-ℂ :
    (c z : ℂ lzero) → is-value-series-ℂ (constant-series-ℂ c) z c
  is-value-constant-series-ℂ c z =
    is-value-is-limit-sum-term-series-ℂ _ z c
      ( is-limit-is-limit-succ-sequence-ℂ _ c
        ( is-limit-htpy-sequence-ℂ (λ _ → c) _ c
          ( λ n → inv (sum-term-constant-series-ℂ c z n))
          ( is-limit-constant-sequence-ℂ c)))

  leq-norm-constant-series-ℂ :
    (c : ℂ lzero) (r : ℝ lzero) (n : ℕ) →
    leq-ℝ
      ( sum-ℝ₀ n (norm-term-series-ℂ (constant-series-ℂ c) r))
      ( magnitude-ℂ c)
  leq-norm-constant-series-ℂ c r zero-ℕ =
    transitive-leq-ℝ _ _ _
      ( is-nonnegative-magnitude-ℂ c)
      ( leq-sim-ℝ (symmetric-sim-ℝ (sim-raise-ℝ lzero zero-ℝ)))
  leq-norm-constant-series-ℂ c r (succ-ℕ n) =
    leq-eq-ℝ
      ( ( cons-sum-ℕ-Commutative-Ring ℝ₀ n
          ( norm-term-series-ℂ (constant-series-ℂ c) r)) ∙
        ( ap-add-ℝ
          ( ap-mul-ℝ refl (power-zero-ℝ r) ∙ right-unit-law-mul-ℝ _)
          ( ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
              ( λ k →
                ( ap (λ x → x *ℝ power-ℝ (succ-ℕ k) r) magnitude-zero-ℂ₀) ∙
                ( left-zero-law-mul-Commutative-Ring ℝ₀ _))) ∙
            ( sum-zero-ℕ-Commutative-Ring ℝ₀ n))) ∙
        ( right-unit-law-add-Commutative-Ring ℝ₀ _))

  leq-partial-norm-add-series-ℂ :
    (h h' : ℕ → ℂ lzero) (r : ℝ⁰⁺ lzero) (n : ℕ) →
    leq-ℝ
      ( partial-norm-series-ℂ (λ k → add-ℂ (h k) (h' k)) (real-ℝ⁰⁺ r) n)
      ( partial-norm-series-ℂ h (real-ℝ⁰⁺ r) n +ℝ
        partial-norm-series-ℂ h' (real-ℝ⁰⁺ r) n)
  leq-partial-norm-add-series-ℂ h h' r n =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( ( add-sum-ℕ-Commutative-Ring ℝ₀ n _ _) ∙
          ( inv
            ( ap-add-ℝ
              ( eq-partial-norm-series-ℂ h R n)
              ( eq-partial-norm-series-ℂ h' R n)))))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-sum-ℕ-ℝ n _ _
          ( λ k _ →
            transitive-leq-ℝ _ _ _
              ( leq-eq-ℝ (right-distributive-mul-add-ℝ _ _ _))
              ( preserves-leq-right-mul-ℝ⁰⁺
                ( power-ℝ⁰⁺ k r)
                ( triangle-inequality-magnitude-ℂ (h k) (h' k)))))
        ( leq-eq-ℝ (eq-partial-norm-series-ℂ _ R n)))
    where
    R : ℝ lzero
    R = real-ℝ⁰⁺ r
```

## 微分の添字の付け替え

```agda
abstract
  iterated-derivative-succ-series-ℂ :
    (t : ℕ) (h : ℕ → ℂ lzero) (k : ℕ) →
    iterated-derivative-series-ℂ (succ-ℕ t) h k ＝
    iterated-derivative-series-ℂ t (derivative-series-ℂ h) k
  iterated-derivative-succ-series-ℂ zero-ℕ h k = refl
  iterated-derivative-succ-series-ℂ (succ-ℕ t) h k =
    derivative-htpy-series-ℂ _ _ (iterated-derivative-succ-series-ℂ t h) k
```

## 零点を仮定しない割り算

```agda
module _
  (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (a : ℂ lzero)
  where

  private
    q : ℕ → ℂ lzero
    q = quotient-series-ℂ g Hg a

  remainder-quotient-series-ℂ : ℂ lzero
  remainder-quotient-series-ℂ =
    add-ℂ (g 0) (mul-ℂ a (quotient-series-ℂ g Hg a 0))

  private
    c : ℂ lzero
    c = remainder-quotient-series-ℂ

  abstract
    is-value-tail-quotient-series-ℂ :
      is-value-series-ℂ (λ i → g (succ-ℕ i)) a (q 0)
    is-value-tail-quotient-series-ℂ =
      is-value-htpy-series-ℂ
        ( shift-series-ℂ g 0)
        ( λ i → g (succ-ℕ i))
        ( a)
        ( _)
        ( λ i → ap (λ m → g (succ-ℕ m)) (left-unit-law-add-ℕ i))
        ( is-value-quotient-series-ℂ g Hg a 0)

    is-value-remainder-quotient-series-ℂ : is-value-series-ℂ g a c
    is-value-remainder-quotient-series-ℂ =
      tr
        ( is-value-series-ℂ g a)
        ( eq-value-cons-series-ℂ g a
          ( pr1 (value-is-entire-series-ℂ g Hg a))
          ( q 0)
          ( pr2 (value-is-entire-series-ℂ g Hg a))
          ( is-value-tail-quotient-series-ℂ))
        ( pr2 (value-is-entire-series-ℂ g Hg a))

    eq-newton-quotient-series-ℂ :
      (k : ℕ) →
      g k ＝ add-ℂ (constant-series-ℂ c k) (mul-linear-series-ℂ a q k)
    eq-newton-quotient-series-ℂ zero-ℕ =
      ( eq-add-neg-ℂ (g 0) (mul-ℂ a (q 0))) ∙
      ( ap
        ( add-ℂ c)
        ( ( inv (left-negative-law-mul-Commutative-Ring ℂ₀ a (q 0))) ∙
          ( inv (left-unit-law-add-Commutative-Ring ℂ₀ _))))
    eq-newton-quotient-series-ℂ (succ-ℕ k) =
      ( eq-add-neg-ℂ (g (succ-ℕ k)) (mul-ℂ a (q (succ-ℕ k)))) ∙
      ( ap-add-Commutative-Ring ℂ₀
        ( inv (eq-succ-quotient-series-ℂ g Hg a k))
        ( inv (left-negative-law-mul-Commutative-Ring ℂ₀ a _))) ∙
      ( inv (left-unit-law-add-Commutative-Ring ℂ₀ _))

    eq-derivative-newton-quotient-series-ℂ :
      (k : ℕ) →
      derivative-series-ℂ g k ＝
      derivative-series-ℂ (mul-linear-series-ℂ a q) k
    eq-derivative-newton-quotient-series-ℂ k =
      ap
        ( mul-ℂ (complex-ℕ (succ-ℕ k)))
        ( ( eq-newton-quotient-series-ℂ (succ-ℕ k)) ∙
          ( left-unit-law-add-Commutative-Ring ℂ₀ _))

    eq-iterated-derivative-newton-quotient-series-ℂ :
      (t k : ℕ) →
      iterated-derivative-series-ℂ (succ-ℕ t) g k ＝
      iterated-derivative-series-ℂ (succ-ℕ t) (mul-linear-series-ℂ a q) k
    eq-iterated-derivative-newton-quotient-series-ℂ t k =
      ( iterated-derivative-succ-series-ℂ t g k) ∙
      ( iterated-derivative-htpy-series-ℂ t _ _
        ( eq-derivative-newton-quotient-series-ℂ)
        ( k)) ∙
      ( inv (iterated-derivative-succ-series-ℂ t _ k))

    eq-value-newton-quotient-series-ℂ :
      (b y v : ℂ lzero) →
      is-value-series-ℂ g b y → is-value-series-ℂ q b v →
      y ＝ add-ℂ c (mul-ℂ (add-ℂ b (neg-ℂ a)) v)
    eq-value-newton-quotient-series-ℂ b y v Hy Hv =
      eq-value-series-ℂ g b y _ Hy
        ( is-value-htpy-series-ℂ _ g b _
          ( λ k → inv (eq-newton-quotient-series-ℂ k))
          ( is-value-add-series-ℂ _ _ b _ _
            ( is-value-constant-series-ℂ c b)
            ( is-value-mul-linear-series-ℂ a q b v Hv)))

    eq-value-succ-newton-quotient-series-ℂ :
      (t : ℕ) (b y v' v : ℂ lzero) →
      is-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ t) g) b y →
      is-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ t) q) b v' →
      is-value-series-ℂ (iterated-derivative-series-ℂ t q) b v →
      y ＝
      add-ℂ
        ( mul-ℂ (add-ℂ b (neg-ℂ a)) v')
        ( mul-ℂ (complex-ℕ (succ-ℕ t)) v)
    eq-value-succ-newton-quotient-series-ℂ t b y v' v Hy Hv' Hv =
      eq-value-series-ℂ _ b y _ Hy
        ( is-value-htpy-series-ℂ _ _ b _
          ( λ k →
            ( inv (leibniz-mul-linear-series-ℂ a q t k)) ∙
            ( inv (eq-iterated-derivative-newton-quotient-series-ℂ t k)))
          ( is-value-add-series-ℂ _ _ b _ _
            ( is-value-mul-linear-series-ℂ a _ b v' Hv')
            ( is-value-left-mul-series-ℂ _ _ b v Hv)))

    leq-partial-norm-newton-quotient-series-ℂ :
      (r : ℝ⁰⁺ lzero) (n : ℕ) →
      leq-ℝ
        ( partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)
        ( magnitude-ℂ c +ℝ
          (real-ℝ⁰⁺ r +ℝ magnitude-ℂ a) *ℝ
          partial-norm-series-ℂ q (real-ℝ⁰⁺ r) n)
    leq-partial-norm-newton-quotient-series-ℂ r n =
      chain-of-inequalities
        partial-norm-series-ℂ g R n
        ≤ partial-norm-series-ℂ
            ( λ k → add-ℂ (constant-series-ℂ c k) (mul-linear-series-ℂ a q k))
            ( R)
            ( n)
          by
            leq-eq-ℝ
              ( eq-partial-norm-htpy-series-ℂ g _
                ( eq-newton-quotient-series-ℂ)
                ( R)
                ( n))
        ≤ partial-norm-series-ℂ (constant-series-ℂ c) R n +ℝ
          partial-norm-series-ℂ (mul-linear-series-ℂ a q) R n
          by leq-partial-norm-add-series-ℂ _ _ r n
        ≤ magnitude-ℂ c +ℝ (R +ℝ magnitude-ℂ a) *ℝ partial-norm-series-ℂ q R n
          by
            preserves-leq-add-ℝ
              ( transitive-leq-ℝ _ _ _
                ( leq-norm-constant-series-ℂ c R n)
                ( leq-eq-ℝ (eq-partial-norm-series-ℂ _ R n)))
              ( leq-norm-mul-linear-series-ℂ a q r n)
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      R : ℝ lzero
      R = real-ℝ⁰⁺ r
```

## 参考文献

- Newton 分解（STRUCTURE.md §5）— 段階 A の割り算は $g(\zeta) = 0$ を仮定しなくても
  $g = g(\zeta) + (z-\zeta)q$（係数ごと）を与える，という観察（自前の構成）．
- 段階 A の `Gelfond/Schwarz/Division`（`eq-mul-linear-quotient-series-ℂ`，
  `eq-value-succ-quotient-series-ℂ`，`leq-norm-mul-linear-series-ℂ`）— 零点の仮定を外して書き直した（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/commutative-rings`（`left-negative-law-mul-Commutative-Ring` など），
  `real-numbers/powers-real-numbers`．
