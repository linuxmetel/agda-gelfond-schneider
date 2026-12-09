# 冪級数の評価の補助：値・整函数・微分

`GelfondSchneider.Gelfond.Schwarz` の補助モジュール．

- 自然数の不等式 $a^k \le a^a \cdot k!$ と，実数への埋め込みとの両立
- **整函数型の係数列**（`is-entire-series-ℂ`）：任意の自然数 $R$ について，$\lvert g_k\rvert R^k$ がある自然数で抑えられる
- 指数型なら整函数型（`is-entire-is-exponential-type-sequence-ℂ`）
- 整函数型なら，任意の点で値が（一意に）存在する（`value-is-entire-series-ℂ`）
- 微分は整函数型を保つ

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz.Basics where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.cartesian-product-types
open import foundation.propositions
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.existential-quantification
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.difference-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.addition-rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.unit-fractions-rational-numbers
open import elementary-number-theory.archimedean-property-positive-rational-numbers
open import elementary-number-theory.nonzero-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.multiplication-positive-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.geometric-sequences-real-numbers

open import real-analysis.series-real-numbers
open import real-analysis.convergent-series-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
open import GelfondSchneider.Analysis.Exponential.Uniqueness
open import GelfondSchneider.Gelfond.Schwarz.Limits
```

</details>

## 自然数の不等式

```agda
abstract
  leq-exp-add-exponent-ℕ :
    (a d k : ℕ) → leq-ℕ (exp-ℕ (succ-ℕ a) k) (exp-ℕ (succ-ℕ a) (k +ℕ d))
  leq-exp-add-exponent-ℕ a zero-ℕ k = refl-leq-ℕ _
  leq-exp-add-exponent-ℕ a (succ-ℕ d) k =
    transitive-leq-ℕ _ _ _
      ( leq-mul-ℕ a _)
      ( leq-exp-add-exponent-ℕ a d k)

  leq-mul-factorial-ℕ :
    (x k : ℕ) → leq-ℕ x (x *ℕ factorial-ℕ k)
  leq-mul-factorial-ℕ x k =
    tr
      ( λ y → leq-ℕ y (x *ℕ factorial-ℕ k))
      ( right-unit-law-mul-ℕ x)
      ( preserves-leq-right-mul-ℕ x 1 (factorial-ℕ k)
        ( leq-one-is-nonzero-ℕ _ (is-nonzero-factorial-ℕ k)))

  leq-exp-factorial-add-ℕ :
    (a d : ℕ) →
    leq-ℕ (exp-ℕ a (a +ℕ d)) (exp-ℕ a a *ℕ factorial-ℕ (a +ℕ d))
  leq-exp-factorial-add-ℕ a zero-ℕ = leq-mul-factorial-ℕ (exp-ℕ a a) a
  leq-exp-factorial-add-ℕ a (succ-ℕ d) =
    tr
      ( leq-ℕ (exp-ℕ a (a +ℕ succ-ℕ d)))
      ( associative-mul-ℕ (exp-ℕ a a) (factorial-ℕ (a +ℕ d)) _)
      ( preserves-leq-mul-ℕ _ _ _ _
        ( leq-exp-factorial-add-ℕ a d)
        ( leq-add-ℕ a (succ-ℕ d)))

  leq-exp-factorial-ℕ :
    (a k : ℕ) → leq-ℕ (exp-ℕ a k) (exp-ℕ a a *ℕ factorial-ℕ k)
  leq-exp-factorial-ℕ a k = helper a k (linear-leq-ℕ k a)
    where
    helper :
      (a k : ℕ) → (leq-ℕ k a) + (leq-ℕ a k) →
      leq-ℕ (exp-ℕ a k) (exp-ℕ a a *ℕ factorial-ℕ k)
    helper a k (inr H) =
      tr
        ( λ m → leq-ℕ (exp-ℕ a m) (exp-ℕ a a *ℕ factorial-ℕ m))
        ( commutative-add-ℕ a (pr1 (subtraction-leq-ℕ a k H)) ∙
          pr2 (subtraction-leq-ℕ a k H))
        ( leq-exp-factorial-add-ℕ a (pr1 (subtraction-leq-ℕ a k H)))
    helper zero-ℕ zero-ℕ (inl H) = refl-leq-ℕ 1
    helper (succ-ℕ a) k (inl H) =
      transitive-leq-ℕ _ _ _
        ( leq-mul-factorial-ℕ _ k)
        ( tr
          ( λ m → leq-ℕ (exp-ℕ (succ-ℕ a) k) (exp-ℕ (succ-ℕ a) m))
          ( commutative-add-ℕ k (pr1 (subtraction-leq-ℕ k (succ-ℕ a) H)) ∙
            pr2 (subtraction-leq-ℕ k (succ-ℕ a) H))
          ( leq-exp-add-exponent-ℕ a
            ( pr1 (subtraction-leq-ℕ k (succ-ℕ a) H))
            ( k)))
```

```agda
abstract
  leq-succ-exp-two-ℕ : (k : ℕ) → leq-ℕ (succ-ℕ k) (exp-ℕ 2 k)
  leq-succ-exp-two-ℕ zero-ℕ = refl-leq-ℕ 1
  leq-succ-exp-two-ℕ (succ-ℕ k) =
    tr
      ( leq-ℕ (succ-ℕ (succ-ℕ k)))
      ( inv (right-two-law-mul-ℕ (exp-ℕ 2 k)))
      ( preserves-leq-add-ℕ
        { m = succ-ℕ k}
        { m' = exp-ℕ 2 k}
        { n = 1}
        { n' = exp-ℕ 2 k}
        ( leq-succ-exp-two-ℕ k)
        ( leq-one-is-nonzero-ℕ _ (is-nonzero-exp-ℕ 2 k (λ ()))))

  preserves-leq-base-exp-ℕ :
    (k m n : ℕ) → leq-ℕ m n → leq-ℕ (exp-ℕ m k) (exp-ℕ n k)
  preserves-leq-base-exp-ℕ zero-ℕ m n H = refl-leq-ℕ 1
  preserves-leq-base-exp-ℕ (succ-ℕ k) m n H =
    preserves-leq-mul-ℕ _ _ _ _ (preserves-leq-base-exp-ℕ k m n H) H
```

## 自然数と実数

```agda
abstract
  mul-real-ℕ : (x y : ℕ) → real-ℕ x *ℝ real-ℕ y ＝ real-ℕ (x *ℕ y)
  mul-real-ℕ x y = mul-real-ℚ _ _ ∙ ap real-ℚ (mul-rational-ℕ x y)

  power-real-ℕ : (k R : ℕ) → power-ℝ k (real-ℕ R) ＝ real-ℕ (exp-ℕ R k)
  power-real-ℕ zero-ℕ R = eq-sim-ℝ (symmetric-sim-ℝ (sim-raise-ℝ lzero one-ℝ))
  power-real-ℕ (succ-ℕ k) R =
    ( power-succ-ℝ k (real-ℕ R)) ∙
    ( ap-mul-ℝ (power-real-ℕ k R) refl) ∙
    ( mul-real-ℕ _ _)

  magnitude-complex-ℕ : (n : ℕ) → magnitude-ℂ (complex-ℕ n) ＝ real-ℕ n
  magnitude-complex-ℕ n =
    magnitude-complex-ℝ (real-ℕ n) ∙ abs-real-ℝ⁰⁺ (nonnegative-real-ℕ n)

  exists-leq-natural-ℝ :
    (x : ℝ lzero) → exists ℕ (λ N → leq-prop-ℝ x (real-ℕ N))
  exists-leq-natural-ℝ x =
    map-trunc-Prop
      ( λ (q , x<q) →
        ( nat-ℕ⁺ (pr1 (bound-archimedean-property-ℚ⁺ one-ℚ⁺ q)) ,
          leq-le-ℝ
            ( transitive-le-ℝ x _ _
              ( tr
                ( le-ℝ (real-ℚ⁺ q))
                ( ap real-ℚ (right-unit-law-mul-ℚ _))
                ( preserves-le-real-ℚ
                  ( pr2 (bound-archimedean-property-ℚ⁺ one-ℚ⁺ q))))
              ( x<q))))
      ( exists-greater-positive-rational-ℝ x)
```

## 部分和・部分ノルムを自然数で添字づけた和で書く

```agda
norm-term-series-ℂ : (ℕ → ℂ lzero) → ℝ lzero → ℕ → ℝ lzero
norm-term-series-ℂ g R k = magnitude-ℂ (g k) *ℝ power-ℝ k R

abstract
  eq-partial-sum-series-ℂ :
    (g : ℕ → ℂ lzero) (z : ℂ lzero) (n : ℕ) →
    partial-sum-series-ℂ g z n ＝ sum-ℂ₀ n (term-series-ℂ g z)
  eq-partial-sum-series-ℂ g z n =
    eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℂ₀ n (term-series-ℂ g z)

  eq-partial-norm-series-ℂ :
    (g : ℕ → ℂ lzero) (R : ℝ lzero) (n : ℕ) →
    partial-norm-series-ℂ g R n ＝ sum-ℝ₀ n (norm-term-series-ℂ g R)
  eq-partial-norm-series-ℂ g R n =
    eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℝ₀ n (norm-term-series-ℂ g R)

  is-nonnegative-norm-term-series-ℂ :
    (g : ℕ → ℂ lzero) (R : ℝ⁰⁺ lzero) (k : ℕ) →
    is-nonnegative-ℝ (norm-term-series-ℂ g (real-ℝ⁰⁺ R) k)
  is-nonnegative-norm-term-series-ℂ g R k =
    is-nonnegative-real-ℝ⁰⁺
      ( mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ (g k)) (power-ℝ⁰⁺ k R))

  magnitude-term-series-ℂ :
    (g : ℕ → ℂ lzero) (z : ℂ lzero) (k : ℕ) →
    magnitude-ℂ (term-series-ℂ g z k) ＝
    norm-term-series-ℂ g (magnitude-ℂ z) k
  magnitude-term-series-ℂ g z k =
    ( distributive-magnitude-mul-ℂ (g k) _) ∙
    ( ap-mul-ℝ refl (magnitude-power-ℂ₀ k z))

  is-nonnegative-partial-norm-series-ℂ :
    (g : ℕ → ℂ lzero) (R : ℝ⁰⁺ lzero) (n : ℕ) →
    is-nonnegative-ℝ (partial-norm-series-ℂ g (real-ℝ⁰⁺ R) n)
  is-nonnegative-partial-norm-series-ℂ g R n =
    tr
      ( is-nonnegative-ℝ)
      ( inv (eq-partial-norm-series-ℂ g (real-ℝ⁰⁺ R) n))
      ( is-nonnegative-sum-ℕ-ℝ n _ (is-nonnegative-norm-term-series-ℂ g R))
```

## 整函数型の係数列

```agda
bound-entire-prop-series-ℂ : (ℕ → ℂ lzero) → ℕ → ℕ → Prop lzero
bound-entire-prop-series-ℂ g R M =
  Π-Prop ℕ
    ( λ k →
      leq-prop-ℝ
        ( magnitude-ℂ (g k) *ℝ power-ℝ k (real-ℕ R))
        ( real-ℕ M))

is-entire-series-ℂ : (ℕ → ℂ lzero) → UU lzero
is-entire-series-ℂ g = (R : ℕ) → exists ℕ (bound-entire-prop-series-ℂ g R)
```

### 指数型なら整函数型

$a = KR$ とおくと，$\lvert g_k\rvert R^k k! \le C K^k R^k = C a^k \le C a^a k!$．

```agda
abstract
  leq-exponential-type-bound-ℕ :
    (C K R k : ℕ) →
    leq-ℕ
      ( (C *ℕ exp-ℕ K k) *ℕ exp-ℕ R k)
      ( (C *ℕ exp-ℕ (K *ℕ R) (K *ℕ R)) *ℕ factorial-ℕ k)
  leq-exponential-type-bound-ℕ C K R k =
    binary-tr leq-ℕ
      ( ( ap (C *ℕ_) (right-distributive-exp-mul-ℕ K R k)) ∙
        ( inv (associative-mul-ℕ C _ _)))
      ( inv (associative-mul-ℕ C _ _))
      ( preserves-leq-right-mul-ℕ C _ _ (leq-exp-factorial-ℕ (K *ℕ R) k))

  is-entire-is-exponential-type-sequence-ℂ :
    (g : ℕ → ℂ lzero) (C K : ℕ) →
    is-exponential-type-sequence-ℂ g C K → is-entire-series-ℂ g
  is-entire-is-exponential-type-sequence-ℂ g C K H R =
    intro-exists
      ( C *ℕ exp-ℕ (K *ℕ R) (K *ℕ R))
      ( λ k →
        reflects-leq-right-mul-ℝ⁺
          ( positive-real-ℕ⁺ (nonzero-factorial-ℕ k))
          ( _)
          ( _)
          ( transitive-leq-ℝ _ _ _
            ( leq-eq-ℝ (inv (mul-real-ℕ _ (factorial-ℕ k))))
            ( transitive-leq-ℝ _ _ _
              ( preserves-leq-real-ℕ (leq-exponential-type-bound-ℕ C K R k))
              ( transitive-leq-ℝ _ _ _
                ( leq-eq-ℝ
                  ( ap-mul-ℝ refl (power-real-ℕ k R) ∙ mul-real-ℕ _ _))
                ( transitive-leq-ℝ _ _ _
                  ( preserves-leq-right-mul-ℝ⁰⁺
                    ( nonnegative-power-real-ℕ k R)
                    ( H k))
                  ( leq-eq-ℝ (right-swap-mul-ℝ _ _ _)))))))
    where
    nonnegative-power-real-ℕ : (k R : ℕ) → ℝ⁰⁺ lzero
    nonnegative-power-real-ℕ k R = power-ℝ⁰⁺ k (nonnegative-real-ℕ R)
```

## 値の存在

整函数型の係数列は，任意の点 $z$ で値をもつ．$\lvert z\rvert \le S$ となる自然数 $S$ をとり，
$R = 2S$ での上界 $\lvert g_k\rvert R^k \le M$ を使うと $\lvert g_k z^k\rvert \le M (1/2)^k$ なので，
等比級数との比較で収束する（`has-limit-majorant-ℂ`）．値は一意なので，「値をもつこと」は命題である．

```agda
has-value-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → UU (lsuc lzero)
has-value-series-ℂ g z = has-limit-sequence-ℂ (partial-sum-series-ℂ g z)

has-value-prop-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → Prop (lsuc lzero)
has-value-prop-series-ℂ g z =
  has-limit-prop-sequence-ℂ (partial-sum-series-ℂ g z)

eq-value-series-ℂ :
  (g : ℕ → ℂ lzero) (z w w' : ℂ lzero) →
  is-value-series-ℂ g z w → is-value-series-ℂ g z w' → w ＝ w'
eq-value-series-ℂ g z = eq-limit-sequence-ℂ (partial-sum-series-ℂ g z)

abstract
  le-one-abs-one-half-ℝ : le-ℝ (abs-ℝ one-half-ℝ) one-ℝ
  le-one-abs-one-half-ℝ =
    tr
      ( λ x → le-ℝ x one-ℝ)
      ( inv (abs-real-ℝ⁰⁺ (nonnegative-real-ℚ⁺ one-half-ℚ⁺)))
      ( preserves-le-real-ℚ le-one-half-one-ℚ)

  eq-one-half-double-real-ℕ :
    (S : ℕ) → one-half-ℝ *ℝ real-ℕ (S +ℕ S) ＝ real-ℕ S
  eq-one-half-double-real-ℕ S =
    ( mul-real-ℚ _ _) ∙
    ( ap real-ℚ
      ( ( ap (one-half-ℚ *ℚ_) (inv (add-rational-ℕ S S))) ∙
        ( left-distributive-mul-add-ℚ one-half-ℚ _ _) ∙
        ( twice-left-mul-one-half-ℚ (rational-ℕ S))))

geometric-majorant-ℝ : ℕ → convergent-series-ℝ lzero
geometric-majorant-ℝ M =
  convergent-standard-geometric-series-ℝ (real-ℕ M) one-half-ℝ
    le-one-abs-one-half-ℝ

abstract
  leq-geometric-norm-term-series-ℂ :
    (g : ℕ → ℂ lzero) (x : ℝ⁰⁺ lzero) (S M : ℕ) →
    leq-ℝ (real-ℝ⁰⁺ x) (real-ℕ S) →
    type-Prop (bound-entire-prop-series-ℂ g (S +ℕ S) M) →
    (k : ℕ) →
    leq-ℝ
      ( norm-term-series-ℂ g (real-ℝ⁰⁺ x) k)
      ( real-ℕ M *ℝ power-ℝ k one-half-ℝ)
  leq-geometric-norm-term-series-ℂ g x S M x≤S K k =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (commutative-mul-ℝ _ _))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-left-mul-ℝ⁰⁺
          ( power-ℝ⁰⁺ k (nonnegative-real-ℚ⁺ one-half-ℚ⁺))
          ( K k))
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ( ap-mul-ℝ refl (distributive-power-mul-ℝ k)) ∙
              ( left-swap-mul-ℝ _ _ _)))
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( nonnegative-magnitude-ℂ (g k))
            ( preserves-leq-power-real-ℝ⁰⁺ k
              ( x)
              ( mul-ℝ⁰⁺
                ( nonnegative-real-ℚ⁺ one-half-ℚ⁺)
                ( nonnegative-real-ℕ (S +ℕ S)))
              ( transitive-leq-ℝ _ _ _
                ( leq-eq-ℝ (inv (eq-one-half-double-real-ℕ S)))
                ( x≤S))))))

  leq-geometric-majorant-term-series-ℂ :
    (g : ℕ → ℂ lzero) (z : ℂ lzero) (S M : ℕ) →
    leq-ℝ (magnitude-ℂ z) (real-ℕ S) →
    type-Prop (bound-entire-prop-series-ℂ g (S +ℕ S) M) →
    (k : ℕ) →
    leq-ℝ
      ( magnitude-ℂ (term-series-ℂ g z k))
      ( term-convergent-series-ℝ (geometric-majorant-ℝ M) k)
  leq-geometric-majorant-term-series-ℂ g z S M |z|≤S K k =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( inv (compute-standard-geometric-sequence-ℝ (real-ℕ M) one-half-ℝ k)))
      ( transitive-leq-ℝ _ _ _
        ( leq-geometric-norm-term-series-ℂ g (nonnegative-magnitude-ℂ z) S M
          ( |z|≤S)
          ( K)
          ( k))
        ( leq-eq-ℝ (magnitude-term-series-ℂ g z k)))

  value-is-entire-series-ℂ :
    (g : ℕ → ℂ lzero) → is-entire-series-ℂ g → (z : ℂ lzero) →
    has-value-series-ℂ g z
  value-is-entire-series-ℂ g H z =
    rec-trunc-Prop
      ( has-value-prop-series-ℂ g z)
      ( λ (S , |z|≤S) →
        rec-trunc-Prop
          ( has-value-prop-series-ℂ g z)
          ( λ (M , K) →
            has-limit-majorant-ℂ
              ( term-series-ℂ g z)
              ( geometric-majorant-ℝ M)
              ( leq-geometric-majorant-term-series-ℂ g z S M |z|≤S K))
          ( H (S +ℕ S)))
      ( exists-leq-natural-ℝ (magnitude-ℂ z))
```

## 先頭の項を取り出す和の分解と，比 1/2 の等比数列

```agda
abstract
  cons-sum-ℕ-Commutative-Ring :
    {l : Level} (R : Commutative-Ring l) (n : ℕ)
    (f : ℕ → type-Commutative-Ring R) →
    sum-ℕ-Commutative-Ring R (succ-ℕ n) f ＝
    add-Commutative-Ring R (f 0)
      ( sum-ℕ-Commutative-Ring R n (λ k → f (succ-ℕ k)))
  cons-sum-ℕ-Commutative-Ring R zero-ℕ f =
    ( left-unit-law-add-Commutative-Ring R (f 0)) ∙
    ( inv (right-unit-law-add-Commutative-Ring R (f 0)))
  cons-sum-ℕ-Commutative-Ring R (succ-ℕ n) f =
    ( ap
      ( λ x → add-Commutative-Ring R x (f (succ-ℕ n)))
      ( cons-sum-ℕ-Commutative-Ring R n f)) ∙
    ( associative-add-Commutative-Ring R _ _ _)

  power-zero-ℝ : (x : ℝ lzero) → power-ℝ 0 x ＝ one-ℝ
  power-zero-ℝ x = power-one-ℝ 0

  eq-twice-mul-one-half-ℝ :
    (M : ℝ lzero) → M *ℝ one-half-ℝ +ℝ M *ℝ one-half-ℝ ＝ M
  eq-twice-mul-one-half-ℝ M =
    ( inv (left-distributive-mul-add-ℝ M _ _)) ∙
    ( ap-mul-ℝ refl (add-real-ℚ _ _ ∙ ap real-ℚ twice-one-half-ℚ)) ∙
    ( right-unit-law-mul-ℝ M)

  leq-sum-geometric-one-half-ℝ :
    (n : ℕ) (M : ℝ⁰⁺ lzero) →
    leq-ℝ
      ( sum-ℝ₀ n (λ i → real-ℝ⁰⁺ M *ℝ power-ℝ i one-half-ℝ))
      ( real-ℝ⁰⁺ M +ℝ real-ℝ⁰⁺ M)
  leq-sum-geometric-one-half-ℝ zero-ℕ M =
    transitive-leq-ℝ _ _ _
      ( is-nonnegative-real-ℝ⁰⁺ (M +ℝ⁰⁺ M))
      ( leq-sim-ℝ (symmetric-sim-ℝ (sim-raise-ℝ lzero zero-ℝ)))
  leq-sum-geometric-one-half-ℝ (succ-ℕ n) M =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( ap-add-ℝ refl (eq-twice-mul-one-half-ℝ (real-ℝ⁰⁺ M))))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-add-ℝ
          ( leq-eq-ℝ
            ( ap-mul-ℝ refl (power-zero-ℝ one-half-ℝ) ∙
              right-unit-law-mul-ℝ _))
          ( leq-sum-geometric-one-half-ℝ n
            ( M *ℝ⁰⁺ nonnegative-real-ℚ⁺ one-half-ℚ⁺)))
        ( leq-eq-ℝ
          ( ( cons-sum-ℕ-Commutative-Ring ℝ₀ n _) ∙
            ( ap-add-ℝ
              ( refl)
              ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
                ( λ i →
                  ( ap-mul-ℝ refl (power-succ-ℝ' i one-half-ℝ)) ∙
                  ( inv (associative-mul-ℝ _ _ _))))))))
```

$\delta \in \mathbb{Q}^+$ と $n$ について，$m \ge n$ で $(1/2)^m \le \delta$ となるものがある．

```agda
abstract
  eq-power-one-half-power-two-ℝ :
    (m : ℕ) → power-ℝ m one-half-ℝ *ℝ real-ℕ (exp-ℕ 2 m) ＝ one-ℝ
  eq-power-one-half-power-two-ℝ m =
    ( ap-mul-ℝ refl (inv (power-real-ℕ m 2))) ∙
    ( inv (distributive-power-mul-ℝ m)) ∙
    ( ap (power-ℝ m) (eq-one-half-double-real-ℕ 1)) ∙
    ( power-one-ℝ m)

small-power-one-half-ℝ :
  (δ : ℚ⁺) (n : ℕ) →
  Σ ℕ (λ m → leq-ℕ n m × leq-ℝ (power-ℝ m one-half-ℝ) (real-ℚ⁺ δ))
small-power-one-half-ℝ δ n =
  ( m ,
    leq-add-ℕ' n n₀ ,
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( ( inv (associative-mul-ℝ _ _ _)) ∙
          ( ap-mul-ℝ (eq-power-one-half-power-two-ℝ m) refl) ∙
          ( left-unit-law-mul-ℝ _)))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-left-mul-ℝ⁰⁺
          ( power-ℝ⁰⁺ m (nonnegative-real-ℚ⁺ one-half-ℚ⁺))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-right-mul-ℝ⁰⁺
              ( nonnegative-real-ℚ⁺ δ)
              ( preserves-leq-real-ℕ
                ( transitive-leq-ℕ n₀ (succ-ℕ m) (exp-ℕ 2 m)
                  ( leq-succ-exp-two-ℕ m)
                  ( transitive-leq-ℕ n₀ m (succ-ℕ m)
                    ( succ-leq-ℕ m)
                    ( leq-add-ℕ n₀ n)))))
            ( leq-eq-ℝ (inv (mul-real-ℚ _ _)))))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( power-ℝ⁰⁺ m (nonnegative-real-ℚ⁺ one-half-ℚ⁺))
            ( leq-le-ℝ
              ( preserves-le-real-ℚ
                ( pr2 (bound-archimedean-property-ℚ⁺ δ one-ℚ⁺)))))
          ( leq-eq-ℝ (inv (right-unit-law-mul-ℝ _))))))
  where
  n₀ : ℕ
  n₀ = nat-ℕ⁺ (pr1 (bound-archimedean-property-ℚ⁺ δ one-ℚ⁺))
  m : ℕ
  m = n₀ +ℕ n
```

## 微分は整函数型を保つ

$R' = 2(R+1)$ での上界を使う．自然数の不等式 $(k+1)R^k \le 2^k (R+1)^k \le R'^{k+1}$ による．

```agda
abstract
  leq-derivative-bound-ℕ :
    (k R : ℕ) →
    leq-ℕ
      ( succ-ℕ k *ℕ exp-ℕ R k)
      ( exp-ℕ (2 *ℕ succ-ℕ R) (succ-ℕ k))
  leq-derivative-bound-ℕ k R =
    transitive-leq-ℕ _ _ _
      ( leq-mul-ℕ _ (exp-ℕ (2 *ℕ succ-ℕ R) k))
      ( tr
        ( leq-ℕ (succ-ℕ k *ℕ exp-ℕ R k))
        ( inv (right-distributive-exp-mul-ℕ 2 (succ-ℕ R) k))
        ( preserves-leq-mul-ℕ _ _ _ _
          ( leq-succ-exp-two-ℕ k)
          ( preserves-leq-base-exp-ℕ k R (succ-ℕ R) (succ-leq-ℕ R))))

  is-entire-derivative-series-ℂ :
    (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    is-entire-series-ℂ (derivative-series-ℂ g)
  is-entire-derivative-series-ℂ g H R =
    map-trunc-Prop
      ( λ (M , K) →
        ( M ,
          λ k →
            transitive-leq-ℝ _ _ _
              ( K (succ-ℕ k))
              ( transitive-leq-ℝ _ _ _
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-magnitude-ℂ (g (succ-ℕ k)))
                  ( transitive-leq-ℝ _ _ _
                    ( leq-eq-ℝ (inv (power-real-ℕ (succ-ℕ k) (2 *ℕ succ-ℕ R))))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-real-ℕ (leq-derivative-bound-ℕ k R))
                      ( leq-eq-ℝ
                        ( ap-mul-ℝ refl (power-real-ℕ k R) ∙
                          mul-real-ℕ _ _)))))
                ( leq-eq-ℝ
                  ( ( ap-mul-ℝ
                      ( ( distributive-magnitude-mul-ℂ _ _) ∙
                        ( ap-mul-ℝ (magnitude-complex-ℕ (succ-ℕ k)) refl))
                      ( refl)) ∙
                    ( associative-mul-ℝ _ _ _) ∙
                    ( left-swap-mul-ℝ _ _ _))))))
      ( H (2 *ℕ succ-ℕ R))

  is-entire-iterated-derivative-series-ℂ :
    (t : ℕ) (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    is-entire-series-ℂ (iterated-derivative-series-ℂ t g)
  is-entire-iterated-derivative-series-ℂ zero-ℕ g H = H
  is-entire-iterated-derivative-series-ℂ (succ-ℕ t) g H =
    is-entire-derivative-series-ℂ _
      ( is-entire-iterated-derivative-series-ℂ t g H)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §4 の方針に沿った，整函数型の係数列の扱い）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/geometric-sequences-real-numbers`（`convergent-standard-geometric-series-ℝ`，
  `compute-standard-geometric-sequence-ℝ`）— 値の存在（`value-is-entire-series-ℂ`）の優級数．
  `real-numbers/powers-real-numbers`（`preserves-leq-power-real-ℝ⁰⁺`，`distributive-power-mul-ℝ`）．
  `elementary-number-theory/exponentiation-natural-numbers`，`elementary-number-theory/factorials`．

