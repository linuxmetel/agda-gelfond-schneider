# 冪級数の評価の補助：$(z - \zeta)$ での割り算

`GelfondSchneider.Gelfond.Schwarz` の補助モジュール．

整函数型の係数列 $g$ と点 $\zeta$ について，商の係数 $q_j = \sum_{i \ge 0} \zeta^i g_{j+1+i}$
（`quotient-series-ℂ`，級数 $\sum_i g_{j+1+i}\zeta^i$ の値）を考える．

- $q_j = g_{j+1} + \zeta q_{j+1}$（`eq-succ-quotient-series-ℂ`）．$g(\zeta) = 0$ なら $g_0 + \zeta q_0 = 0$．
  よって係数ごとに $g = (z - \zeta) q$（`eq-mul-linear-quotient-series-ℂ`）．
  ここで $(z-\zeta)h$ の係数は $h_{k-1} - \zeta h_k$（`mul-linear-series-ℂ`）．
- $q$ は整函数型（`is-entire-quotient-series-ℂ`）．
- 重み付き ℓ¹ ノルム：$\lvert\zeta\rvert \le \rho \le R$，$c \ge 0$，すべての $n$ で $c\lVert g\rVert_{R,n} \le X$ なら
  すべての $n$ で $c(R-\rho)\lVert q\rVert_{R,n} \le X$（`leq-norm-quotient-series-ℂ`）．
  $R\,\lVert q\rVert_{R,n} \le \lVert g\rVert_{R,n+1} + \lvert\zeta\rvert\lVert q\rVert_{R,n+1}$ と，尾 $\lvert q_m\rvert R^m \to 0$ による．
- $\lVert (z-\zeta)h\rVert_{r,n} \le (r + \lvert\zeta\rvert)\lVert h\rVert_{r,n}$（`leq-norm-mul-linear-series-ℂ`）．
- 形式的 Leibniz：$D^{t+1}((z-\zeta)h) = (z-\zeta)D^{t+1}h + (t+1)D^t h$（`leibniz-mul-linear-series-ℂ`）．
  これから零点の位数が移る：$\zeta$ での位数 $T+1$ は $q$ の位数 $T$ に，$\zeta$ から離れた点での位数は保たれる．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz.Division where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.cartesian-product-types
open import foundation.propositions
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.existential-quantification
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.disjunction

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.nonzero-natural-numbers
open import elementary-number-theory.unit-fractions-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.invertible-elements-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.heyting-fields

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.apartness-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.field-of-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers
open import complex-numbers.multiplicative-inverses-nonzero-complex-numbers

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
open import GelfondSchneider.Analysis.Exponential.Uniqueness
open import GelfondSchneider.Transcendence.Complex
open import GelfondSchneider.Gelfond.Schwarz.Limits
open import GelfondSchneider.Gelfond.Schwarz.Basics
```

</details>

## 係数列の操作

```agda
shift-right-series-ℂ : (ℕ → ℂ lzero) → ℕ → ℂ lzero
shift-right-series-ℂ h zero-ℕ = zero-Commutative-Ring ℂ₀
shift-right-series-ℂ h (succ-ℕ k) = h k

mul-linear-series-ℂ : ℂ lzero → (ℕ → ℂ lzero) → ℕ → ℂ lzero
mul-linear-series-ℂ ζ h k =
  add-ℂ (shift-right-series-ℂ h k) (mul-ℂ (neg-ℂ ζ) (h k))

shift-series-ℂ : (ℕ → ℂ lzero) → ℕ → ℕ → ℂ lzero
shift-series-ℂ g j i = g (succ-ℕ (j +ℕ i))

sum-term-series-ℂ : (ℕ → ℂ lzero) → ℂ lzero → ℕ → ℂ lzero
sum-term-series-ℂ h z n = sum-ℂ₀ n (term-series-ℂ h z)
```

## 値の線形性

```agda
abstract
  is-limit-sum-term-is-value-series-ℂ :
    (h : ℕ → ℂ lzero) (z v : ℂ lzero) → is-value-series-ℂ h z v →
    is-limit-magnitude-sequence-ℂ (sum-term-series-ℂ h z) v
  is-limit-sum-term-is-value-series-ℂ h z v =
    is-limit-htpy-sequence-ℂ (partial-sum-series-ℂ h z) _ v
      ( eq-partial-sum-series-ℂ h z)

  is-value-is-limit-sum-term-series-ℂ :
    (h : ℕ → ℂ lzero) (z v : ℂ lzero) →
    is-limit-magnitude-sequence-ℂ (sum-term-series-ℂ h z) v →
    is-value-series-ℂ h z v
  is-value-is-limit-sum-term-series-ℂ h z v =
    is-limit-htpy-sequence-ℂ _ (partial-sum-series-ℂ h z) v
      ( λ n → inv (eq-partial-sum-series-ℂ h z n))

  is-value-htpy-series-ℂ :
    (h h' : ℕ → ℂ lzero) (z v : ℂ lzero) → ((k : ℕ) → h k ＝ h' k) →
    is-value-series-ℂ h z v → is-value-series-ℂ h' z v
  is-value-htpy-series-ℂ h h' z v K H =
    is-value-is-limit-sum-term-series-ℂ h' z v
      ( is-limit-htpy-sequence-ℂ (sum-term-series-ℂ h z) _ v
        ( λ n →
          htpy-sum-ℕ-Commutative-Ring ℂ₀ n
            ( λ k →
              ap (λ x → mul-ℂ x (power-Commutative-Ring ℂ₀ k z)) (K k)))
        ( is-limit-sum-term-is-value-series-ℂ h z v H))

  is-value-add-series-ℂ :
    (h h' : ℕ → ℂ lzero) (z v v' : ℂ lzero) →
    is-value-series-ℂ h z v → is-value-series-ℂ h' z v' →
    is-value-series-ℂ (λ k → add-ℂ (h k) (h' k)) z (add-ℂ v v')
  is-value-add-series-ℂ h h' z v v' H H' =
    is-value-is-limit-sum-term-series-ℂ _ z _
      ( is-limit-htpy-sequence-ℂ _ _ _
        ( λ n →
          ( inv (add-sum-ℕ-Commutative-Ring ℂ₀ n _ _)) ∙
          ( htpy-sum-ℕ-Commutative-Ring ℂ₀ n
            ( λ k →
              inv (right-distributive-mul-add-Commutative-Ring ℂ₀ (h k) (h' k) _))))
        ( is-limit-add-sequence-ℂ _ _ v v'
          ( is-limit-sum-term-is-value-series-ℂ h z v H)
          ( is-limit-sum-term-is-value-series-ℂ h' z v' H')))

  is-value-left-mul-series-ℂ :
    (c : ℂ lzero) (h : ℕ → ℂ lzero) (z v : ℂ lzero) →
    is-value-series-ℂ h z v →
    is-value-series-ℂ (λ k → mul-ℂ c (h k)) z (mul-ℂ c v)
  is-value-left-mul-series-ℂ c h z v H =
    is-value-is-limit-sum-term-series-ℂ _ z _
      ( is-limit-htpy-sequence-ℂ _ _ _
        ( λ n →
          ( left-mul-sum-ℕ-Commutative-Ring ℂ₀ n c _) ∙
          ( htpy-sum-ℕ-Commutative-Ring ℂ₀ n
            ( λ k → inv (associative-mul-Commutative-Ring ℂ₀ c (h k) _))))
        ( is-limit-left-mul-sequence-ℂ c _ v
          ( is-limit-sum-term-is-value-series-ℂ h z v H)))

  eq-term-succ-series-ℂ :
    (a z : ℂ lzero) (i : ℕ) →
    mul-ℂ a (power-Commutative-Ring ℂ₀ (succ-ℕ i) z) ＝
    mul-ℂ z (mul-ℂ a (power-Commutative-Ring ℂ₀ i z))
  eq-term-succ-series-ℂ a z i =
    ( ap (mul-ℂ a) (power-succ-Commutative-Ring ℂ₀ i z)) ∙
    ( inv (associative-mul-Commutative-Ring ℂ₀ a _ z)) ∙
    ( commutative-mul-Commutative-Ring ℂ₀ _ z)

  sum-term-shift-right-series-ℂ :
    (h : ℕ → ℂ lzero) (z : ℂ lzero) (n : ℕ) →
    sum-term-series-ℂ (shift-right-series-ℂ h) z (succ-ℕ n) ＝
    mul-ℂ z (sum-term-series-ℂ h z n)
  sum-term-shift-right-series-ℂ h z zero-ℕ =
    ( left-unit-law-add-Commutative-Ring ℂ₀ _) ∙
    ( left-zero-law-mul-Commutative-Ring ℂ₀ _) ∙
    ( inv (right-zero-law-mul-Commutative-Ring ℂ₀ z))
  sum-term-shift-right-series-ℂ h z (succ-ℕ n) =
    ( ap-add-Commutative-Ring ℂ₀
      ( sum-term-shift-right-series-ℂ h z n)
      ( eq-term-succ-series-ℂ (h n) z n)) ∙
    ( inv (left-distributive-mul-add-Commutative-Ring ℂ₀ z _ _))

  is-value-shift-right-series-ℂ :
    (h : ℕ → ℂ lzero) (z v : ℂ lzero) → is-value-series-ℂ h z v →
    is-value-series-ℂ (shift-right-series-ℂ h) z (mul-ℂ z v)
  is-value-shift-right-series-ℂ h z v H =
    is-value-is-limit-sum-term-series-ℂ _ z _
      ( is-limit-is-limit-succ-sequence-ℂ _ _
        ( is-limit-htpy-sequence-ℂ
          ( λ n → mul-ℂ z (sum-term-series-ℂ h z n))
          ( _)
          ( _)
          ( λ n → inv (sum-term-shift-right-series-ℂ h z n))
          ( is-limit-left-mul-sequence-ℂ z _ v
            ( is-limit-sum-term-is-value-series-ℂ h z v H))))

  is-value-mul-linear-series-ℂ :
    (ζ : ℂ lzero) (h : ℕ → ℂ lzero) (z v : ℂ lzero) →
    is-value-series-ℂ h z v →
    is-value-series-ℂ (mul-linear-series-ℂ ζ h) z
      ( mul-ℂ (add-ℂ z (neg-ℂ ζ)) v)
  is-value-mul-linear-series-ℂ ζ h z v H =
    is-limit-eq-sequence-ℂ _ _ _
      ( inv (right-distributive-mul-add-Commutative-Ring ℂ₀ z (neg-ℂ ζ) v))
      ( is-value-add-series-ℂ _ _ z _ _
        ( is-value-shift-right-series-ℂ h z v H)
        ( is-value-left-mul-series-ℂ (neg-ℂ ζ) h z v H))
```

### 先頭の項を取り出す

$h$ の値が $v$，$(h_{i+1})_i$ の値が $u$ なら $v = h_0 + z u$．

```agda
abstract
  sum-term-cons-series-ℂ :
    (h : ℕ → ℂ lzero) (z : ℂ lzero) (n : ℕ) →
    sum-term-series-ℂ h z (succ-ℕ n) ＝
    add-ℂ (h 0) (mul-ℂ z (sum-term-series-ℂ (λ i → h (succ-ℕ i)) z n))
  sum-term-cons-series-ℂ h z n =
    ( cons-sum-ℕ-Commutative-Ring ℂ₀ n (term-series-ℂ h z)) ∙
    ( ap-add-Commutative-Ring ℂ₀
      ( right-unit-law-mul-Commutative-Ring ℂ₀ (h 0))
      ( ( htpy-sum-ℕ-Commutative-Ring ℂ₀ n
          ( λ i → eq-term-succ-series-ℂ (h (succ-ℕ i)) z i)) ∙
        ( inv (left-mul-sum-ℕ-Commutative-Ring ℂ₀ n z _))))

  eq-value-cons-series-ℂ :
    (h : ℕ → ℂ lzero) (z v u : ℂ lzero) →
    is-value-series-ℂ h z v →
    is-value-series-ℂ (λ i → h (succ-ℕ i)) z u →
    v ＝ add-ℂ (h 0) (mul-ℂ z u)
  eq-value-cons-series-ℂ h z v u H H' =
    eq-limit-sequence-ℂ (λ n → sum-term-series-ℂ h z (succ-ℕ n)) v _
      ( is-limit-succ-sequence-ℂ _ v
        ( is-limit-sum-term-is-value-series-ℂ h z v H))
      ( is-limit-htpy-sequence-ℂ
        ( λ n →
          add-ℂ (h 0)
            ( mul-ℂ z (sum-term-series-ℂ (λ i → h (succ-ℕ i)) z n)))
        ( _)
        ( _)
        ( λ n → inv (sum-term-cons-series-ℂ h z n))
        ( is-limit-add-sequence-ℂ (λ _ → h 0) _ (h 0) _
          ( is-limit-constant-sequence-ℂ (h 0))
          ( is-limit-left-mul-sequence-ℂ z _ u
            ( is-limit-sum-term-is-value-series-ℂ _ z u H'))))

  eq-add-neg-ℂ : (a b : ℂ lzero) → a ＝ add-ℂ (add-ℂ a b) (neg-ℂ b)
  eq-add-neg-ℂ a b =
    inv
      ( ( associative-add-Commutative-Ring ℂ₀ a b (neg-ℂ b)) ∙
        ( ap (add-ℂ a) (right-inverse-law-add-Commutative-Ring ℂ₀ b)) ∙
        ( right-unit-law-add-Commutative-Ring ℂ₀ a))
```

## 商の係数列

```agda
module _
  (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (ζ : ℂ lzero)
  where

  abstract
    is-entire-shift-series-ℂ :
      (j : ℕ) → is-entire-series-ℂ (shift-series-ℂ g j)
    is-entire-shift-series-ℂ j R =
      map-trunc-Prop
        ( λ (M , K) →
          ( M ,
            λ i →
              transitive-leq-ℝ _ _ _
                ( K (succ-ℕ (j +ℕ i)))
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-magnitude-ℂ _)
                  ( transitive-leq-ℝ _ _ _
                    ( leq-eq-ℝ
                      ( inv (power-real-ℕ (succ-ℕ (j +ℕ i)) (succ-ℕ R))))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-real-ℕ
                        ( transitive-leq-ℕ _ _ _
                          ( tr
                            ( λ m →
                              leq-ℕ
                                ( exp-ℕ (succ-ℕ R) (i +ℕ succ-ℕ j))
                                ( exp-ℕ (succ-ℕ R) (succ-ℕ m)))
                            ( commutative-add-ℕ i j)
                            ( refl-leq-ℕ _))
                          ( transitive-leq-ℕ _ _ _
                            ( leq-exp-add-exponent-ℕ R (succ-ℕ j) i)
                            ( preserves-leq-base-exp-ℕ i R (succ-ℕ R)
                              ( succ-leq-ℕ R)))))
                      ( leq-eq-ℝ (power-real-ℕ i R)))))))
        ( Hg (succ-ℕ R))

  value-shift-series-ℂ : (j : ℕ) → has-value-series-ℂ (shift-series-ℂ g j) ζ
  value-shift-series-ℂ j =
    value-is-entire-series-ℂ _ (is-entire-shift-series-ℂ j) ζ

  quotient-series-ℂ : ℕ → ℂ lzero
  quotient-series-ℂ j = pr1 (value-shift-series-ℂ j)

  is-value-quotient-series-ℂ :
    (j : ℕ) →
    is-value-series-ℂ (shift-series-ℂ g j) ζ (quotient-series-ℂ j)
  is-value-quotient-series-ℂ j = pr2 (value-shift-series-ℂ j)

  abstract
    eq-succ-quotient-series-ℂ :
      (j : ℕ) →
      quotient-series-ℂ j ＝
      add-ℂ (g (succ-ℕ j)) (mul-ℂ ζ (quotient-series-ℂ (succ-ℕ j)))
    eq-succ-quotient-series-ℂ j =
      eq-value-cons-series-ℂ (shift-series-ℂ g j) ζ _ _
        ( is-value-quotient-series-ℂ j)
        ( is-value-htpy-series-ℂ
          ( shift-series-ℂ g (succ-ℕ j))
          ( λ i → shift-series-ℂ g j (succ-ℕ i))
          ( ζ)
          ( _)
          ( λ i → ap (λ m → g (succ-ℕ m)) (left-successor-law-add-ℕ j i))
          ( is-value-quotient-series-ℂ (succ-ℕ j)))

    eq-zero-quotient-series-ℂ :
      is-value-series-ℂ g ζ zero-ℂ →
      zero-ℂ ＝ add-ℂ (g 0) (mul-ℂ ζ (quotient-series-ℂ 0))
    eq-zero-quotient-series-ℂ H0 =
      eq-value-cons-series-ℂ g ζ zero-ℂ _ H0
        ( is-value-htpy-series-ℂ
          ( shift-series-ℂ g 0)
          ( λ i → g (succ-ℕ i))
          ( ζ)
          ( _)
          ( λ i → ap (λ m → g (succ-ℕ m)) (left-unit-law-add-ℕ i))
          ( is-value-quotient-series-ℂ 0))

    eq-mul-linear-quotient-series-ℂ :
      is-value-series-ℂ g ζ zero-ℂ →
      (k : ℕ) → g k ＝ mul-linear-series-ℂ ζ quotient-series-ℂ k
    eq-mul-linear-quotient-series-ℂ H0 zero-ℕ =
      ( eq-add-neg-ℂ (g 0) (mul-ℂ ζ (quotient-series-ℂ 0))) ∙
      ( ap-add-Commutative-Ring ℂ₀
        ( inv (eq-zero-quotient-series-ℂ H0) ∙ inv eq-zero-heyting-field-ℂ)
        ( inv (left-negative-law-mul-Commutative-Ring ℂ₀ ζ _)))
    eq-mul-linear-quotient-series-ℂ H0 (succ-ℕ k) =
      ( eq-add-neg-ℂ (g (succ-ℕ k)) (mul-ℂ ζ (quotient-series-ℂ (succ-ℕ k)))) ∙
      ( ap-add-Commutative-Ring ℂ₀
        ( inv (eq-succ-quotient-series-ℂ k))
        ( inv (left-negative-law-mul-Commutative-Ring ℂ₀ ζ _)))
```

### 商は整函数型

$\lvert\zeta\rvert \le S$，$B = R + S + 1$，$R'' = 2B$ での $g$ の上界 $M$ を使うと
$R''^{j+1}\lvert q_j\rvert \le \sum_i M (1/2)^i \le 2M$ なので $\lvert q_j\rvert R^j \le 2M$．

```agda
  abstract
    leq-bound-quotient-series-ℂ :
      (R S M : ℕ) → leq-ℝ (magnitude-ℂ ζ) (real-ℕ S) →
      type-Prop
        ( bound-entire-prop-series-ℂ g
          ( succ-ℕ (R +ℕ S) +ℕ succ-ℕ (R +ℕ S))
          ( M)) →
      (j : ℕ) →
      leq-ℝ
        ( magnitude-ℂ (quotient-series-ℂ j) *ℝ power-ℝ j (real-ℕ R))
        ( real-ℕ (M +ℕ M))
    leq-bound-quotient-series-ℂ R S M |ζ|≤S K j =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (add-real-ℕ M M))
          ( leq-mul-magnitude-limit-sequence-ℂ
            ( partial-sum-series-ℂ (shift-series-ℂ g j) ζ)
            ( quotient-series-ℂ j)
            ( is-value-quotient-series-ℂ j)
            ( c)
            ( real-ℕ M +ℝ real-ℕ M)
            ( partial-bound)))
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (commutative-mul-ℝ _ _))
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( nonnegative-magnitude-ℂ (quotient-series-ℂ j))
            ( power-ineq)))
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      B R'' : ℕ
      B = succ-ℕ (R +ℕ S)
      R'' = B +ℕ B
      c : ℝ⁰⁺ lzero
      c = power-ℝ⁰⁺ (succ-ℕ j) (nonnegative-real-ℕ R'')
      power-ineq :
        leq-ℝ (power-ℝ j (real-ℕ R)) (power-ℝ (succ-ℕ j) (real-ℕ R''))
      power-ineq =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (inv (power-real-ℕ (succ-ℕ j) R'')))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-real-ℕ
              ( transitive-leq-ℕ _ _ _
                ( leq-mul-ℕ (B +ℕ (R +ℕ S)) (exp-ℕ R'' j))
                ( preserves-leq-base-exp-ℕ j R R''
                  ( transitive-leq-ℕ R B R''
                    ( leq-add-ℕ B B)
                    ( transitive-leq-ℕ R (R +ℕ S) B
                      ( succ-leq-ℕ _)
                      ( leq-add-ℕ R S))))))
            ( leq-eq-ℝ (power-real-ℕ j R)))
      |ζ|≤half : leq-ℝ (magnitude-ℂ ζ) (one-half-ℝ *ℝ real-ℕ R'')
      |ζ|≤half =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (inv (eq-one-half-double-real-ℕ B)))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-real-ℕ
              ( transitive-leq-ℕ S (R +ℕ S) B
                ( succ-leq-ℕ _)
                ( leq-add-ℕ' S R)))
            ( |ζ|≤S))
      term-bound :
        (i : ℕ) →
        leq-ℝ
          ( real-ℝ⁰⁺ c *ℝ
            norm-term-series-ℂ (shift-series-ℂ g j) (magnitude-ℂ ζ) i)
          ( real-ℕ M *ℝ power-ℝ i one-half-ℝ)
      term-bound i =
        chain-of-inequalities
          real-ℝ⁰⁺ c *ℝ (G *ℝ power-ℝ i (magnitude-ℂ ζ))
          ≤ real-ℝ⁰⁺ c *ℝ (G *ℝ (H *ℝ P))
            by
              preserves-leq-left-mul-ℝ⁰⁺ c
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-magnitude-ℂ _)
                  ( transitive-leq-ℝ _ _ _
                    ( leq-eq-ℝ (distributive-power-mul-ℝ i))
                    ( preserves-leq-power-real-ℝ⁰⁺ i
                      ( nonnegative-magnitude-ℂ ζ)
                      ( mul-ℝ⁰⁺
                        ( nonnegative-real-ℚ⁺ one-half-ℚ⁺)
                        ( nonnegative-real-ℕ R''))
                      ( |ζ|≤half))))
          ≤ H *ℝ (G *ℝ (real-ℝ⁰⁺ c *ℝ P))
            by
              leq-eq-ℝ
                ( ( left-swap-mul-ℝ _ G _) ∙
                  ( ap-mul-ℝ refl (left-swap-mul-ℝ _ H P)) ∙
                  ( left-swap-mul-ℝ G H _))
          ≤ H *ℝ real-ℕ M
            by
              preserves-leq-left-mul-ℝ⁰⁺
                ( power-ℝ⁰⁺ i (nonnegative-real-ℚ⁺ one-half-ℚ⁺))
                ( transitive-leq-ℝ _ _ _
                  ( K (succ-ℕ (j +ℕ i)))
                  ( leq-eq-ℝ
                    ( ap-mul-ℝ
                      ( refl)
                      ( ( inv (distributive-power-add-ℝ (succ-ℕ j) i)) ∙
                        ( ap
                          ( λ m → power-ℝ m (real-ℕ R''))
                          ( left-successor-law-add-ℕ j i))))))
          ≤ real-ℕ M *ℝ H
            by leq-eq-ℝ (commutative-mul-ℝ _ _)
        where
        G H P : ℝ lzero
        G = magnitude-ℂ (g (succ-ℕ (j +ℕ i)))
        H = power-ℝ i one-half-ℝ
        P = power-ℝ i (real-ℕ R'')
      partial-bound :
        (n : ℕ) →
        leq-ℝ
          ( real-ℝ⁰⁺ c *ℝ
            magnitude-ℂ (partial-sum-series-ℂ (shift-series-ℂ g j) ζ n))
          ( real-ℕ M +ℝ real-ℕ M)
      partial-bound n =
        chain-of-inequalities
          real-ℝ⁰⁺ c *ℝ
          magnitude-ℂ (partial-sum-series-ℂ (shift-series-ℂ g j) ζ n)
          ≤ real-ℝ⁰⁺ c *ℝ
            sum-ℝ₀ n (norm-term-series-ℂ (shift-series-ℂ g j) (magnitude-ℂ ζ))
            by
              preserves-leq-left-mul-ℝ⁰⁺ c
                ( transitive-leq-ℝ _ _ _
                  ( leq-eq-ℝ
                    ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
                      ( magnitude-term-series-ℂ (shift-series-ℂ g j) ζ)))
                  ( transitive-leq-ℝ _ _ _
                    ( triangle-inequality-sum-ℕ-ℂ n _)
                    ( leq-eq-ℝ
                      ( ap magnitude-ℂ
                        ( eq-partial-sum-series-ℂ (shift-series-ℂ g j) ζ n)))))
          ≤ sum-ℝ₀ n
              ( λ i →
                real-ℝ⁰⁺ c *ℝ
                norm-term-series-ℂ (shift-series-ℂ g j) (magnitude-ℂ ζ) i)
            by leq-eq-ℝ (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n _ _)
          ≤ sum-ℝ₀ n (λ i → real-ℕ M *ℝ power-ℝ i one-half-ℝ)
            by preserves-leq-sum-ℕ-ℝ n _ _ (λ i _ → term-bound i)
          ≤ real-ℕ M +ℝ real-ℕ M
            by leq-sum-geometric-one-half-ℝ n (nonnegative-real-ℕ M)

    is-entire-quotient-series-ℂ : is-entire-series-ℂ quotient-series-ℂ
    is-entire-quotient-series-ℂ R =
      rec-trunc-Prop
        ( ∃ ℕ (bound-entire-prop-series-ℂ quotient-series-ℂ R))
        ( λ (S , |ζ|≤S) →
          map-trunc-Prop
            ( λ (M , K) →
              ( M +ℕ M , leq-bound-quotient-series-ℂ R S M |ζ|≤S K))
            ( Hg (succ-ℕ (R +ℕ S) +ℕ succ-ℕ (R +ℕ S))))
        ( exists-leq-natural-ℝ (magnitude-ℂ ζ))
```

### 商のノルムの評価

```agda
abstract
  leq-cons-sum-ℕ-ℝ :
    (n : ℕ) (a : ℕ → ℝ lzero) → ((k : ℕ) → is-nonnegative-ℝ (a k)) →
    leq-ℝ (sum-ℝ₀ n (λ k → a (succ-ℕ k))) (sum-ℝ₀ (succ-ℕ n) a)
  leq-cons-sum-ℕ-ℝ n a H =
    tr
      ( leq-ℝ (sum-ℝ₀ n (λ k → a (succ-ℕ k))))
      ( inv (cons-sum-ℕ-Commutative-Ring ℝ₀ n a))
      ( leq-right-add-real-ℝ⁰⁺ _ (a 0 , H 0))

module _
  (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (ζ : ℂ lzero)
  where

  private
    q : ℕ → ℂ lzero
    q = quotient-series-ℂ g Hg ζ

  abstract
    leq-magnitude-quotient-series-ℂ :
      (k : ℕ) →
      leq-ℝ
        ( magnitude-ℂ (q k))
        ( magnitude-ℂ (g (succ-ℕ k)) +ℝ
          magnitude-ℂ ζ *ℝ magnitude-ℂ (q (succ-ℕ k)))
    leq-magnitude-quotient-series-ℂ k =
      transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (ap-add-ℝ refl (distributive-magnitude-mul-ℂ ζ _)))
        ( transitive-leq-ℝ _ _ _
          ( triangle-inequality-magnitude-ℂ _ _)
          ( leq-eq-ℝ
            ( ap magnitude-ℂ (eq-succ-quotient-series-ℂ g Hg ζ k))))

    leq-step-norm-quotient-series-ℂ :
      (R : ℝ⁰⁺ lzero) (n : ℕ) →
      leq-ℝ
        ( real-ℝ⁰⁺ R *ℝ sum-ℝ₀ n (norm-term-series-ℂ q (real-ℝ⁰⁺ R)))
        ( sum-ℝ₀ (succ-ℕ n) (norm-term-series-ℂ g (real-ℝ⁰⁺ R)) +ℝ
          magnitude-ℂ ζ *ℝ
          sum-ℝ₀ (succ-ℕ n) (norm-term-series-ℂ q (real-ℝ⁰⁺ R)))
    leq-step-norm-quotient-series-ℂ R n =
      chain-of-inequalities
        Rr *ℝ sum-ℝ₀ n b
        ≤ sum-ℝ₀ n (λ k → Rr *ℝ b k)
          by leq-eq-ℝ (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n Rr b)
        ≤ sum-ℝ₀ n (λ k → a (succ-ℕ k) +ℝ magnitude-ℂ ζ *ℝ b (succ-ℕ k))
          by preserves-leq-sum-ℕ-ℝ n _ _ (λ k _ → term-ineq k)
        ≤ sum-ℝ₀ n (λ k → a (succ-ℕ k)) +ℝ
          magnitude-ℂ ζ *ℝ sum-ℝ₀ n (λ k → b (succ-ℕ k))
          by
            leq-eq-ℝ
              ( ( add-sum-ℕ-Commutative-Ring ℝ₀ n _ _) ∙
                ( ap-add-ℝ
                  ( refl)
                  ( inv (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n _ _))))
        ≤ sum-ℝ₀ (succ-ℕ n) a +ℝ magnitude-ℂ ζ *ℝ sum-ℝ₀ (succ-ℕ n) b
          by
            preserves-leq-add-ℝ
              ( leq-cons-sum-ℕ-ℝ n a
                ( is-nonnegative-norm-term-series-ℂ g R))
              ( preserves-leq-left-mul-ℝ⁰⁺
                ( nonnegative-magnitude-ℂ ζ)
                ( leq-cons-sum-ℕ-ℝ n b
                  ( is-nonnegative-norm-term-series-ℂ q R)))
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      Rr : ℝ lzero
      Rr = real-ℝ⁰⁺ R
      a b : ℕ → ℝ lzero
      a = norm-term-series-ℂ g Rr
      b = norm-term-series-ℂ q Rr
      term-ineq :
        (k : ℕ) →
        leq-ℝ (Rr *ℝ b k) (a (succ-ℕ k) +ℝ magnitude-ℂ ζ *ℝ b (succ-ℕ k))
      term-ineq k =
        chain-of-inequalities
          Rr *ℝ b k
          ≤ magnitude-ℂ (q k) *ℝ power-ℝ (succ-ℕ k) Rr
            by
              leq-eq-ℝ
                ( ( left-swap-mul-ℝ Rr _ _) ∙
                  ( ap-mul-ℝ refl (inv (power-succ-ℝ' k Rr))))
          ≤ ( magnitude-ℂ (g (succ-ℕ k)) +ℝ
              magnitude-ℂ ζ *ℝ magnitude-ℂ (q (succ-ℕ k))) *ℝ
            power-ℝ (succ-ℕ k) Rr
            by
              preserves-leq-right-mul-ℝ⁰⁺
                ( power-ℝ⁰⁺ (succ-ℕ k) R)
                ( leq-magnitude-quotient-series-ℂ k)
          ≤ a (succ-ℕ k) +ℝ magnitude-ℂ ζ *ℝ b (succ-ℕ k)
            by
              leq-eq-ℝ
                ( ( right-distributive-mul-add-ℝ _ _ _) ∙
                  ( ap-add-ℝ refl (associative-mul-ℝ _ _ _)))

  module _
    (ρ R : ℝ lzero) (|ζ|≤ρ : leq-ℝ (magnitude-ℂ ζ) ρ) (ρ≤R : leq-ℝ ρ R)
    (c : ℝ⁰⁺ lzero) (X : ℝ lzero)
    (K : (n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g R n) X)
    where

    private
      s : ℝ lzero
      s = magnitude-ℂ ζ

      R⁰⁺ : ℝ⁰⁺ lzero
      R⁰⁺ =
        ( R ,
          transitive-leq-ℝ _ _ _ ρ≤R
            ( transitive-leq-ℝ _ _ _ |ζ|≤ρ (is-nonnegative-magnitude-ℂ ζ)))

      Q : ℕ → ℝ lzero
      Q m = sum-ℝ₀ m (norm-term-series-ℂ q R)

      t : ℕ → ℝ lzero
      t = norm-term-series-ℂ q R

      Q⁰⁺ : ℕ → ℝ⁰⁺ lzero
      Q⁰⁺ m =
        ( Q m ,
          is-nonnegative-sum-ℕ-ℝ m _ (is-nonnegative-norm-term-series-ℂ q R⁰⁺))

      d⁰⁺ : ℝ⁰⁺ lzero
      d⁰⁺ = nonnegative-diff-leq-ℝ (transitive-leq-ℝ _ _ _ ρ≤R |ζ|≤ρ)

      open inequality-reasoning-Large-Poset ℝ-Large-Poset

    abstract
      leq-tail-norm-quotient-series-ℂ :
        (m : ℕ) →
        leq-ℝ
          ( real-ℝ⁰⁺ c *ℝ ((R -ℝ s) *ℝ Q m))
          ( X +ℝ real-ℝ⁰⁺ c *ℝ (s *ℝ t m))
      leq-tail-norm-quotient-series-ℂ m =
        transitive-leq-ℝ _ _ _
          ( leq-transpose-right-add-ℝ _ _ _
            ( chain-of-inequalities
              real-ℝ⁰⁺ c *ℝ (R *ℝ Q m)
              ≤ real-ℝ⁰⁺ c *ℝ
                ( sum-ℝ₀ (succ-ℕ m) (norm-term-series-ℂ g R) +ℝ s *ℝ Q (succ-ℕ m))
                by
                  preserves-leq-left-mul-ℝ⁰⁺ c
                    ( leq-step-norm-quotient-series-ℂ R⁰⁺ m)
              ≤ real-ℝ⁰⁺ c *ℝ sum-ℝ₀ (succ-ℕ m) (norm-term-series-ℂ g R) +ℝ
                real-ℝ⁰⁺ c *ℝ (s *ℝ Q (succ-ℕ m))
                by leq-eq-ℝ (left-distributive-mul-add-ℝ _ _ _)
              ≤ X +ℝ real-ℝ⁰⁺ c *ℝ (s *ℝ Q (succ-ℕ m))
                by
                  preserves-leq-right-add-ℝ _ _ _
                    ( tr
                      ( λ x → leq-ℝ (real-ℝ⁰⁺ c *ℝ x) X)
                      ( eq-partial-norm-series-ℂ g R (succ-ℕ m))
                      ( K (succ-ℕ m)))
              ≤ ( X +ℝ real-ℝ⁰⁺ c *ℝ (s *ℝ t m)) +ℝ
                real-ℝ⁰⁺ c *ℝ (s *ℝ Q m)
                by
                  leq-eq-ℝ
                    ( ( ap-add-ℝ
                        ( refl)
                        ( ( ap-mul-ℝ refl (left-distributive-mul-add-ℝ s _ _)) ∙
                          ( left-distributive-mul-add-ℝ _ _ _) ∙
                          ( commutative-add-ℝ _ _))) ∙
                      ( inv (associative-add-ℝ _ _ _)))))
          ( leq-eq-ℝ
            ( ( ap-mul-ℝ refl (right-distributive-mul-diff-ℝ R s (Q m))) ∙
              ( left-distributive-mul-diff-ℝ _ _ _)))

      leq-norm-quotient-series-ℂ :
        (n : ℕ) →
        leq-ℝ
          ( (real-ℝ⁰⁺ c *ℝ (R -ℝ ρ)) *ℝ partial-norm-series-ℂ q R n)
          ( X)
      leq-norm-quotient-series-ℂ n =
        transitive-leq-ℝ _ _ _
          ( rec-trunc-Prop
            ( leq-prop-ℝ (real-ℝ⁰⁺ c *ℝ ((R -ℝ s) *ℝ Q n)) X)
            ( λ (N , R≤N) →
              rec-trunc-Prop
                ( leq-prop-ℝ (real-ℝ⁰⁺ c *ℝ ((R -ℝ s) *ℝ Q n)) X)
                ( λ (M , KM) →
                  saturated-leq-mul-ℝ
                    ( c *ℝ⁰⁺ (nonnegative-magnitude-ℂ ζ *ℝ⁰⁺ nonnegative-real-ℕ M))
                    ( _)
                    ( X)
                    ( λ δ →
                      let
                        (m , n≤m , H≤δ) = small-power-one-half-ℝ δ n
                      in
                        chain-of-inequalities
                          real-ℝ⁰⁺ c *ℝ ((R -ℝ s) *ℝ Q n)
                          ≤ real-ℝ⁰⁺ c *ℝ ((R -ℝ s) *ℝ Q m)
                            by
                              preserves-leq-left-mul-ℝ⁰⁺ c
                                ( preserves-leq-left-mul-ℝ⁰⁺ d⁰⁺
                                  ( leq-upper-sum-ℕ-ℝ n m _
                                    ( is-nonnegative-norm-term-series-ℂ q R⁰⁺)
                                    ( n≤m)))
                          ≤ X +ℝ real-ℝ⁰⁺ c *ℝ (s *ℝ t m)
                            by leq-tail-norm-quotient-series-ℂ m
                          ≤ X +ℝ
                            real-ℝ⁰⁺ c *ℝ (s *ℝ (real-ℕ M *ℝ real-ℚ⁺ δ))
                            by
                              preserves-leq-left-add-ℝ X _ _
                                ( preserves-leq-left-mul-ℝ⁰⁺ c
                                  ( preserves-leq-left-mul-ℝ⁰⁺
                                    ( nonnegative-magnitude-ℂ ζ)
                                    ( transitive-leq-ℝ _ _ _
                                      ( preserves-leq-left-mul-ℝ⁰⁺
                                        ( nonnegative-real-ℕ M)
                                        ( H≤δ))
                                      ( leq-geometric-norm-term-series-ℂ
                                        q R⁰⁺ N M R≤N KM m))))
                          ≤ X +ℝ
                            real-ℚ⁺ δ *ℝ
                            (real-ℝ⁰⁺ c *ℝ (s *ℝ real-ℕ M))
                            by
                              leq-eq-ℝ
                                ( ap-add-ℝ
                                  ( refl)
                                  ( ( ap-mul-ℝ
                                      ( refl)
                                      ( inv (associative-mul-ℝ _ _ _))) ∙
                                    ( inv (associative-mul-ℝ _ _ _)) ∙
                                    ( commutative-mul-ℝ _ _)))))
                ( is-entire-quotient-series-ℂ g Hg ζ (N +ℕ N)))
            ( exists-leq-natural-ℝ R))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-left-mul-ℝ⁰⁺ c
              ( preserves-leq-right-mul-ℝ⁰⁺ (Q⁰⁺ n)
                ( reverses-leq-left-diff-ℝ R |ζ|≤ρ)))
            ( leq-eq-ℝ
              ( ( associative-mul-ℝ _ _ _) ∙
                ( ap-mul-ℝ refl
                  ( ap-mul-ℝ refl (eq-partial-norm-series-ℂ q R n))))))
```

## $(z - \zeta)h$ のノルム

```agda
abstract
  eq-norm-shift-right-series-ℂ :
    (h : ℕ → ℂ lzero) (r : ℝ lzero) (n : ℕ) →
    sum-ℝ₀ (succ-ℕ n) (norm-term-series-ℂ (shift-right-series-ℂ h) r) ＝
    r *ℝ sum-ℝ₀ n (norm-term-series-ℂ h r)
  eq-norm-shift-right-series-ℂ h r n =
    ( cons-sum-ℕ-Commutative-Ring ℝ₀ n
      ( norm-term-series-ℂ (shift-right-series-ℂ h) r)) ∙
    ( ap-add-ℝ
      ( ( ap (λ x → x *ℝ power-ℝ 0 r) magnitude-zero-ℂ₀) ∙
        ( left-zero-law-mul-Commutative-Ring ℝ₀ _))
      ( ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
          ( λ k →
            ( ap-mul-ℝ refl (power-succ-ℝ' k r)) ∙
            ( inv (left-swap-mul-ℝ r _ _)))) ∙
        ( inv (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n r _)))) ∙
    ( left-unit-law-add-Commutative-Ring ℝ₀ _)

  leq-norm-shift-right-series-ℂ :
    (h : ℕ → ℂ lzero) (r : ℝ⁰⁺ lzero) (n : ℕ) →
    leq-ℝ
      ( sum-ℝ₀ n (norm-term-series-ℂ (shift-right-series-ℂ h) (real-ℝ⁰⁺ r)))
      ( real-ℝ⁰⁺ r *ℝ sum-ℝ₀ n (norm-term-series-ℂ h (real-ℝ⁰⁺ r)))
  leq-norm-shift-right-series-ℂ h r zero-ℕ =
    leq-eq-ℝ (inv (right-zero-law-mul-Commutative-Ring ℝ₀ (real-ℝ⁰⁺ r)))
  leq-norm-shift-right-series-ℂ h r (succ-ℕ n) =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-left-mul-ℝ⁰⁺ r
        ( leq-upper-sum-ℕ-ℝ n (succ-ℕ n) _
          ( is-nonnegative-norm-term-series-ℂ h r)
          ( succ-leq-ℕ n)))
      ( leq-eq-ℝ (eq-norm-shift-right-series-ℂ h (real-ℝ⁰⁺ r) n))

  leq-norm-term-mul-linear-series-ℂ :
    (ζ : ℂ lzero) (h : ℕ → ℂ lzero) (r : ℝ⁰⁺ lzero) (k : ℕ) →
    leq-ℝ
      ( norm-term-series-ℂ (mul-linear-series-ℂ ζ h) (real-ℝ⁰⁺ r) k)
      ( norm-term-series-ℂ (shift-right-series-ℂ h) (real-ℝ⁰⁺ r) k +ℝ
        magnitude-ℂ ζ *ℝ norm-term-series-ℂ h (real-ℝ⁰⁺ r) k)
  leq-norm-term-mul-linear-series-ℂ ζ h r k =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ
        ( ( right-distributive-mul-add-ℝ _ _ _) ∙
          ( ap-add-ℝ refl (associative-mul-ℝ _ _ _))))
      ( preserves-leq-right-mul-ℝ⁰⁺
        ( power-ℝ⁰⁺ k r)
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ap-add-ℝ
              ( refl)
              ( ( distributive-magnitude-mul-ℂ (neg-ℂ ζ) (h k)) ∙
                ( ap-mul-ℝ (magnitude-neg-ℂ ζ) refl))))
          ( triangle-inequality-magnitude-ℂ _ _)))

  leq-norm-mul-linear-series-ℂ :
    (ζ : ℂ lzero) (h : ℕ → ℂ lzero) (r : ℝ⁰⁺ lzero) (n : ℕ) →
    leq-ℝ
      ( partial-norm-series-ℂ (mul-linear-series-ℂ ζ h) (real-ℝ⁰⁺ r) n)
      ( (real-ℝ⁰⁺ r +ℝ magnitude-ℂ ζ) *ℝ
        partial-norm-series-ℂ h (real-ℝ⁰⁺ r) n)
  leq-norm-mul-linear-series-ℂ ζ h r n =
    chain-of-inequalities
      partial-norm-series-ℂ (mul-linear-series-ℂ ζ h) R n
      ≤ sum-ℝ₀ n (norm-term-series-ℂ (mul-linear-series-ℂ ζ h) R)
        by leq-eq-ℝ (eq-partial-norm-series-ℂ _ R n)
      ≤ sum-ℝ₀ n (λ k → A k +ℝ s *ℝ B k)
        by
          preserves-leq-sum-ℕ-ℝ n _ _
            ( λ k _ → leq-norm-term-mul-linear-series-ℂ ζ h r k)
      ≤ sum-ℝ₀ n A +ℝ s *ℝ sum-ℝ₀ n B
        by
          leq-eq-ℝ
            ( ( add-sum-ℕ-Commutative-Ring ℝ₀ n _ _) ∙
              ( ap-add-ℝ refl (inv (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n _ _))))
      ≤ R *ℝ sum-ℝ₀ n B +ℝ s *ℝ sum-ℝ₀ n B
        by preserves-leq-right-add-ℝ _ _ _ (leq-norm-shift-right-series-ℂ h r n)
      ≤ (R +ℝ s) *ℝ partial-norm-series-ℂ h R n
        by
          leq-eq-ℝ
            ( ( inv (right-distributive-mul-add-ℝ _ _ _)) ∙
              ( ap-mul-ℝ refl (inv (eq-partial-norm-series-ℂ h R n))))
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset
    R s : ℝ lzero
    R = real-ℝ⁰⁺ r
    s = magnitude-ℂ ζ
    A B : ℕ → ℝ lzero
    A = norm-term-series-ℂ (shift-right-series-ℂ h) R
    B = norm-term-series-ℂ h R
```

## 形式的 Leibniz 則

```agda
abstract
  eq-one-complex-ℕ : complex-ℕ 1 ＝ one-Commutative-Ring ℂ₀
  eq-one-complex-ℕ =
    ( ap complex-ℝ (eq-sim-ℝ (sim-raise-ℝ lzero one-ℝ))) ∙
    ( preserves-one-hom-Commutative-Ring
      ( ℝ₀)
      ( ℂ₀)
      ( hom-ring-complex-ℝ lzero))

  left-mul-one-complex-ℕ : (x : ℂ lzero) → mul-ℂ (complex-ℕ 1) x ＝ x
  left-mul-one-complex-ℕ x =
    ( ap (λ e → mul-ℂ e x) eq-one-complex-ℕ) ∙
    ( left-unit-law-mul-Commutative-Ring ℂ₀ x)

  complex-succ-ℕ :
    (n : ℕ) → complex-ℕ (succ-ℕ n) ＝ add-ℂ (complex-ℕ n) (complex-ℕ 1)
  complex-succ-ℕ n =
    ( ap complex-ℝ (inv (add-real-ℕ n 1))) ∙
    ( inv (add-complex-ℝ (real-ℕ n) (real-ℕ 1)))

  right-mul-complex-succ-ℕ :
    (n : ℕ) (x : ℂ lzero) →
    mul-ℂ (complex-ℕ (succ-ℕ n)) x ＝ add-ℂ (mul-ℂ (complex-ℕ n) x) x
  right-mul-complex-succ-ℕ n x =
    ( ap (λ e → mul-ℂ e x) (complex-succ-ℕ n)) ∙
    ( right-distributive-mul-add-Commutative-Ring ℂ₀ _ _ x) ∙
    ( ap (add-ℂ (mul-ℂ (complex-ℕ n) x)) (left-mul-one-complex-ℕ x))

  derivative-htpy-series-ℂ :
    (h h' : ℕ → ℂ lzero) → ((k : ℕ) → h k ＝ h' k) →
    (k : ℕ) → derivative-series-ℂ h k ＝ derivative-series-ℂ h' k
  derivative-htpy-series-ℂ h h' K k =
    ap (mul-ℂ (complex-ℕ (succ-ℕ k))) (K (succ-ℕ k))

  iterated-derivative-htpy-series-ℂ :
    (t : ℕ) (h h' : ℕ → ℂ lzero) → ((k : ℕ) → h k ＝ h' k) →
    (k : ℕ) →
    iterated-derivative-series-ℂ t h k ＝ iterated-derivative-series-ℂ t h' k
  iterated-derivative-htpy-series-ℂ zero-ℕ h h' K = K
  iterated-derivative-htpy-series-ℂ (succ-ℕ t) h h' K =
    derivative-htpy-series-ℂ _ _ (iterated-derivative-htpy-series-ℂ t h h' K)

  derivative-add-series-ℂ :
    (h h' : ℕ → ℂ lzero) (k : ℕ) →
    derivative-series-ℂ (λ i → add-ℂ (h i) (h' i)) k ＝
    add-ℂ (derivative-series-ℂ h k) (derivative-series-ℂ h' k)
  derivative-add-series-ℂ h h' k =
    left-distributive-mul-add-Commutative-Ring ℂ₀ _ _ _

  derivative-left-mul-series-ℂ :
    (c : ℂ lzero) (h : ℕ → ℂ lzero) (k : ℕ) →
    derivative-series-ℂ (λ i → mul-ℂ c (h i)) k ＝
    mul-ℂ c (derivative-series-ℂ h k)
  derivative-left-mul-series-ℂ c h k =
    left-swap-mul-Commutative-Ring ℂ₀ _ c _

  leibniz-step-ℂ :
    (e a m x y : ℂ lzero) → mul-ℂ e x ＝ add-ℂ a x →
    mul-ℂ e (add-ℂ x (mul-ℂ m y)) ＝ add-ℂ (add-ℂ a (mul-ℂ m (mul-ℂ e y))) x
  leibniz-step-ℂ e a m x y p =
    ( left-distributive-mul-add-Commutative-Ring ℂ₀ e x _) ∙
    ( ap-add-Commutative-Ring ℂ₀ p (left-swap-mul-Commutative-Ring ℂ₀ e m y)) ∙
    ( right-swap-add-Commutative-Ring ℂ₀ a x _)

  derivative-mul-linear-series-ℂ :
    (ζ : ℂ lzero) (h : ℕ → ℂ lzero) (k : ℕ) →
    derivative-series-ℂ (mul-linear-series-ℂ ζ h) k ＝
    add-ℂ (mul-linear-series-ℂ ζ (derivative-series-ℂ h) k) (h k)
  derivative-mul-linear-series-ℂ ζ h zero-ℕ =
    leibniz-step-ℂ (complex-ℕ 1) (zero-Commutative-Ring ℂ₀) (neg-ℂ ζ) (h 0) (h 1)
      ( ( left-mul-one-complex-ℕ (h 0)) ∙
        ( inv (left-unit-law-add-Commutative-Ring ℂ₀ (h 0))))
  derivative-mul-linear-series-ℂ ζ h (succ-ℕ k) =
    leibniz-step-ℂ
      ( complex-ℕ (succ-ℕ (succ-ℕ k)))
      ( mul-ℂ (complex-ℕ (succ-ℕ k)) (h (succ-ℕ k)))
      ( neg-ℂ ζ)
      ( h (succ-ℕ k))
      ( h (succ-ℕ (succ-ℕ k)))
      ( right-mul-complex-succ-ℕ (succ-ℕ k) (h (succ-ℕ k)))

  leibniz-mul-linear-series-ℂ :
    (ζ : ℂ lzero) (h : ℕ → ℂ lzero) (t k : ℕ) →
    iterated-derivative-series-ℂ (succ-ℕ t) (mul-linear-series-ℂ ζ h) k ＝
    add-ℂ
      ( mul-linear-series-ℂ ζ (iterated-derivative-series-ℂ (succ-ℕ t) h) k)
      ( mul-ℂ (complex-ℕ (succ-ℕ t)) (iterated-derivative-series-ℂ t h k))
  leibniz-mul-linear-series-ℂ ζ h zero-ℕ k =
    ( derivative-mul-linear-series-ℂ ζ h k) ∙
    ( ap (add-ℂ _) (inv (left-mul-one-complex-ℕ (h k))))
  leibniz-mul-linear-series-ℂ ζ h (succ-ℕ t) k =
    ( derivative-htpy-series-ℂ _ _ (leibniz-mul-linear-series-ℂ ζ h t) k) ∙
    ( derivative-add-series-ℂ _ _ k) ∙
    ( ap-add-Commutative-Ring ℂ₀
      ( derivative-mul-linear-series-ℂ ζ Dh k)
      ( derivative-left-mul-series-ℂ _ _ k)) ∙
    ( associative-add-Commutative-Ring ℂ₀ _ _ _) ∙
    ( ap
      ( add-ℂ _)
      ( inv
        ( ( right-mul-complex-succ-ℕ (succ-ℕ t) (Dh k)) ∙
          ( commutative-add-Commutative-Ring ℂ₀ _ _))))
    where
    Dh : ℕ → ℂ lzero
    Dh = iterated-derivative-series-ℂ (succ-ℕ t) h
```

## 零点の位数の移り方

```agda
abstract
  cancel-invertible-ℂ :
    (u a : ℂ lzero) → is-invertible-element-Commutative-Ring ℂ₀ u →
    zero-ℂ ＝ mul-ℂ u a → a ＝ zero-ℂ
  cancel-invertible-ℂ u a H p =
    ( inv (left-unit-law-mul-Commutative-Ring ℂ₀ a)) ∙
    ( ap
      ( λ x → mul-ℂ x a)
      ( inv (is-left-inverse-inv-is-invertible-element-Commutative-Ring ℂ₀ H))) ∙
    ( associative-mul-Commutative-Ring ℂ₀ _ u a) ∙
    ( ap (mul-ℂ _) (inv p ∙ inv eq-zero-heyting-field-ℂ)) ∙
    ( right-zero-law-mul-Commutative-Ring ℂ₀ _) ∙
    ( eq-zero-heyting-field-ℂ)

  is-invertible-complex-succ-ℕ :
    (n : ℕ) →
    is-invertible-element-Commutative-Ring ℂ₀ (complex-ℕ (succ-ℕ n))
  is-invertible-complex-succ-ℕ n =
    is-invertible-is-nonzero-ℂ
      ( complex-ℕ (succ-ℕ n))
      ( inl-disjunction
        ( apart-le-ℝ'
          ( is-positive-real-ℝ⁺ (positive-real-ℕ⁺ (succ-nonzero-ℕ' n)))))

  eq-add-mul-zero-ℂ :
    (a c : ℂ lzero) → add-ℂ a (mul-ℂ c zero-ℂ) ＝ a
  eq-add-mul-zero-ℂ a c =
    ( ap
      ( add-ℂ a)
      ( ( ap (mul-ℂ c) (inv eq-zero-heyting-field-ℂ)) ∙
        ( right-zero-law-mul-Commutative-Ring ℂ₀ c))) ∙
    ( right-unit-law-add-Commutative-Ring ℂ₀ a)

  eq-mul-diff-self-add-ℂ :
    (ζ a b : ℂ lzero) → add-ℂ (mul-ℂ (add-ℂ ζ (neg-ℂ ζ)) a) b ＝ b
  eq-mul-diff-self-add-ℂ ζ a b =
    ( ap
      ( λ x → add-ℂ x b)
      ( ( ap (λ x → mul-ℂ x a) (right-inverse-law-add-Commutative-Ring ℂ₀ ζ)) ∙
        ( left-zero-law-mul-Commutative-Ring ℂ₀ a))) ∙
    ( left-unit-law-add-Commutative-Ring ℂ₀ b)

module _
  (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (ζ : ℂ lzero)
  (H0 : is-value-series-ℂ g ζ zero-ℂ)
  where

  private
    q : ℕ → ℂ lzero
    q = quotient-series-ℂ g Hg ζ

    Hq : is-entire-series-ℂ q
    Hq = is-entire-quotient-series-ℂ g Hg ζ

    value-D : (t : ℕ) (z : ℂ lzero) →
      has-value-series-ℂ (iterated-derivative-series-ℂ t q) z
    value-D t =
      value-is-entire-series-ℂ _ (is-entire-iterated-derivative-series-ℂ t q Hq)

    v : ℕ → ℂ lzero → ℂ lzero
    v t z = pr1 (value-D t z)

  abstract
    eq-value-zero-quotient-series-ℂ :
      (z y : ℂ lzero) → is-value-series-ℂ g z y →
      y ＝ mul-ℂ (add-ℂ z (neg-ℂ ζ)) (v 0 z)
    eq-value-zero-quotient-series-ℂ z y H =
      eq-value-series-ℂ g z y _ H
        ( is-value-htpy-series-ℂ (mul-linear-series-ℂ ζ q) g z _
          ( λ k → inv (eq-mul-linear-quotient-series-ℂ g Hg ζ H0 k))
          ( is-value-mul-linear-series-ℂ ζ q z _ (pr2 (value-D 0 z))))

    eq-value-succ-quotient-series-ℂ :
      (t : ℕ) (z y : ℂ lzero) →
      is-value-series-ℂ (iterated-derivative-series-ℂ (succ-ℕ t) g) z y →
      y ＝
      add-ℂ
        ( mul-ℂ (add-ℂ z (neg-ℂ ζ)) (v (succ-ℕ t) z))
        ( mul-ℂ (complex-ℕ (succ-ℕ t)) (v t z))
    eq-value-succ-quotient-series-ℂ t z y H =
      eq-value-series-ℂ _ z y _ H
        ( is-value-htpy-series-ℂ _ _ z _
          ( λ k →
            ( inv (leibniz-mul-linear-series-ℂ ζ q t k)) ∙
            ( iterated-derivative-htpy-series-ℂ (succ-ℕ t) _ g
              ( λ i → inv (eq-mul-linear-quotient-series-ℂ g Hg ζ H0 i))
              ( k)))
          ( is-value-add-series-ℂ _ _ z _ _
            ( is-value-mul-linear-series-ℂ ζ _ z _ (pr2 (value-D (succ-ℕ t) z)))
            ( is-value-left-mul-series-ℂ _ _ z _ (pr2 (value-D t z)))))

    eq-zero-value-quotient-apart-series-ℂ :
      (z : ℂ lzero) → apart-ℂ z ζ → (T : ℕ) →
      vanishes-to-order-series-ℂ g z T →
      (k : ℕ) → le-ℕ k T → v k z ＝ zero-ℂ
    eq-zero-value-quotient-apart-series-ℂ z A T V zero-ℕ k<T =
      cancel-invertible-ℂ _ _
        ( pr2 (apart-heyting-field-iff-apart-ℂ z ζ) A)
        ( eq-value-zero-quotient-series-ℂ z zero-ℂ (V 0 k<T))
    eq-zero-value-quotient-apart-series-ℂ z A T V (succ-ℕ k) k<T =
      cancel-invertible-ℂ _ _
        ( pr2 (apart-heyting-field-iff-apart-ℂ z ζ) A)
        ( ( eq-value-succ-quotient-series-ℂ k z zero-ℂ (V (succ-ℕ k) k<T)) ∙
          ( ap
            ( add-ℂ _)
            ( ap
              ( mul-ℂ (complex-ℕ (succ-ℕ k)))
              ( eq-zero-value-quotient-apart-series-ℂ z A T V k
                ( transitive-le-ℕ k (succ-ℕ k) T (succ-le-ℕ k) k<T)))) ∙
          ( eq-add-mul-zero-ℂ _ _))

    vanishes-quotient-apart-series-ℂ :
      (z : ℂ lzero) → apart-ℂ z ζ → (T : ℕ) →
      vanishes-to-order-series-ℂ g z T →
      vanishes-to-order-series-ℂ q z T
    vanishes-quotient-apart-series-ℂ z A T V k k<T =
      tr
        ( is-value-series-ℂ (iterated-derivative-series-ℂ k q) z)
        ( eq-zero-value-quotient-apart-series-ℂ z A T V k k<T)
        ( pr2 (value-D k z))

    vanishes-quotient-center-series-ℂ :
      (T : ℕ) → vanishes-to-order-series-ℂ g ζ (succ-ℕ T) →
      vanishes-to-order-series-ℂ q ζ T
    vanishes-quotient-center-series-ℂ T V k k<T =
      tr
        ( is-value-series-ℂ (iterated-derivative-series-ℂ k q) ζ)
        ( cancel-invertible-ℂ _ _
          ( is-invertible-complex-succ-ℕ k)
          ( ( eq-value-succ-quotient-series-ℂ k ζ zero-ℂ (V (succ-ℕ k) k<T)) ∙
            ( eq-mul-diff-self-add-ℂ ζ _ _)))
        ( pr2 (value-D k ζ))
```

## 参考文献

- 冪級数の割り算（STRUCTURE.md §4.2）— $g(\zeta) = 0$ のとき $q_j = \sum_i \zeta^i g_{j+1+i}$
  で $g = (z-\zeta)q$，$\lVert q\rVert_R \le \lVert g\rVert_R/(R-\lvert\zeta\rvert)$，形式的 Leibniz による零点の位数の移り方
  （`quotient-series-ℂ`，`eq-mul-linear-quotient-series-ℂ`，`leq-norm-quotient-series-ℂ`，
  `leibniz-mul-linear-series-ℂ`，`vanishes-quotient-apart-series-ℂ`，`vanishes-quotient-center-series-ℂ`）．
  自前の構成で，特定の文献には依っていない．尾を $(1/2)^m$ で抑える議論と $c$ 倍の形も自前．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/heyting-fields`（`apart-Heyting-Field` は差が可逆であること），
  `complex-numbers/multiplicative-inverses-nonzero-complex-numbers`（`is-invertible-is-nonzero-ℂ`），
  `complex-numbers/apartness-complex-numbers`，`complex-numbers/addition-complex-numbers`（`add-complex-ℝ`），
  `complex-numbers/magnitude-complex-numbers`（`magnitude-neg-ℂ`），
  `commutative-algebra/invertible-elements-commutative-rings`．
