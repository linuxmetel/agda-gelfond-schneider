# 多項式の係数を写す

可換環 $R, S$ と，$0$ を $0$ に写す写像 $f : R \to S$ が与えられたとき，
多項式 $\sum_n a_n x^n \in R[x]$ を $\sum_n f(a_n) x^n \in S[x]$ に写す．

$f$ が環準同型である必要はない．この写像は，多変数多項式の評価を帰納的に定義するときに使う．
そこでは $f$ として「一つ少ない変数での評価」を取る．

```agda
module GelfondSchneider.Polynomials.MapCoefficients where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.formal-power-series-commutative-rings
open import commutative-algebra.polynomials-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings
```

</details>

## 形式的冪級数と多項式の係数写像

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  where

  map-formal-power-series-Commutative-Ring :
    formal-power-series-Commutative-Ring R →
    formal-power-series-Commutative-Ring S
  map-formal-power-series-Commutative-Ring
    ( formal-power-series-coefficients-Commutative-Semiring a) =
    formal-power-series-coefficients-Commutative-Semiring (f ∘ a)

  preserves-degree-bound-map-formal-power-series-Commutative-Ring :
    (p : formal-power-series-Commutative-Ring R) (N : ℕ) →
    is-degree-bound-formal-power-series-Commutative-Semiring p N →
    is-degree-bound-formal-power-series-Commutative-Semiring
      ( map-formal-power-series-Commutative-Ring p)
      ( N)
  preserves-degree-bound-map-formal-power-series-Commutative-Ring
    ( formal-power-series-coefficients-Commutative-Semiring a) N H n N≤n =
    ap f (H n N≤n) ∙ f0

  map-polynomial-Commutative-Ring :
    polynomial-Commutative-Ring R → polynomial-Commutative-Ring S
  map-polynomial-Commutative-Ring (p , H) =
    ( map-formal-power-series-Commutative-Ring p ,
      map-trunc-Prop
        ( λ (N , K) →
          ( N ,
            preserves-degree-bound-map-formal-power-series-Commutative-Ring
              p N K))
        ( H))
```

## 係数がすべて 0 の多項式の値は 0

```agda
module _
  {l : Level} (S : Commutative-Ring l)
  where

  ev-polynomial-degree-bound-zero-Commutative-Ring :
    (p : polynomial-Commutative-Ring S) (x : type-Commutative-Ring S) →
    ( (n : ℕ) → leq-ℕ zero-ℕ n →
      is-zero-Commutative-Ring S (coefficient-polynomial-Commutative-Ring S p n)) →
    ev-polynomial-Commutative-Ring S p x ＝ zero-Commutative-Ring S
  ev-polynomial-degree-bound-zero-Commutative-Ring p x H =
    eq-ev-polynomial-degree-bound-Commutative-Semiring p x zero-ℕ H

  ev-zero-polynomial-Commutative-Ring :
    (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S (zero-polynomial-Commutative-Ring S) x ＝
    zero-Commutative-Ring S
  ev-zero-polynomial-Commutative-Ring x =
    ev-polynomial-degree-bound-zero-Commutative-Ring
      ( zero-polynomial-Commutative-Ring S) x (λ n _ → refl)

module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  where

  ev-map-zero-polynomial-Commutative-Ring :
    (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0
        ( zero-polynomial-Commutative-Ring R))
      ( x) ＝
    zero-Commutative-Ring S
  ev-map-zero-polynomial-Commutative-Ring x =
    ev-polynomial-degree-bound-zero-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0
        ( zero-polynomial-Commutative-Ring R))
      ( x)
      ( λ n _ → f0)
```

## 参考文献

- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  — 次数の上界（`is-degree-bound-…`）による多項式の定義と，
  `ev-polynomial-Commutative-Semiring`，`eq-ev-polynomial-degree-bound-Commutative-Semiring`．
  `ev-polynomial-degree-bound-zero-Commutative-Ring` はこれを次数の上界 $0$ で使ったもの．
- agda-unimath, *Formal power series in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.formal-power-series-commutative-semirings.html
  — 係数の列による形式的冪級数の表現（`map-formal-power-series-Commutative-Ring` の定義に使用）．
- 係数写像 `map-polynomial-Commutative-Ring` そのものは自前の構成で，特定の文献には依っていない．
