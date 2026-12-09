# 係数の写像と多項式の演算

可換環 $R, S$ と写像 $f : R \to S$（$f(0) = 0$）について，
係数を写す写像 `map-polynomial-Commutative-Ring`（`GelfondSchneider.Polynomials.MapCoefficients`）が
多項式の和・積・1 を保つことを示す．

- $f$ が和を保てば，係数の写像も和を保つ．
- $f$ が和と積を保てば，係数の写像も積を保つ（積の係数 $\sum_{i + j = n} a_i b_j$ を $f$ で写す）．
- $f$ が $1$ を保てば，係数の写像も $1$ を保つ．

さらに，評価 `ev-polynomial-Commutative-Ring` と組み合わせて，
「係数を写してから $x$ で評価する」写像が和・積・1 を保つことを示す．
また，定数多項式 $1$ の値が $1$ であることも示す．

```agda
module GelfondSchneider.Polynomials.Evaluation.MapPolynomial where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.function-extensionality

open import elementary-number-theory.natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.commutative-semirings
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.sums-of-finite-families-of-elements-commutative-semirings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-semirings
open import commutative-algebra.polynomials-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.MapCoefficients
open import GelfondSchneider.Polynomials.Evaluation.Sums
```

</details>

## 和

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  (f+ :
    (x y : type-Commutative-Ring R) →
    f (add-Commutative-Ring R x y) ＝ add-Commutative-Ring S (f x) (f y))
  where

  preserves-add-map-polynomial-Commutative-Ring :
    (p q : polynomial-Commutative-Ring R) →
    map-polynomial-Commutative-Ring R S f f0
      ( add-polynomial-Commutative-Ring R p q) ＝
    add-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0 p)
      ( map-polynomial-Commutative-Ring R S f f0 q)
  preserves-add-map-polynomial-Commutative-Ring p q =
    eq-polynomial-Commutative-Ring S
      ( ap
        ( formal-power-series-coefficients-Commutative-Semiring)
        ( eq-htpy (λ n → f+ _ _)))

  preserves-add-ev-map-polynomial-Commutative-Ring :
    (p q : polynomial-Commutative-Ring R) (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0
        ( add-polynomial-Commutative-Ring R p q))
      ( x) ＝
    add-Commutative-Ring S
      ( ev-polynomial-Commutative-Ring S
        ( map-polynomial-Commutative-Ring R S f f0 p)
        ( x))
      ( ev-polynomial-Commutative-Ring S
        ( map-polynomial-Commutative-Ring R S f f0 q)
        ( x))
  preserves-add-ev-map-polynomial-Commutative-Ring p q x =
    ( ap
      ( λ r → ev-polynomial-Commutative-Ring S r x)
      ( preserves-add-map-polynomial-Commutative-Ring p q)) ∙
    ( interchange-ev-add-polynomial-Commutative-Ring S _ _ x)
```

## 積

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  (f+ :
    (x y : type-Commutative-Ring R) →
    f (add-Commutative-Ring R x y) ＝ add-Commutative-Ring S (f x) (f y))
  (f* :
    (x y : type-Commutative-Ring R) →
    f (mul-Commutative-Ring R x y) ＝ mul-Commutative-Ring S (f x) (f y))
  where

  preserves-mul-map-polynomial-Commutative-Ring :
    (p q : polynomial-Commutative-Ring R) →
    map-polynomial-Commutative-Ring R S f f0
      ( mul-polynomial-Commutative-Ring R p q) ＝
    mul-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0 p)
      ( map-polynomial-Commutative-Ring R S f f0 q)
  preserves-mul-map-polynomial-Commutative-Ring p q =
    eq-polynomial-Commutative-Ring S
      ( ap
        ( formal-power-series-coefficients-Commutative-Semiring)
        ( eq-htpy
          ( λ n →
            ( preserves-sum-finite-additive-map-Commutative-Semiring
              ( commutative-semiring-Commutative-Ring R)
              ( commutative-semiring-Commutative-Ring S)
              ( f)
              ( f0)
              ( f+)
              ( _)
              ( _)) ∙
            ( htpy-sum-finite-Commutative-Semiring
              ( commutative-semiring-Commutative-Ring S)
              ( _)
              ( λ _ → f* _ _)))))

  preserves-mul-ev-map-polynomial-Commutative-Ring :
    (p q : polynomial-Commutative-Ring R) (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0
        ( mul-polynomial-Commutative-Ring R p q))
      ( x) ＝
    mul-Commutative-Ring S
      ( ev-polynomial-Commutative-Ring S
        ( map-polynomial-Commutative-Ring R S f f0 p)
        ( x))
      ( ev-polynomial-Commutative-Ring S
        ( map-polynomial-Commutative-Ring R S f f0 q)
        ( x))
  preserves-mul-ev-map-polynomial-Commutative-Ring p q x =
    ( ap
      ( λ r → ev-polynomial-Commutative-Ring S r x)
      ( preserves-mul-map-polynomial-Commutative-Ring p q)) ∙
    ( interchange-ev-mul-polynomial-Commutative-Ring S _ _ x)
```

## 1

```agda
module _
  {l : Level} (S : Commutative-Ring l)
  where

  ev-one-polynomial-Commutative-Ring :
    (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S (one-polynomial-Commutative-Ring S) x ＝
    one-Commutative-Ring S
  ev-one-polynomial-Commutative-Ring x =
    ( eq-ev-polynomial-degree-bound-Commutative-Semiring
      ( one-polynomial-Commutative-Ring S)
      ( x)
      ( 1)
      ( λ where
        (succ-ℕ n) _ → refl)) ∙
    ( compute-sum-one-element-Commutative-Semiring
      ( commutative-semiring-Commutative-Ring S)
      ( term-ev-formal-power-series-Commutative-Semiring
          ( formal-power-series-polynomial-Commutative-Semiring
            ( one-polynomial-Commutative-Ring S))
          ( x) ∘
        nat-Fin 1)) ∙
    ( left-unit-law-mul-Commutative-Ring S _)

module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  (f1 : f (one-Commutative-Ring R) ＝ one-Commutative-Ring S)
  where

  preserves-one-map-polynomial-Commutative-Ring :
    map-polynomial-Commutative-Ring R S f f0
      ( one-polynomial-Commutative-Ring R) ＝
    one-polynomial-Commutative-Ring S
  preserves-one-map-polynomial-Commutative-Ring =
    eq-polynomial-Commutative-Ring S
      ( ap
        ( formal-power-series-coefficients-Commutative-Semiring)
        ( eq-htpy
          ( λ where
            zero-ℕ → f1
            (succ-ℕ n) → f0)))

  preserves-one-ev-map-polynomial-Commutative-Ring :
    (x : type-Commutative-Ring S) →
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring R S f f0
        ( one-polynomial-Commutative-Ring R))
      ( x) ＝
    one-Commutative-Ring S
  preserves-one-ev-map-polynomial-Commutative-Ring x =
    ( ap
      ( λ r → ev-polynomial-Commutative-Ring S r x)
      ( preserves-one-map-polynomial-Commutative-Ring)) ∙
    ( ev-one-polynomial-Commutative-Ring S x)
```

## 参考文献

- agda-unimath, *Polynomials in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-rings.html
  — `interchange-ev-add-polynomial-Commutative-Ring`，`interchange-ev-mul-polynomial-Commutative-Ring`
  （値の写像が和・積を保つこと．`preserves-add-ev-map-…`，`preserves-mul-ev-map-…` で使用），`eq-polynomial-Commutative-Ring`．
  ソースで確認．
- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  — `eq-ev-polynomial-degree-bound-Commutative-Semiring`（`ev-one-polynomial-Commutative-Ring` で次数の上界 1 を使う）．ソースで確認．
- agda-unimath, *Convolution of sequences in semirings*,
  https://unimath.github.io/agda-unimath/ring-theory.convolution-sequences-semirings.html
  — 積の係数が $\sum_{i + j = n} a_i b_j$（`finite-type-binary-sum-decomposition-ℕ` 上の和）であること，
  1 の係数がクロネッカーのデルタであること（`preserves-mul-map-…`，`preserves-one-map-…`）．ソースで確認．
- 係数の写像が演算を保つことの証明は自前の構成で，特定の文献には依っていない．
