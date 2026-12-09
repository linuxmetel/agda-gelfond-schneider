# 可換環での有限積

可換環 $R$ の乗法モノイドで，unimath の `product-fin-sequence-type-Commutative-Monoid` を使った
有限積 $\prod_{i < n} f(i)$（`product-fin-sequence-type-Commutative-Ring`）の，薄い API を置く．

- 定数列の積は冪（`product-constant-fin-sequence-type-Commutative-Ring`）
- 因子に $0$ があれば積は $0$（`is-zero-product-fin-sequence-type-Commutative-Ring`）
- 積の分割，項ごとの積との交換（unimath の可換モノイドの補題の言い換え）

```agda
module GelfondSchneider.Sums.Products where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.unit-type
open import foundation.coproduct-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers

open import group-theory.commutative-monoids
open import group-theory.products-of-finite-sequences-of-elements-commutative-monoids

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.coproduct-types
```

</details>

## 定義

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  where

  product-fin-sequence-type-Commutative-Ring :
    (n : ℕ) → (Fin n → type-Commutative-Ring R) → type-Commutative-Ring R
  product-fin-sequence-type-Commutative-Ring =
    product-fin-sequence-type-Commutative-Monoid
      ( multiplicative-commutative-monoid-Commutative-Ring R)
```

## 性質

```agda
  abstract
    product-constant-fin-sequence-type-Commutative-Ring :
      (n : ℕ) (x : type-Commutative-Ring R) →
      product-fin-sequence-type-Commutative-Ring n (λ _ → x) ＝
      power-Commutative-Ring R n x
    product-constant-fin-sequence-type-Commutative-Ring zero-ℕ x = refl
    product-constant-fin-sequence-type-Commutative-Ring (succ-ℕ n) x =
      ( ap
        ( λ y → mul-Commutative-Ring R y x)
        ( product-constant-fin-sequence-type-Commutative-Ring n x)) ∙
      ( inv (power-succ-Commutative-Ring R n x))

    is-zero-product-fin-sequence-type-Commutative-Ring :
      (n : ℕ) (f : Fin n → type-Commutative-Ring R) (i : Fin n) →
      f i ＝ zero-Commutative-Ring R →
      product-fin-sequence-type-Commutative-Ring n f ＝ zero-Commutative-Ring R
    is-zero-product-fin-sequence-type-Commutative-Ring
      (succ-ℕ n) f (inl i) p =
      ( ap
        ( λ y → mul-Commutative-Ring R y (f (inr star)))
        ( is-zero-product-fin-sequence-type-Commutative-Ring n
          ( f ∘ inl-Fin n)
          ( i)
          ( p))) ∙
      ( left-zero-law-mul-Commutative-Ring R (f (inr star)))
    is-zero-product-fin-sequence-type-Commutative-Ring
      (succ-ℕ n) f (inr star) p =
      ( ap
        ( mul-Commutative-Ring R
          ( product-fin-sequence-type-Commutative-Ring n (f ∘ inl-Fin n)))
        ( p)) ∙
      ( right-zero-law-mul-Commutative-Ring R _)

    split-product-fin-sequence-type-Commutative-Ring :
      (n m : ℕ) (f : Fin (n +ℕ m) → type-Commutative-Ring R) →
      product-fin-sequence-type-Commutative-Ring (n +ℕ m) f ＝
      mul-Commutative-Ring R
        ( product-fin-sequence-type-Commutative-Ring n
          ( f ∘ inl-coproduct-Fin n m))
        ( product-fin-sequence-type-Commutative-Ring m
          ( f ∘ inr-coproduct-Fin n m))
    split-product-fin-sequence-type-Commutative-Ring =
      split-product-fin-sequence-type-Commutative-Monoid
        ( multiplicative-commutative-monoid-Commutative-Ring R)

    interchange-product-mul-fin-sequence-type-Commutative-Ring :
      (n : ℕ) (f g : Fin n → type-Commutative-Ring R) →
      product-fin-sequence-type-Commutative-Ring n
        ( λ i → mul-Commutative-Ring R (f i) (g i)) ＝
      mul-Commutative-Ring R
        ( product-fin-sequence-type-Commutative-Ring n f)
        ( product-fin-sequence-type-Commutative-Ring n g)
    interchange-product-mul-fin-sequence-type-Commutative-Ring =
      interchange-product-mul-fin-sequence-type-Commutative-Monoid
        ( multiplicative-commutative-monoid-Commutative-Ring R)
```

## 参考文献

- agda-unimath, *Products of finite sequences of elements in commutative monoids*,
  https://unimath.github.io/agda-unimath/group-theory.products-of-finite-sequences-of-elements-commutative-monoids.html
  （ソース `group-theory/products-of-finite-sequences-of-elements-commutative-monoids.lagda.md`）
  — `product-fin-sequence-type-Commutative-Monoid`，`split-product-…`，`interchange-product-mul-…`．
- agda-unimath, *Commutative rings* — `multiplicative-commutative-monoid-Commutative-Ring`．
- agda-unimath, *Powers of elements in commutative rings* — `power-succ-Commutative-Ring`
  （`product-constant-fin-sequence-type-Commutative-Ring`）．
- 定数列の積と零因子の補題の証明（項数についての帰納法）は自前の構成で，特定の文献には依っていない．
