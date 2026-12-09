# 多項式の値の写像は環準同型

`GelfondSchneider.Polynomials.Multivariate` の整数係数多項式の値の写像 `ev-integer-polynomial` が，
和・積・1 を保つこと（環準同型であること）を示す．

補助モジュール：
- `GelfondSchneider.Polynomials.Evaluation.Sums`：0 と和を保つ写像は有限和を保つ．
- `GelfondSchneider.Polynomials.Evaluation.MapPolynomial`：係数の写像が多項式の和・積・1 を保つこと（評価と組み合わせた形も）．

```agda
module GelfondSchneider.Polynomials.Evaluation where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.ring-of-integers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Polynomials.Evaluation.MapPolynomial
```

</details>

変数の個数 $n$ についての帰納法で示す．

- $n = 0$：値の写像は始対象 $\mathbb{Z}$ からの環準同型なので，和・積・1 を保つ．
- $n + 1$：値の写像は「係数を $n$ 変数での値で写し，最後の変数の値を代入する」もの．
  帰納法の仮定から係数の写像は和（と積，1）を保つので，
  `GelfondSchneider.Polynomials.Evaluation.MapPolynomial` の補題が使える．

```agda
module _
  {l : Level} (S : Commutative-Ring l)
  where

  preserves-add-ev-integer-polynomial :
    (n : ℕ) (a : Fin n → type-Commutative-Ring S) (p q : integer-polynomial n) →
    ev-integer-polynomial S n a
      ( add-Commutative-Ring (integer-polynomial-Commutative-Ring n) p q) ＝
    add-Commutative-Ring S
      ( ev-integer-polynomial S n a p)
      ( ev-integer-polynomial S n a q)
  preserves-add-ev-integer-polynomial zero-ℕ a p q =
    preserves-add-hom-Ring
      ( ℤ-Ring)
      ( ring-Commutative-Ring S)
      ( initial-hom-Ring (ring-Commutative-Ring S))
      { p}
      { q}
  preserves-add-ev-integer-polynomial (succ-ℕ n) a p q =
    preserves-add-ev-map-polynomial-Commutative-Ring
      ( integer-polynomial-Commutative-Ring n)
      ( S)
      ( ev-integer-polynomial S n (a ∘ inl))
      ( ev-zero-integer-polynomial S n (a ∘ inl))
      ( preserves-add-ev-integer-polynomial n (a ∘ inl))
      ( p)
      ( q)
      ( a (inr star))

  preserves-mul-ev-integer-polynomial :
    (n : ℕ) (a : Fin n → type-Commutative-Ring S) (p q : integer-polynomial n) →
    ev-integer-polynomial S n a
      ( mul-Commutative-Ring (integer-polynomial-Commutative-Ring n) p q) ＝
    mul-Commutative-Ring S
      ( ev-integer-polynomial S n a p)
      ( ev-integer-polynomial S n a q)
  preserves-mul-ev-integer-polynomial zero-ℕ a p q =
    preserves-mul-hom-Ring
      ( ℤ-Ring)
      ( ring-Commutative-Ring S)
      ( initial-hom-Ring (ring-Commutative-Ring S))
      { p}
      { q}
  preserves-mul-ev-integer-polynomial (succ-ℕ n) a p q =
    preserves-mul-ev-map-polynomial-Commutative-Ring
      ( integer-polynomial-Commutative-Ring n)
      ( S)
      ( ev-integer-polynomial S n (a ∘ inl))
      ( ev-zero-integer-polynomial S n (a ∘ inl))
      ( preserves-add-ev-integer-polynomial n (a ∘ inl))
      ( preserves-mul-ev-integer-polynomial n (a ∘ inl))
      ( p)
      ( q)
      ( a (inr star))

  preserves-one-ev-integer-polynomial :
    (n : ℕ) (a : Fin n → type-Commutative-Ring S) →
    ev-integer-polynomial S n a
      ( one-Commutative-Ring (integer-polynomial-Commutative-Ring n)) ＝
    one-Commutative-Ring S
  preserves-one-ev-integer-polynomial zero-ℕ a =
    preserves-one-hom-Ring
      ( ℤ-Ring)
      ( ring-Commutative-Ring S)
      ( initial-hom-Ring (ring-Commutative-Ring S))
  preserves-one-ev-integer-polynomial (succ-ℕ n) a =
    preserves-one-ev-map-polynomial-Commutative-Ring
      ( integer-polynomial-Commutative-Ring n)
      ( S)
      ( ev-integer-polynomial S n (a ∘ inl))
      ( ev-zero-integer-polynomial S n (a ∘ inl))
      ( preserves-one-ev-integer-polynomial n (a ∘ inl))
      ( a (inr star))
```

## 参考文献

- agda-unimath, *Homomorphisms of rings*,
  https://unimath.github.io/agda-unimath/ring-theory.homomorphisms-rings.html
  — `preserves-add-hom-Ring`，`preserves-mul-hom-Ring`，`preserves-one-hom-Ring`（$n = 0$ の場合）．
  ソースで確認．
- agda-unimath, *The ring of integers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.ring-of-integers.html
  — `initial-hom-Ring`（$n = 0$ のときの値の写像）．値の定義（`GelfondSchneider.Polynomials.Multivariate`）経由で使用．
- agda-unimath, *Polynomials in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-rings.html
  — `interchange-ev-add-polynomial-Commutative-Ring`，`interchange-ev-mul-polynomial-Commutative-Ring`
  （補助モジュール `Evaluation/MapPolynomial` で使用）．ソースで確認．
- $n$ についての帰納法の組み立ては自前の構成で，特定の文献には依っていない．
- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  — 和については `interchange-ev-add-polynomial-Commutative-Ring` がすでにある．
