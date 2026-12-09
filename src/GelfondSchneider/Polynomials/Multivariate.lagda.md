# 整数係数の多変数多項式

$n$ 変数の整数係数多項式環 $\mathbb{Z}[x_1, \ldots, x_n]$ を，一変数の多項式環を繰り返して作る．

$$
\mathbb{Z}[x_1, \ldots, x_0] = \mathbb{Z}, \qquad
\mathbb{Z}[x_1, \ldots, x_{n+1}] = \mathbb{Z}[x_1, \ldots, x_n][x_{n+1}]
$$

任意の可換環 $S$ の点 $a : \mathrm{Fin}\,n \to S$ での値も，同じく帰納的に定義する．

- $n = 0$ のとき：始対象としての $\mathbb{Z}$ からの環準同型 $\mathbb{Z} \to S$ で写す．
- $n + 1$ のとき：係数を「最初の $n$ 変数での値」で写し，その一変数多項式に最後の変数の値を代入する．

unimath では $\mathrm{Fin}(n+1) = \mathrm{Fin}\,n + \mathbf{1}$ なので，最後の変数は `inr star` に当たる．

```agda
module GelfondSchneider.Polynomials.Multivariate where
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
open import commutative-algebra.polynomials-commutative-rings

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.MapCoefficients
```

</details>

## 多項式環

```agda
integer-polynomial-Commutative-Ring : ℕ → Commutative-Ring lzero
integer-polynomial-Commutative-Ring zero-ℕ = ℤ-Commutative-Ring
integer-polynomial-Commutative-Ring (succ-ℕ n) =
  commutative-ring-polynomial-Commutative-Ring
    ( integer-polynomial-Commutative-Ring n)

integer-polynomial : ℕ → UU lzero
integer-polynomial n =
  type-Commutative-Ring (integer-polynomial-Commutative-Ring n)

zero-integer-polynomial : (n : ℕ) → integer-polynomial n
zero-integer-polynomial n =
  zero-Commutative-Ring (integer-polynomial-Commutative-Ring n)
```

## 値

値の定義と「零多項式の値は 0」は互いに依存するので，同時に定義する．

```agda
module _
  {l : Level} (S : Commutative-Ring l)
  where

  ev-integer-polynomial :
    (n : ℕ) → (Fin n → type-Commutative-Ring S) →
    integer-polynomial n → type-Commutative-Ring S

  ev-zero-integer-polynomial :
    (n : ℕ) (a : Fin n → type-Commutative-Ring S) →
    ev-integer-polynomial n a (zero-integer-polynomial n) ＝
    zero-Commutative-Ring S

  ev-integer-polynomial zero-ℕ a k =
    map-initial-hom-Ring (ring-Commutative-Ring S) k
  ev-integer-polynomial (succ-ℕ n) a p =
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring
        ( integer-polynomial-Commutative-Ring n)
        ( S)
        ( ev-integer-polynomial n (a ∘ inl))
        ( ev-zero-integer-polynomial n (a ∘ inl))
        ( p))
      ( a (inr star))

  ev-zero-integer-polynomial zero-ℕ a =
    preserves-zero-hom-Ring
      ( ℤ-Ring)
      ( ring-Commutative-Ring S)
      ( initial-hom-Ring (ring-Commutative-Ring S))
  ev-zero-integer-polynomial (succ-ℕ n) a =
    ev-map-zero-polynomial-Commutative-Ring
      ( integer-polynomial-Commutative-Ring n)
      ( S)
      ( ev-integer-polynomial n (a ∘ inl))
      ( ev-zero-integer-polynomial n (a ∘ inl))
      ( a (inr star))
```

## 一変数の場合

$\mathbb{Z}[x]$ は `polynomial-Commutative-Ring ℤ-Commutative-Ring` と定義により一致する．

```agda
module _
  {l : Level} (S : Commutative-Ring l)
  where

  ev-integer-polynomial-one-variable :
    integer-polynomial 1 → type-Commutative-Ring S → type-Commutative-Ring S
  ev-integer-polynomial-one-variable p x =
    ev-integer-polynomial S 1 (λ _ → x) p
```

## 参考文献

- agda-unimath, *The ring of integers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.ring-of-integers.html
  — `ℤ-Commutative-Ring`，`initial-hom-Ring`（ℤ が環の圏の始対象であること）．$n = 0$ のときの値に使用．
- agda-unimath, *Polynomials in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-rings.html
  — `commutative-ring-polynomial-Commutative-Ring`，`ev-polynomial-Commutative-Ring`．
- 多項式環の繰り返し $R[x_1, \ldots, x_{n+1}] = R[x_1, \ldots, x_n][x_{n+1}]$ による多変数多項式環の構成は標準的なもの（たとえば代数学の教科書の多項式環の章）．
  特定の文献の箇所はまだ確認していない（未確認）．
