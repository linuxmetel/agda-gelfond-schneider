# 精度と予算の定数の単調性

`precision-gelfond`（`Gelfond.Approximate.Precision`）で使う，段階 B の定数の単調性と $1$ 以上であること．

| 名前 | 内容 |
|---|---|
| `leq-one-mul-ℕ` | $1 \le x$，$1 \le y \Rightarrow 1 \le xy$ |
| `leq-left-factor-ℕ`，`leq-right-factor-ℕ` | $1 \le a \Rightarrow x \le ax$，$x \le xa$ |
| `preserves-leq-exp-ℕ` | $1 \le x \le x'$，$a \le a' \Rightarrow x^a \le x'^{a'}$ |
| `leq-one-number-of-unknowns-auxiliary` | $1 \le (L+1)^2$ |
| `preserves-leq-interpolation-bound` | $1 \le T$，$m \le m'$，$T \le T' \Rightarrow J(m,T,s) \le J(m',T',s)$ |
| `preserves-leq-interpolation-condition-extrapolation` | $1 \le M \le M'$ のとき，補間の条件の定数は単調 |
| `leq-one-bound-coefficient-auxiliary` | $1 \le U \Rightarrow 1 \le \mathrm{bound}(U,L,T,H)$ |
| `preserves-leq-bound-coefficient-auxiliary` | $1 \le U$ のとき $\mathrm{bound}(U,L,T,H)$ は $T$，$H$ について単調 |
| `leq-one-error-term-approximate` | $1 \le U \Rightarrow 1 \le \mathrm{Err}(T,H)$ |
| `preserves-leq-error-term-approximate` | $1 \le U$ のとき $\mathrm{Err}(T,H)$ は $T$，$H$ について単調 |
| `leq-one-liouville-bound-approximate` | $1 \le (c_0(X+1))^{c_0}$ |
| `preserves-leq-liouville-bound-approximate` | $(c_0(X+1))^{c_0}$ は $X$ について単調 |

```agda
module GelfondSchneider.Gelfond.Approximate.Precision.Monotonicity where
```

<details><summary>Imports</summary>

```agda
open import foundation.identity-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers

open import GelfondSchneider.Gelfond.Definitions
  using
    ( number-of-unknowns-auxiliary
    ; bound-coefficient-auxiliary
    ; number-of-zeros-extrapolation)
open import GelfondSchneider.Gelfond.Approximate.Definitions
  using
    ( interpolation-bound
    ; interpolation-condition-extrapolation
    ; exponent-error-term-approximate
    ; error-base-approximate
    ; error-term-approximate
    ; liouville-bound-approximate)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( concatenate-leq-ℕ
    ; leq-one-exp-ℕ
    ; preserves-leq-exp-base-ℕ
    ; preserves-leq-exp-exponent-ℕ)
```

</details>

## 積と冪の小さな補題

```agda
abstract
  leq-one-mul-ℕ :
    (x y : ℕ) → leq-ℕ 1 x → leq-ℕ 1 y → leq-ℕ 1 (x *ℕ y)
  leq-one-mul-ℕ x y H K = preserves-leq-mul-ℕ 1 x 1 y H K

  leq-left-factor-ℕ : (a x : ℕ) → leq-ℕ 1 a → leq-ℕ x (a *ℕ x)
  leq-left-factor-ℕ a x H =
    concatenate-eq-leq-ℕ {1 *ℕ x} {x} (a *ℕ x)
      ( inv (left-unit-law-mul-ℕ x))
      ( preserves-leq-left-mul-ℕ x 1 a H)

  leq-right-factor-ℕ : (a x : ℕ) → leq-ℕ 1 a → leq-ℕ x (x *ℕ a)
  leq-right-factor-ℕ a x H =
    concatenate-eq-leq-ℕ {x *ℕ 1} {x} (x *ℕ a)
      ( inv (right-unit-law-mul-ℕ x))
      ( preserves-leq-right-mul-ℕ x 1 a H)

  preserves-leq-exp-ℕ :
    (x x' a a' : ℕ) → leq-ℕ 1 x → leq-ℕ x x' → leq-ℕ a a' →
    leq-ℕ (exp-ℕ x a) (exp-ℕ x' a')
  preserves-leq-exp-ℕ x x' a a' H K L =
    concatenate-leq-ℕ (exp-ℕ x a) (exp-ℕ x a') (exp-ℕ x' a')
      ( preserves-leq-exp-exponent-ℕ x a a' H L)
      ( preserves-leq-exp-base-ℕ a' x x' K)

  leq-one-number-of-unknowns-auxiliary :
    (L : ℕ) → leq-ℕ 1 (number-of-unknowns-auxiliary L)
  leq-one-number-of-unknowns-auxiliary L = leq-one-exp-ℕ (succ-ℕ L) 2 star
```

## 補間の定数 $J(m,T,s)$

```agda
abstract
  preserves-leq-interpolation-bound :
    (m m' T T' s : ℕ) → leq-ℕ 1 T → leq-ℕ m m' → leq-ℕ T T' →
    leq-ℕ (interpolation-bound m T s) (interpolation-bound m' T' s)
  preserves-leq-interpolation-bound m m' T T' s H K L =
    preserves-leq-mul-ℕ
      ( m *ℕ T)
      ( m' *ℕ T')
      ( exp-ℕ (2 *ℕ (T *ℕ succ-ℕ s)) (m *ℕ (T *ℕ T)))
      ( exp-ℕ (2 *ℕ (T' *ℕ succ-ℕ s)) (m' *ℕ (T' *ℕ T')))
      ( preserves-leq-mul-ℕ m m' T T' K L)
      ( preserves-leq-exp-ℕ
        ( 2 *ℕ (T *ℕ succ-ℕ s))
        ( 2 *ℕ (T' *ℕ succ-ℕ s))
        ( m *ℕ (T *ℕ T))
        ( m' *ℕ (T' *ℕ T'))
        ( leq-one-mul-ℕ 2 (T *ℕ succ-ℕ s) star
          ( leq-one-mul-ℕ T (succ-ℕ s) H star))
        ( preserves-leq-right-mul-ℕ 2 (T *ℕ succ-ℕ s) (T' *ℕ succ-ℕ s)
          ( preserves-leq-left-mul-ℕ (succ-ℕ s) T T' L))
        ( preserves-leq-mul-ℕ m m' (T *ℕ T) (T' *ℕ T') K
          ( preserves-leq-mul-ℕ T T' T T' L L)))

  preserves-leq-interpolation-condition-extrapolation :
    (M M' s : ℕ) → leq-ℕ 1 M → leq-ℕ M M' →
    leq-ℕ
      ( interpolation-condition-extrapolation M s)
      ( interpolation-condition-extrapolation M' s)
  preserves-leq-interpolation-condition-extrapolation M M' s H K =
    preserves-leq-right-mul-ℕ 2
      ( interpolation-bound M (exp-ℕ M 6) s *ℕ
        exp-ℕ
          ( succ-ℕ (2 *ℕ exp-ℕ M 3))
          ( 2 *ℕ number-of-zeros-extrapolation M))
      ( interpolation-bound M' (exp-ℕ M' 6) s *ℕ
        exp-ℕ
          ( succ-ℕ (2 *ℕ exp-ℕ M' 3))
          ( 2 *ℕ number-of-zeros-extrapolation M'))
      ( preserves-leq-mul-ℕ
        ( interpolation-bound M (exp-ℕ M 6) s)
        ( interpolation-bound M' (exp-ℕ M' 6) s)
        ( exp-ℕ
          ( succ-ℕ (2 *ℕ exp-ℕ M 3))
          ( 2 *ℕ number-of-zeros-extrapolation M))
        ( exp-ℕ
          ( succ-ℕ (2 *ℕ exp-ℕ M' 3))
          ( 2 *ℕ number-of-zeros-extrapolation M'))
        ( preserves-leq-interpolation-bound M M' (exp-ℕ M 6) (exp-ℕ M' 6) s
          ( leq-one-exp-ℕ M 6 H)
          ( K)
          ( preserves-leq-exp-base-ℕ 6 M M' K))
        ( preserves-leq-exp-ℕ
          ( succ-ℕ (2 *ℕ exp-ℕ M 3))
          ( succ-ℕ (2 *ℕ exp-ℕ M' 3))
          ( 2 *ℕ number-of-zeros-extrapolation M)
          ( 2 *ℕ number-of-zeros-extrapolation M')
          ( star)
          ( preserves-leq-right-mul-ℕ 2 (exp-ℕ M 3) (exp-ℕ M' 3)
            ( preserves-leq-exp-base-ℕ 3 M M' K))
          ( preserves-leq-right-mul-ℕ 2
            ( number-of-zeros-extrapolation M)
            ( number-of-zeros-extrapolation M')
            ( preserves-leq-exp-base-ℕ 7 M M' K))))
```

## 係数の上界 $\mathrm{bound}(U,L,T,H)$

```agda
abstract
  leq-one-base-bound-coefficient-auxiliary :
    (U L : ℕ) → leq-ℕ 1 U → leq-ℕ 1 (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3))
  leq-one-base-bound-coefficient-auxiliary U L H =
    leq-one-mul-ℕ 2 (succ-ℕ L *ℕ exp-ℕ U 3) star
      ( leq-one-mul-ℕ (succ-ℕ L) (exp-ℕ U 3) star (leq-one-exp-ℕ U 3 H))

  leq-one-bound-coefficient-auxiliary :
    (U L T H : ℕ) → leq-ℕ 1 U →
    leq-ℕ 1 (bound-coefficient-auxiliary U L T H)
  leq-one-bound-coefficient-auxiliary U L T H K =
    leq-one-mul-ℕ
      ( exp-ℕ U 5)
      ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T *ℕ
        exp-ℕ U (4 *ℕ (L *ℕ H)))
      ( leq-one-exp-ℕ U 5 K)
      ( leq-one-mul-ℕ
        ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T)
        ( exp-ℕ U (4 *ℕ (L *ℕ H)))
        ( leq-one-exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T
          ( leq-one-base-bound-coefficient-auxiliary U L K))
        ( leq-one-exp-ℕ U (4 *ℕ (L *ℕ H)) K))

  preserves-leq-bound-coefficient-auxiliary :
    (U L T T' H H' : ℕ) → leq-ℕ 1 U → leq-ℕ T T' → leq-ℕ H H' →
    leq-ℕ
      ( bound-coefficient-auxiliary U L T H)
      ( bound-coefficient-auxiliary U L T' H')
  preserves-leq-bound-coefficient-auxiliary U L T T' H H' K P Q =
    preserves-leq-right-mul-ℕ
      ( exp-ℕ U 5)
      ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T *ℕ
        exp-ℕ U (4 *ℕ (L *ℕ H)))
      ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T' *ℕ
        exp-ℕ U (4 *ℕ (L *ℕ H')))
      ( preserves-leq-mul-ℕ
        ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T)
        ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T')
        ( exp-ℕ U (4 *ℕ (L *ℕ H)))
        ( exp-ℕ U (4 *ℕ (L *ℕ H')))
        ( preserves-leq-exp-exponent-ℕ
          ( 2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T T'
          ( leq-one-base-bound-coefficient-auxiliary U L K)
          ( P))
        ( preserves-leq-exp-exponent-ℕ U
          ( 4 *ℕ (L *ℕ H))
          ( 4 *ℕ (L *ℕ H'))
          ( K)
          ( preserves-leq-right-mul-ℕ 4 (L *ℕ H) (L *ℕ H')
            ( preserves-leq-right-mul-ℕ L H H' Q))))
```

## 値の誤差の係数 $\mathrm{Err}(T,H)$

```agda
abstract
  leq-one-error-base-approximate :
    (U G L : ℕ) → leq-ℕ 1 U → leq-ℕ 1 (error-base-approximate U G L)
  leq-one-error-base-approximate U G L H =
    leq-one-mul-ℕ 3 (succ-ℕ L *ℕ (exp-ℕ U 3 *ℕ succ-ℕ G)) star
      ( leq-one-mul-ℕ (succ-ℕ L) (exp-ℕ U 3 *ℕ succ-ℕ G) star
        ( leq-one-mul-ℕ (exp-ℕ U 3) (succ-ℕ G) (leq-one-exp-ℕ U 3 H) star))

  preserves-leq-exponent-error-term-approximate :
    (L T T' H H' : ℕ) → leq-ℕ T T' → leq-ℕ H H' →
    leq-ℕ
      ( exponent-error-term-approximate L T H)
      ( exponent-error-term-approximate L T' H')
  preserves-leq-exponent-error-term-approximate L T T' H H' P Q =
    preserves-leq-add-ℕ
      { T} {T'} {2 *ℕ (L *ℕ H)} {2 *ℕ (L *ℕ H')}
      ( P)
      ( preserves-leq-right-mul-ℕ 2 (L *ℕ H) (L *ℕ H')
        ( preserves-leq-right-mul-ℕ L H H' Q))

  leq-one-error-term-approximate :
    (U G L T H : ℕ) → leq-ℕ 1 U →
    leq-ℕ 1 (error-term-approximate U G L T H)
  leq-one-error-term-approximate U G L T H K =
    leq-one-mul-ℕ 2
      ( succ-ℕ (exponent-error-term-approximate L T H +ℕ U) *ℕ
        exp-ℕ
          ( error-base-approximate U G L)
          ( exponent-error-term-approximate L T H +ℕ 4))
      ( star)
      ( leq-one-mul-ℕ
        ( succ-ℕ (exponent-error-term-approximate L T H +ℕ U))
        ( exp-ℕ
          ( error-base-approximate U G L)
          ( exponent-error-term-approximate L T H +ℕ 4))
        ( star)
        ( leq-one-exp-ℕ
          ( error-base-approximate U G L)
          ( exponent-error-term-approximate L T H +ℕ 4)
          ( leq-one-error-base-approximate U G L K)))

  preserves-leq-error-term-approximate :
    (U G L T T' H H' : ℕ) → leq-ℕ 1 U → leq-ℕ T T' → leq-ℕ H H' →
    leq-ℕ
      ( error-term-approximate U G L T H)
      ( error-term-approximate U G L T' H')
  preserves-leq-error-term-approximate U G L T T' H H' K P Q =
    preserves-leq-right-mul-ℕ 2
      ( succ-ℕ (e +ℕ U) *ℕ exp-ℕ (error-base-approximate U G L) (e +ℕ 4))
      ( succ-ℕ (e' +ℕ U) *ℕ exp-ℕ (error-base-approximate U G L) (e' +ℕ 4))
      ( preserves-leq-mul-ℕ
        ( succ-ℕ (e +ℕ U))
        ( succ-ℕ (e' +ℕ U))
        ( exp-ℕ (error-base-approximate U G L) (e +ℕ 4))
        ( exp-ℕ (error-base-approximate U G L) (e' +ℕ 4))
        ( preserves-leq-add-ℕ {e} {e'} {U} {U} R (refl-leq-ℕ U))
        ( preserves-leq-exp-exponent-ℕ
          ( error-base-approximate U G L)
          ( e +ℕ 4)
          ( e' +ℕ 4)
          ( leq-one-error-base-approximate U G L K)
          ( preserves-leq-add-ℕ {e} {e'} {4} {4} R (refl-leq-ℕ 4))))
    where
    e e' : ℕ
    e = exponent-error-term-approximate L T H
    e' = exponent-error-term-approximate L T' H'

    R : leq-ℕ e e'
    R = preserves-leq-exponent-error-term-approximate L T T' H H' P Q
```

## 近似 Liouville の定数 $(c_0(X+1))^{c_0}$

```agda
abstract
  leq-one-liouville-bound-approximate :
    (c₀ X : ℕ) → leq-ℕ 1 (liouville-bound-approximate c₀ X)
  leq-one-liouville-bound-approximate zero-ℕ X = refl-leq-ℕ 1
  leq-one-liouville-bound-approximate (succ-ℕ c) X =
    leq-one-exp-ℕ (succ-ℕ c *ℕ succ-ℕ X) (succ-ℕ c)
      ( leq-one-mul-ℕ (succ-ℕ c) (succ-ℕ X) star star)

  preserves-leq-liouville-bound-approximate :
    (c₀ X X' : ℕ) → leq-ℕ X X' →
    leq-ℕ
      ( liouville-bound-approximate c₀ X)
      ( liouville-bound-approximate c₀ X')
  preserves-leq-liouville-bound-approximate c₀ X X' H =
    preserves-leq-exp-base-ℕ c₀ (c₀ *ℕ succ-ℕ X) (c₀ *ℕ succ-ℕ X')
      ( preserves-leq-right-mul-ℕ c₀ (succ-ℕ X) (succ-ℕ X') H)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（自然数の初等的な不等式）．定数の式は
  `GelfondSchneider.Gelfond.Approximate.Definitions`（`interpolation-bound`，`error-term-approximate`，
  `liouville-bound-approximate`）と `GelfondSchneider.Gelfond.Definitions`（`bound-coefficient-auxiliary`）による．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-mul-ℕ`，`preserves-leq-left-mul-ℕ`，
  `preserves-leq-right-mul-ℕ`，`preserves-leq-add-ℕ`，`concatenate-eq-leq-ℕ`），
  `elementary-number-theory/exponentiation-natural-numbers`（`exp-ℕ` の定義）．
