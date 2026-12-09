# 近似 Liouville：定数の不等式

近似座標系の次元 $d$，大きさ $U \ge 1$，生成元の上界 $G$ と，Siegel の段の定数 $c$（`siegel-liouville-coordinate-data`）から
近似 Liouville 定数 $c_0$ を作り，`approximate-liouville-coordinate-system-ℂ`（`Gelfond.Approximate.Liouville`）で使う自然数の不等式を示す．

$$
W := U(d+1)(G+1),\qquad c_1 := 2(d+1)W,\qquad c_0 := c + c_1,\qquad Z := c_1(X+1).
$$

$B_q := (c(X+1))^c$，$\ell := (c_0(X+1))^{c_0}$，$Y := U(dX+1)(G+1)$（`power-error-base-approximate U G (dX)`）とすると

- $B_q Z^{c_1} \le \ell$（底の単調性と $c + c_1 = c_0$），
- $1 \le \ell$，$(d+1)B_q \le \ell$（$d+1 \le c_1 \le Z \le Z^{c_1}$），
- $2(d+1)\,B_q\,d\,Y^d \le \ell$（$Y \le W(X+1) \le Z$，$2(d+1)d \le c_1 \le Z$，$Z^{d+1} \le Z^{c_1}$），
- $n \le d$ なら $nY^n \le dY^d$（$Y \ge 1$）．

```agda
module GelfondSchneider.Gelfond.Approximate.Liouville.Arithmetic where
```

<details><summary>Imports</summary>

```agda
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers

open import GelfondSchneider.Gelfond.Approximate.Definitions
  using (power-error-base-approximate ; liouville-bound-approximate)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( concatenate-leq-ℕ
    ; left-swap-mul-ℕ
    ; leq-one-exp-ℕ
    ; preserves-leq-exp-base-ℕ
    ; preserves-leq-exp-exponent-ℕ
    ; leq-mul-exp-ℕ
    ; leq-exp-one-ℕ)
```

</details>

## 定数

```agda
base-constant-approximate-liouville : (d U G : ℕ) → ℕ
base-constant-approximate-liouville d U G = U *ℕ (succ-ℕ d *ℕ succ-ℕ G)

extra-constant-approximate-liouville : (d U G : ℕ) → ℕ
extra-constant-approximate-liouville d U G =
  2 *ℕ (succ-ℕ d *ℕ base-constant-approximate-liouville d U G)

constant-approximate-liouville : (c d U G : ℕ) → ℕ
constant-approximate-liouville c d U G =
  c +ℕ extra-constant-approximate-liouville d U G
```

## 小さな補題

```agda
abstract
  leq-mul-left-positive-ℕ :
    (k n : ℕ) → leq-ℕ 1 k → leq-ℕ n (k *ℕ n)
  leq-mul-left-positive-ℕ k n H =
    concatenate-eq-leq-ℕ (k *ℕ n)
      ( inv (left-unit-law-mul-ℕ n))
      ( preserves-leq-left-mul-ℕ n 1 k H)

  leq-mul-right-positive-ℕ :
    (k n : ℕ) → leq-ℕ 1 k → leq-ℕ n (n *ℕ k)
  leq-mul-right-positive-ℕ k n H =
    concatenate-eq-leq-ℕ (n *ℕ k)
      ( inv (right-unit-law-mul-ℕ n))
      ( preserves-leq-right-mul-ℕ n 1 k H)

  leq-one-mul-ℕ :
    (m n : ℕ) → leq-ℕ 1 m → leq-ℕ 1 n → leq-ℕ 1 (m *ℕ n)
  leq-one-mul-ℕ m n H K = preserves-leq-mul-ℕ 1 m 1 n H K

  leq-one-power-error-base-approximate :
    (U G a : ℕ) → leq-ℕ 1 U → leq-ℕ 1 (power-error-base-approximate U G a)
  leq-one-power-error-base-approximate U G a H =
    leq-one-mul-ℕ U (succ-ℕ a *ℕ succ-ℕ G) H
      ( leq-one-mul-ℕ (succ-ℕ a) (succ-ℕ G) star star)

  leq-mul-power-dimension-ℕ :
    (Y n d : ℕ) → leq-ℕ 1 Y → leq-ℕ n d →
    leq-ℕ (n *ℕ exp-ℕ Y n) (d *ℕ exp-ℕ Y d)
  leq-mul-power-dimension-ℕ Y n d H K =
    preserves-leq-mul-ℕ n d (exp-ℕ Y n) (exp-ℕ Y d) K
      ( preserves-leq-exp-exponent-ℕ Y n d H K)
```

## 定数の大きさ

```agda
module _
  (d U G : ℕ) (H : leq-ℕ 1 U)
  where

  private
    W c₁ : ℕ
    W = base-constant-approximate-liouville d U G
    c₁ = extra-constant-approximate-liouville d U G

  abstract
    leq-dim-base-constant-approximate-liouville :
      leq-ℕ (succ-ℕ d) W
    leq-dim-base-constant-approximate-liouville =
      concatenate-leq-ℕ (succ-ℕ d) (succ-ℕ d *ℕ succ-ℕ G) W
        ( leq-mul-right-positive-ℕ (succ-ℕ G) (succ-ℕ d) star)
        ( leq-mul-left-positive-ℕ U (succ-ℕ d *ℕ succ-ℕ G) H)

    leq-one-base-constant-approximate-liouville : leq-ℕ 1 W
    leq-one-base-constant-approximate-liouville =
      concatenate-leq-ℕ 1 (succ-ℕ d) W star
        ( leq-dim-base-constant-approximate-liouville)

    leq-base-extra-constant-approximate-liouville : leq-ℕ W c₁
    leq-base-extra-constant-approximate-liouville =
      concatenate-leq-ℕ W (succ-ℕ d *ℕ W) c₁
        ( leq-mul-left-positive-ℕ (succ-ℕ d) W star)
        ( leq-mul-left-positive-ℕ 2 (succ-ℕ d *ℕ W) star)

    leq-double-mul-dim-extra-constant-approximate-liouville :
      leq-ℕ (2 *ℕ (succ-ℕ d *ℕ d)) c₁
    leq-double-mul-dim-extra-constant-approximate-liouville =
      preserves-leq-right-mul-ℕ 2 (succ-ℕ d *ℕ d) (succ-ℕ d *ℕ W)
        ( preserves-leq-right-mul-ℕ (succ-ℕ d) d W
          ( concatenate-leq-ℕ d (succ-ℕ d) W
            ( succ-leq-ℕ d)
            ( leq-dim-base-constant-approximate-liouville)))

    leq-dim-extra-constant-approximate-liouville : leq-ℕ (succ-ℕ d) c₁
    leq-dim-extra-constant-approximate-liouville =
      concatenate-leq-ℕ (succ-ℕ d) W c₁
        ( leq-dim-base-constant-approximate-liouville)
        ( leq-base-extra-constant-approximate-liouville)

    leq-one-extra-constant-approximate-liouville : leq-ℕ 1 c₁
    leq-one-extra-constant-approximate-liouville =
      concatenate-leq-ℕ 1 (succ-ℕ d) c₁ star
        ( leq-dim-extra-constant-approximate-liouville)
```

## $X$ ごとの不等式

```agda
  module _
    (c X : ℕ)
    where

    private
      c₀ Z Bq ℓ Y : ℕ
      c₀ = constant-approximate-liouville c d U G
      Z = c₁ *ℕ succ-ℕ X
      Bq = liouville-bound-approximate c X
      ℓ = liouville-bound-approximate c₀ X
      Y = power-error-base-approximate U G (d *ℕ X)

    abstract
      leq-extra-constant-scaled-approximate-liouville : leq-ℕ c₁ Z
      leq-extra-constant-scaled-approximate-liouville =
        leq-mul-right-positive-ℕ (succ-ℕ X) c₁ star

      leq-one-scaled-approximate-liouville : leq-ℕ 1 Z
      leq-one-scaled-approximate-liouville =
        concatenate-leq-ℕ 1 c₁ Z
          ( leq-one-extra-constant-approximate-liouville)
          ( leq-extra-constant-scaled-approximate-liouville)

      leq-power-error-base-scaled-approximate-liouville : leq-ℕ Y Z
      leq-power-error-base-scaled-approximate-liouville =
        concatenate-leq-ℕ Y (W *ℕ succ-ℕ X) Z
          ( concatenate-leq-eq-ℕ Y
            ( preserves-leq-right-mul-ℕ U
              ( succ-ℕ (d *ℕ X) *ℕ succ-ℕ G)
              ( (succ-ℕ d *ℕ succ-ℕ X) *ℕ succ-ℕ G)
              ( preserves-leq-left-mul-ℕ (succ-ℕ G)
                ( succ-ℕ (d *ℕ X))
                ( succ-ℕ d *ℕ succ-ℕ X)
                ( concatenate-leq-ℕ (d *ℕ X) (d *ℕ succ-ℕ X)
                  ( (d *ℕ succ-ℕ X) +ℕ X)
                  ( preserves-leq-right-mul-ℕ d X (succ-ℕ X) (succ-leq-ℕ X))
                  ( leq-add-ℕ (d *ℕ succ-ℕ X) X))))
            ( ( ap
                ( U *ℕ_)
                ( ( associative-mul-ℕ (succ-ℕ d) (succ-ℕ X) (succ-ℕ G)) ∙
                  ( ap
                    ( succ-ℕ d *ℕ_)
                    ( commutative-mul-ℕ (succ-ℕ X) (succ-ℕ G))) ∙
                  ( inv
                    ( associative-mul-ℕ (succ-ℕ d) (succ-ℕ G) (succ-ℕ X))))) ∙
              ( inv
                ( associative-mul-ℕ U (succ-ℕ d *ℕ succ-ℕ G) (succ-ℕ X)))))
          ( preserves-leq-left-mul-ℕ (succ-ℕ X) W c₁
            ( leq-base-extra-constant-approximate-liouville))

      leq-mul-solution-bound-approximate-liouville :
        leq-ℕ (Bq *ℕ exp-ℕ Z c₁) ℓ
      leq-mul-solution-bound-approximate-liouville =
        leq-mul-exp-ℕ (c₀ *ℕ succ-ℕ X) c c₁ Bq (exp-ℕ Z c₁)
          ( preserves-leq-exp-base-ℕ c (c *ℕ succ-ℕ X) (c₀ *ℕ succ-ℕ X)
            ( preserves-leq-left-mul-ℕ (succ-ℕ X) c c₀ (leq-add-ℕ c c₁)))
          ( preserves-leq-exp-base-ℕ c₁ Z (c₀ *ℕ succ-ℕ X)
            ( preserves-leq-left-mul-ℕ (succ-ℕ X) c₁ c₀ (leq-add-ℕ' c₁ c)))

      leq-one-liouville-bound-approximate-liouville : leq-ℕ 1 ℓ
      leq-one-liouville-bound-approximate-liouville =
        leq-one-exp-ℕ (c₀ *ℕ succ-ℕ X) c₀
          ( concatenate-leq-ℕ 1 c₀ (c₀ *ℕ succ-ℕ X)
            ( concatenate-leq-ℕ 1 c₁ c₀
              ( leq-one-extra-constant-approximate-liouville)
              ( leq-add-ℕ' c₁ c))
            ( leq-mul-right-positive-ℕ (succ-ℕ X) c₀ star))

      leq-dim-solution-bound-approximate-liouville :
        leq-ℕ (succ-ℕ d *ℕ Bq) ℓ
      leq-dim-solution-bound-approximate-liouville =
        concatenate-leq-ℕ (succ-ℕ d *ℕ Bq) (Bq *ℕ exp-ℕ Z c₁) ℓ
          ( concatenate-leq-eq-ℕ (succ-ℕ d *ℕ Bq)
            ( preserves-leq-left-mul-ℕ Bq (succ-ℕ d) (exp-ℕ Z c₁)
              ( concatenate-leq-ℕ (succ-ℕ d) Z (exp-ℕ Z c₁)
                ( concatenate-leq-ℕ (succ-ℕ d) c₁ Z
                  ( leq-dim-extra-constant-approximate-liouville)
                  ( leq-extra-constant-scaled-approximate-liouville))
                ( leq-exp-one-ℕ Z c₁
                  ( leq-one-scaled-approximate-liouville)
                  ( leq-one-extra-constant-approximate-liouville))))
            ( commutative-mul-ℕ (exp-ℕ Z c₁) Bq))
          ( leq-mul-solution-bound-approximate-liouville)

      leq-error-bound-approximate-liouville :
        leq-ℕ
          ( 2 *ℕ (succ-ℕ d *ℕ (Bq *ℕ (d *ℕ exp-ℕ Y d))))
          ( ℓ)
      leq-error-bound-approximate-liouville =
        concatenate-eq-leq-ℕ ℓ
          ( ( ap (2 *ℕ_) (left-swap-mul-ℕ (succ-ℕ d) Bq (d *ℕ exp-ℕ Y d))) ∙
            ( left-swap-mul-ℕ 2 Bq (succ-ℕ d *ℕ (d *ℕ exp-ℕ Y d))))
          ( concatenate-leq-ℕ
            ( Bq *ℕ (2 *ℕ (succ-ℕ d *ℕ (d *ℕ exp-ℕ Y d))))
            ( Bq *ℕ exp-ℕ Z c₁)
            ( ℓ)
            ( preserves-leq-right-mul-ℕ Bq
              ( 2 *ℕ (succ-ℕ d *ℕ (d *ℕ exp-ℕ Y d)))
              ( exp-ℕ Z c₁)
              ( concatenate-eq-leq-ℕ (exp-ℕ Z c₁)
                ( ( ap
                    ( 2 *ℕ_)
                    ( inv (associative-mul-ℕ (succ-ℕ d) d (exp-ℕ Y d)))) ∙
                  ( inv
                    ( associative-mul-ℕ 2 (succ-ℕ d *ℕ d) (exp-ℕ Y d))))
                ( concatenate-leq-ℕ
                  ( (2 *ℕ (succ-ℕ d *ℕ d)) *ℕ exp-ℕ Y d)
                  ( exp-ℕ Z (succ-ℕ d))
                  ( exp-ℕ Z c₁)
                  ( concatenate-leq-eq-ℕ
                    ( (2 *ℕ (succ-ℕ d *ℕ d)) *ℕ exp-ℕ Y d)
                    ( preserves-leq-mul-ℕ
                      ( 2 *ℕ (succ-ℕ d *ℕ d))
                      ( Z)
                      ( exp-ℕ Y d)
                      ( exp-ℕ Z d)
                      ( concatenate-leq-ℕ (2 *ℕ (succ-ℕ d *ℕ d)) c₁ Z
                        ( leq-double-mul-dim-extra-constant-approximate-liouville)
                        ( leq-extra-constant-scaled-approximate-liouville))
                      ( preserves-leq-exp-base-ℕ d Y Z
                        ( leq-power-error-base-scaled-approximate-liouville)))
                    ( commutative-mul-ℕ Z (exp-ℕ Z d)))
                  ( preserves-leq-exp-exponent-ℕ Z (succ-ℕ d) c₁
                    ( leq-one-scaled-approximate-liouville)
                    ( leq-dim-extra-constant-approximate-liouville)))))
            ( leq-mul-solution-bound-approximate-liouville))
```

## 参考文献

- STRUCTURE.md §5 と `Gelfond.Approximate.Liouville` の `approximate-liouville-coordinate-system-ℂ` の説明 —
  $c_0 := c + c_1$，$c_1 = 2(d+1)^2U(G+1)$ の形（自前の構成）．
  ここでは $c_1 = 2(d+1)\cdot U(d+1)(G+1)$ と括弧を付けた．
- 自然数の不等式は自前の構成で，特定の文献には依っていない．段階 A の `Gelfond/Parameters/Inequalities` の補題を使う．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-left-mul-ℕ`，`preserves-leq-right-mul-ℕ`，
  `preserves-leq-mul-ℕ`，`leq-add-ℕ`，`leq-add-ℕ'`，`concatenate-eq-leq-ℕ`，`concatenate-leq-eq-ℕ`）．
