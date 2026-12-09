# Liouville 定数の算術

座標系の次元 $d$，大きさ $U \ge 1$（`size-coordinate-system-ℂ`），sup ノルムの上界 $X$ から，
次の自然数を定める（$N = d+1$ は未知数の個数）．

| 名前 | 式 | 意味 |
|---|---|---|
| `power-base-liouville d U X` | $Y = U(X+1)$ | $\lVert v^i \rVert_\infty \le Y^{i+1}$ |
| `coefficient-bound-liouville d U X` | $A = Y^{d+1}$ | Siegel の係数の上界 |
| `base-liouville d U X` | $W = N\,Y$ | |
| `siegel-base-liouville d U X` | $Q = W^{d+2}$ | $NA \le Q$ |
| `solution-bound-liouville d U X` | $B = Q^d$ | Siegel の解の上界 |
| `exponent-liouville d` | $e = (d+2)(d+1)$ | $NB \le W^e$ |
| `constant-liouville d U` | $c_0 = (NU)\,e$ | Liouville 定数（$X$ によらない） |

示すこと：

1. Siegel の条件 $(NAB+1)^d < (B+1)^{d+1}$．
   $NAB + 1 \le QB + Q = Q(B+1)$ なので $(NAB+1)^d \le Q^d (B+1)^d = B (B+1)^d < (B+1)^{d+1}$．
2. $NB \le (c_0(X+1))^{c_0}$：$NB \le Q^{d+1} = W^e \le W^{c_0} \le (c_0(X+1))^{c_0}$．
3. $1 \le (c_0(X+1))^{c_0}$．

```agda
module GelfondSchneider.Gelfond.Liouville.Arithmetic where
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
open import elementary-number-theory.strict-inequality-natural-numbers

open import GelfondSchneider.Gelfond.Parameters.Inequalities
```

</details>

## 定数

```agda
power-base-liouville : (d U X : ℕ) → ℕ
power-base-liouville d U X = U *ℕ succ-ℕ X

coefficient-bound-liouville : (d U X : ℕ) → ℕ
coefficient-bound-liouville d U X =
  exp-ℕ (power-base-liouville d U X) (succ-ℕ d)

base-liouville : (d U X : ℕ) → ℕ
base-liouville d U X = succ-ℕ d *ℕ power-base-liouville d U X

siegel-base-liouville : (d U X : ℕ) → ℕ
siegel-base-liouville d U X =
  exp-ℕ (base-liouville d U X) (succ-ℕ (succ-ℕ d))

solution-bound-liouville : (d U X : ℕ) → ℕ
solution-bound-liouville d U X = exp-ℕ (siegel-base-liouville d U X) d

exponent-liouville : ℕ → ℕ
exponent-liouville d = succ-ℕ (succ-ℕ d) *ℕ succ-ℕ d

constant-liouville : (d U : ℕ) → ℕ
constant-liouville d U = (succ-ℕ d *ℕ U) *ℕ exponent-liouville d
```

## 小さな補題

```agda
abstract
  leq-one-mul-ℕ :
    (a b : ℕ) → leq-ℕ 1 a → leq-ℕ 1 b → leq-ℕ 1 (a *ℕ b)
  leq-one-mul-ℕ a b H K = preserves-leq-mul-ℕ 1 a 1 b H K

  leq-left-factor-ℕ : (k x : ℕ) → leq-ℕ 1 k → leq-ℕ x (k *ℕ x)
  leq-left-factor-ℕ k x H =
    concatenate-eq-leq-ℕ (k *ℕ x)
      ( inv (left-unit-law-mul-ℕ x))
      ( preserves-leq-mul-ℕ 1 k x x H (refl-leq-ℕ x))

  leq-right-factor-ℕ : (k x : ℕ) → leq-ℕ 1 k → leq-ℕ x (x *ℕ k)
  leq-right-factor-ℕ k x H =
    concatenate-eq-leq-ℕ (x *ℕ k)
      ( inv (right-unit-law-mul-ℕ x))
      ( preserves-leq-mul-ℕ x x 1 k (refl-leq-ℕ x) H)
```

## Siegel の条件

```agda
abstract
  siegel-condition-liouville-ℕ :
    (n a q d : ℕ) → leq-ℕ 1 q → leq-ℕ (n *ℕ a) q →
    le-ℕ
      ( exp-ℕ (succ-ℕ (n *ℕ a *ℕ exp-ℕ q d)) d)
      ( exp-ℕ (succ-ℕ (exp-ℕ q d)) (succ-ℕ d))
  siegel-condition-liouville-ℕ n a q d H K =
    concatenate-leq-le-ℕ
      { exp-ℕ (succ-ℕ (n *ℕ a *ℕ b)) d}
      { P *ℕ b}
      { P *ℕ succ-ℕ b}
      ( concatenate-leq-eq-ℕ
        ( exp-ℕ (succ-ℕ (n *ℕ a *ℕ b)) d)
        ( preserves-leq-exp-base-ℕ d
          ( succ-ℕ (n *ℕ a *ℕ b))
          ( q *ℕ succ-ℕ b)
          ( step))
        ( ( right-distributive-exp-mul-ℕ q (succ-ℕ b) d) ∙
          ( commutative-mul-ℕ b P)))
      ( preserves-le-left-mul-positive-ℕ P b (succ-ℕ b)
        ( leq-one-exp-ℕ (succ-ℕ b) d star)
        ( succ-le-ℕ b))
    where
    b P : ℕ
    b = exp-ℕ q d
    P = exp-ℕ (succ-ℕ b) d

    step : leq-ℕ (succ-ℕ (n *ℕ a *ℕ b)) (q *ℕ succ-ℕ b)
    step =
      concatenate-leq-eq-ℕ
        ( succ-ℕ (n *ℕ a *ℕ b))
        ( preserves-leq-add-ℕ
          { n *ℕ a *ℕ b}
          { q *ℕ b}
          { 1}
          { q}
          ( preserves-leq-left-mul-ℕ b (n *ℕ a) q K)
          ( H))
        ( commutative-add-ℕ (q *ℕ b) q ∙ inv (right-successor-law-mul-ℕ q b))
```

## 具体的な定数での不等式

```agda
module _
  (d U X : ℕ) (H : leq-ℕ 1 U)
  where

  abstract
    leq-one-power-base-liouville : leq-ℕ 1 (power-base-liouville d U X)
    leq-one-power-base-liouville = leq-one-mul-ℕ U (succ-ℕ X) H star

    leq-one-base-liouville : leq-ℕ 1 (base-liouville d U X)
    leq-one-base-liouville =
      leq-one-mul-ℕ (succ-ℕ d) (power-base-liouville d U X)
        ( star)
        ( leq-one-power-base-liouville)

    leq-unknowns-base-liouville : leq-ℕ (succ-ℕ d) (base-liouville d U X)
    leq-unknowns-base-liouville =
      leq-right-factor-ℕ (power-base-liouville d U X) (succ-ℕ d)
        ( leq-one-power-base-liouville)

    leq-one-siegel-base-liouville : leq-ℕ 1 (siegel-base-liouville d U X)
    leq-one-siegel-base-liouville =
      leq-one-exp-ℕ (base-liouville d U X) (succ-ℕ (succ-ℕ d))
        ( leq-one-base-liouville)

    leq-mul-coefficient-bound-liouville :
      leq-ℕ
        ( succ-ℕ d *ℕ coefficient-bound-liouville d U X)
        ( siegel-base-liouville d U X)
    leq-mul-coefficient-bound-liouville =
      concatenate-leq-eq-ℕ
        ( succ-ℕ d *ℕ coefficient-bound-liouville d U X)
        ( preserves-leq-mul-ℕ
          ( succ-ℕ d)
          ( W)
          ( coefficient-bound-liouville d U X)
          ( exp-ℕ W (succ-ℕ d))
          ( leq-unknowns-base-liouville)
          ( preserves-leq-exp-base-ℕ (succ-ℕ d)
            ( power-base-liouville d U X)
            ( W)
            ( leq-left-factor-ℕ (succ-ℕ d) (power-base-liouville d U X) star)))
        ( commutative-mul-ℕ W (exp-ℕ W (succ-ℕ d)))
      where
      W : ℕ
      W = base-liouville d U X

    siegel-condition-liouville :
      le-ℕ
        ( exp-ℕ
          ( succ-ℕ
            ( succ-ℕ d *ℕ coefficient-bound-liouville d U X *ℕ
              solution-bound-liouville d U X))
          ( d))
        ( exp-ℕ (succ-ℕ (solution-bound-liouville d U X)) (succ-ℕ d))
    siegel-condition-liouville =
      siegel-condition-liouville-ℕ
        ( succ-ℕ d)
        ( coefficient-bound-liouville d U X)
        ( siegel-base-liouville d U X)
        ( d)
        ( leq-one-siegel-base-liouville)
        ( leq-mul-coefficient-bound-liouville)

    leq-one-exponent-liouville : leq-ℕ 1 (exponent-liouville d)
    leq-one-exponent-liouville =
      leq-one-mul-ℕ (succ-ℕ (succ-ℕ d)) (succ-ℕ d) star star

    leq-exponent-constant-liouville :
      leq-ℕ (exponent-liouville d) (constant-liouville d U)
    leq-exponent-constant-liouville =
      leq-left-factor-ℕ (succ-ℕ d *ℕ U) (exponent-liouville d)
        ( leq-one-mul-ℕ (succ-ℕ d) U star H)

    leq-base-constant-liouville :
      leq-ℕ (base-liouville d U X) (constant-liouville d U *ℕ succ-ℕ X)
    leq-base-constant-liouville =
      concatenate-eq-leq-ℕ
        ( constant-liouville d U *ℕ succ-ℕ X)
        ( inv (associative-mul-ℕ (succ-ℕ d) U (succ-ℕ X)))
        ( preserves-leq-left-mul-ℕ (succ-ℕ X)
          ( succ-ℕ d *ℕ U)
          ( constant-liouville d U)
          ( leq-right-factor-ℕ (exponent-liouville d) (succ-ℕ d *ℕ U)
            ( leq-one-exponent-liouville)))

    leq-one-liouville :
      leq-ℕ 1
        ( exp-ℕ
          ( constant-liouville d U *ℕ succ-ℕ X)
          ( constant-liouville d U))
    leq-one-liouville =
      leq-one-exp-ℕ
        ( constant-liouville d U *ℕ succ-ℕ X)
        ( constant-liouville d U)
        ( concatenate-leq-ℕ 1 (base-liouville d U X)
          ( constant-liouville d U *ℕ succ-ℕ X)
          ( leq-one-base-liouville)
          ( leq-base-constant-liouville))

    leq-bound-liouville :
      leq-ℕ
        ( succ-ℕ d *ℕ solution-bound-liouville d U X)
        ( exp-ℕ
          ( constant-liouville d U *ℕ succ-ℕ X)
          ( constant-liouville d U))
    leq-bound-liouville =
      concatenate-leq-ℕ
        ( succ-ℕ d *ℕ solution-bound-liouville d U X)
        ( exp-ℕ W (exponent-liouville d))
        ( exp-ℕ c₀X c₀)
        ( concatenate-leq-eq-ℕ
          ( succ-ℕ d *ℕ solution-bound-liouville d U X)
          ( preserves-leq-left-mul-ℕ (solution-bound-liouville d U X)
            ( succ-ℕ d)
            ( Q)
            ( concatenate-leq-ℕ (succ-ℕ d) W Q
              ( leq-unknowns-base-liouville)
              ( leq-exp-one-ℕ W (succ-ℕ (succ-ℕ d))
                ( leq-one-base-liouville)
                ( star))))
          ( ( commutative-mul-ℕ Q (exp-ℕ Q d)) ∙
            ( inv (exp-mul-ℕ W (succ-ℕ (succ-ℕ d)) (succ-ℕ d)))))
        ( concatenate-leq-ℕ
          ( exp-ℕ W (exponent-liouville d))
          ( exp-ℕ W c₀)
          ( exp-ℕ c₀X c₀)
          ( preserves-leq-exp-exponent-ℕ W (exponent-liouville d) c₀
            ( leq-one-base-liouville)
            ( leq-exponent-constant-liouville))
          ( preserves-leq-exp-base-ℕ c₀ W c₀X leq-base-constant-liouville))
      where
      W Q c₀ c₀X : ℕ
      W = base-liouville d U X
      Q = siegel-base-liouville d U X
      c₀ = constant-liouville d U
      c₀X = c₀ *ℕ succ-ℕ X
```

## 参考文献

- 自前の計算で，特定の文献には依っていない．Siegel の条件の形は `siegel-lemma`（`Combinatorics/Siegel`），
  $B = Q^d$ の取り方は `siegel-auxiliary-ℂ`（`Gelfond/Siegel`）の説明（$B = nA_0$ で条件を示す議論）にならった．
