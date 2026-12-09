# 外挿の一段（段階 B）：自然数の補題

`approximate-extrapolation-step`（`Gelfond.Approximate.Extrapolation`）で使う自然数の不等式．大きな数は変数のまま扱い，正規化させない．

| 名前 | 内容 |
|---|---|
| `leq-one-mul-ℕ`，`leq-left-factor-mul-ℕ`，`leq-right-factor-mul-ℕ` | 積と $1$ の比較 |
| `leq-twenty-seven-liouville-bound-approximate` | $27\,(c(X+1))^c \le ((c+3)(X+1))^{c+3}$ |
| `leq-one-liouville-bound-approximate` | $1 \le (c(X+1))^c$ |
| `leq-one-error-term-approximate` | $U \ge 1 \Rightarrow \mathrm{Err} \ge 1$ |
| `leq-budget-c2/c3/c5-extrapolation` | 予算 $\mathrm{budget}_M$ から（c2）・（c3）・（c5）の係数 |
| `leq-interpolation-term-extrapolation` | 補間の項 $\le \Delta X P^\nu$（（c1）から） |
| `leq-upper-bound-schwarz-extrapolation` | $t(\Delta Y + R) \le \Delta\cdot 2tY$（$R \le \Delta Y$） |
| `leq-denominator-auxiliary-coordinate-data` ほか | データの分母 $D_{t,h}$ の上界と $D_{t,h} \ge 1$ |
| `leq-left-side-extrapolation-approximate` | $(D\ell^\ast)(t!\,XP^\nu) \le$ 外挿の不等式の左辺 |

```agda
module GelfondSchneider.Gelfond.Approximate.Extrapolation.Arithmetic where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.factorials

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( concatenate-leq-ℕ
    ; left-swap-mul-ℕ
    ; leq-one-exp-ℕ
    ; preserves-leq-exp-base-ℕ
    ; preserves-leq-exp-exponent-ℕ
    ; leq-exp-one-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using (leq-factorial-leq-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Step
  using (rearrange-left-side-extrapolation)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using (leq-max-Fin-ℕ)
```

</details>

## 積と $1$

```agda
abstract
  leq-one-mul-ℕ :
    (a b : ℕ) → leq-ℕ 1 a → leq-ℕ 1 b → leq-ℕ 1 (a *ℕ b)
  leq-one-mul-ℕ a b = preserves-leq-mul-ℕ 1 a 1 b

  leq-left-factor-mul-ℕ :
    (k x : ℕ) → leq-ℕ 1 k → leq-ℕ x (k *ℕ x)
  leq-left-factor-mul-ℕ k x H =
    concatenate-eq-leq-ℕ
      ( k *ℕ x)
      ( inv (left-unit-law-mul-ℕ x))
      ( preserves-leq-left-mul-ℕ x 1 k H)

  leq-right-factor-mul-ℕ :
    (x k : ℕ) → leq-ℕ 1 k → leq-ℕ x (x *ℕ k)
  leq-right-factor-mul-ℕ x k H =
    concatenate-eq-leq-ℕ
      ( x *ℕ k)
      ( inv (right-unit-law-mul-ℕ x))
      ( preserves-leq-right-mul-ℕ x 1 k H)
```

## 近似 Liouville の上界

$b = (c+3)(X+1) \ge 3$，$c(X+1) \le b$ なので
$27\,(c(X+1))^c \le b^c\cdot b\cdot b\cdot b = b^{c+3}$．

```agda
abstract
  leq-twenty-seven-liouville-bound-approximate :
    (c X : ℕ) →
    leq-ℕ
      ( 27 *ℕ liouville-bound-approximate c X)
      ( liouville-bound-approximate (c +ℕ 3) X)
  leq-twenty-seven-liouville-bound-approximate c X =
    concatenate-eq-leq-ℕ
      ( liouville-bound-approximate (c +ℕ 3) X)
      ( ( commutative-mul-ℕ 27 x) ∙
        ( inv (associative-mul-ℕ x 3 9)) ∙
        ( inv (associative-mul-ℕ (x *ℕ 3) 3 3)))
      ( preserves-leq-mul-ℕ ((x *ℕ 3) *ℕ 3) ((exp-ℕ b c *ℕ b) *ℕ b) 3 b
        ( preserves-leq-mul-ℕ (x *ℕ 3) (exp-ℕ b c *ℕ b) 3 b
          ( preserves-leq-mul-ℕ x (exp-ℕ b c) 3 b
            ( preserves-leq-exp-base-ℕ c (c *ℕ succ-ℕ X) b
              ( preserves-leq-left-mul-ℕ (succ-ℕ X) c (c +ℕ 3) (leq-add-ℕ c 3)))
            ( H3))
          ( H3))
        ( H3))
    where
    x b : ℕ
    x = liouville-bound-approximate c X
    b = (c +ℕ 3) *ℕ succ-ℕ X
    H3 : leq-ℕ 3 b
    H3 =
      transitive-leq-ℕ 3 (c +ℕ 3) b
        ( leq-right-factor-mul-ℕ (c +ℕ 3) (succ-ℕ X) star)
        ( leq-add-ℕ' 3 c)

  leq-one-liouville-bound-approximate :
    (c X : ℕ) → leq-ℕ 1 (liouville-bound-approximate c X)
  leq-one-liouville-bound-approximate zero-ℕ X = refl-leq-ℕ 1
  leq-one-liouville-bound-approximate (succ-ℕ c) X =
    leq-one-exp-ℕ (succ-ℕ c *ℕ succ-ℕ X) (succ-ℕ c)
      ( leq-one-mul-ℕ (succ-ℕ c) (succ-ℕ X) star star)
```

## 誤差の係数 $\mathrm{Err} \ge 1$

```agda
abstract
  leq-one-error-term-approximate :
    (U G L T H : ℕ) → leq-ℕ 1 U → leq-ℕ 1 (error-term-approximate U G L T H)
  leq-one-error-term-approximate U G L T H HU =
    leq-one-mul-ℕ 2 (succ-ℕ (e +ℕ U) *ℕ exp-ℕ Y (e +ℕ 4)) star
      ( leq-one-mul-ℕ (succ-ℕ (e +ℕ U)) (exp-ℕ Y (e +ℕ 4)) star
        ( leq-one-exp-ℕ Y (e +ℕ 4)
          ( leq-one-mul-ℕ 3 (succ-ℕ L *ℕ (exp-ℕ U 3 *ℕ succ-ℕ G)) star
            ( leq-one-mul-ℕ (succ-ℕ L) (exp-ℕ U 3 *ℕ succ-ℕ G) star
              ( leq-one-mul-ℕ (exp-ℕ U 3) (succ-ℕ G)
                ( leq-one-exp-ℕ U 3 HU)
                ( star))))))
    where
    e Y : ℕ
    e = exponent-error-term-approximate L T H
    Y = error-base-approximate U G L
```

## 予算から（c2）・（c3）・（c5）

$\mathrm{budget} = 8\cdot nB\cdot(\mathrm{Err}\cdot(\ell\cdot(2\Delta)^d))$．各因子が $1$ 以上なので，

- (c2) $\ell(2\Delta)^d \le \mathrm{budget}$，
- (c3) $8(nB\,\mathrm{Err})\ell \le \mathrm{budget}$（$(2\Delta)^d \ge 1$），
- (c5) $2\Delta(nB\,\mathrm{Err}) \le \mathrm{budget}$（$2\Delta \le (2\Delta)^d \le \ell(2\Delta)^d$，$d \ge 1$）．

```agda
budget-extrapolation : (nB Err ℓ Δ d : ℕ) → ℕ
budget-extrapolation nB Err ℓ Δ d =
  8 *ℕ (nB *ℕ (Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)))

abstract
  leq-budget-c2-extrapolation :
    (nB Err ℓ Δ d : ℕ) → leq-ℕ 1 nB → leq-ℕ 1 Err →
    leq-ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d) (budget-extrapolation nB Err ℓ Δ d)
  leq-budget-c2-extrapolation nB Err ℓ Δ d H K =
    transitive-leq-ℕ w (nB *ℕ (Err *ℕ w)) (budget-extrapolation nB Err ℓ Δ d)
      ( leq-left-factor-mul-ℕ 8 (nB *ℕ (Err *ℕ w)) star)
      ( transitive-leq-ℕ w (Err *ℕ w) (nB *ℕ (Err *ℕ w))
        ( leq-left-factor-mul-ℕ nB (Err *ℕ w) H)
        ( leq-left-factor-mul-ℕ Err w K))
    where
    w : ℕ
    w = ℓ *ℕ exp-ℕ (2 *ℕ Δ) d

  leq-budget-c3-extrapolation :
    (nB Err ℓ Δ d : ℕ) → leq-ℕ 1 Δ →
    leq-ℕ (8 *ℕ ((nB *ℕ Err) *ℕ ℓ)) (budget-extrapolation nB Err ℓ Δ d)
  leq-budget-c3-extrapolation nB Err ℓ Δ d H =
    preserves-leq-right-mul-ℕ 8
      ( (nB *ℕ Err) *ℕ ℓ)
      ( nB *ℕ (Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)))
      ( concatenate-eq-leq-ℕ
        ( nB *ℕ (Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)))
        ( associative-mul-ℕ nB Err ℓ)
        ( preserves-leq-right-mul-ℕ nB (Err *ℕ ℓ) (Err *ℕ w)
          ( preserves-leq-right-mul-ℕ Err ℓ w
            ( leq-right-factor-mul-ℕ ℓ (exp-ℕ (2 *ℕ Δ) d)
              ( leq-one-exp-ℕ (2 *ℕ Δ) d
                ( leq-one-mul-ℕ 2 Δ star H))))))
    where
    w : ℕ
    w = ℓ *ℕ exp-ℕ (2 *ℕ Δ) d

  leq-budget-c5-extrapolation :
    (nB Err ℓ Δ d : ℕ) → leq-ℕ 1 ℓ → leq-ℕ 1 Δ → leq-ℕ 1 d →
    leq-ℕ (2 *ℕ (Δ *ℕ (nB *ℕ Err))) (budget-extrapolation nB Err ℓ Δ d)
  leq-budget-c5-extrapolation nB Err ℓ Δ d Hℓ HΔ Hd =
    concatenate-eq-leq-ℕ
      ( budget-extrapolation nB Err ℓ Δ d)
      ( ( inv (associative-mul-ℕ 2 Δ (nB *ℕ Err))) ∙
        ( commutative-mul-ℕ (2 *ℕ Δ) (nB *ℕ Err)) ∙
        ( associative-mul-ℕ nB Err (2 *ℕ Δ)))
      ( transitive-leq-ℕ
        ( nB *ℕ (Err *ℕ (2 *ℕ Δ)))
        ( nB *ℕ (Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)))
        ( budget-extrapolation nB Err ℓ Δ d)
        ( leq-left-factor-mul-ℕ 8
          ( nB *ℕ (Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)))
          ( star))
        ( preserves-leq-right-mul-ℕ nB
          ( Err *ℕ (2 *ℕ Δ))
          ( Err *ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d))
          ( preserves-leq-right-mul-ℕ Err
            ( 2 *ℕ Δ)
            ( ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)
            ( transitive-leq-ℕ
              ( 2 *ℕ Δ)
              ( exp-ℕ (2 *ℕ Δ) d)
              ( ℓ *ℕ exp-ℕ (2 *ℕ Δ) d)
              ( leq-left-factor-mul-ℕ ℓ (exp-ℕ (2 *ℕ Δ) d) Hℓ)
              ( leq-exp-one-ℕ (2 *ℕ Δ) d (leq-one-mul-ℕ 2 Δ star HΔ) Hd)))))
```

## 補間の項

$S, P, Q \le V$，$X, P \ge 1$，$2JV^{2\nu} \le \Delta$ なら
$J\,S^\nu(P^\nu + Q^\nu) \le J\,V^\nu(V^\nu + V^\nu) = 2JV^{2\nu} \le \Delta \le \Delta XP^\nu$．

```agda
abstract
  leq-interpolation-term-extrapolation :
    (J S P Q V ν X Δ : ℕ) →
    leq-ℕ S V → leq-ℕ P V → leq-ℕ Q V → leq-ℕ 1 X → leq-ℕ 1 P →
    leq-ℕ (2 *ℕ (J *ℕ exp-ℕ V (2 *ℕ ν))) Δ →
    leq-ℕ
      ( J *ℕ (exp-ℕ S ν *ℕ (exp-ℕ P ν +ℕ exp-ℕ Q ν)))
      ( Δ *ℕ (X *ℕ exp-ℕ P ν))
  leq-interpolation-term-extrapolation J S P Q V ν X Δ HS HP HQ HX HP1 HΔ =
    concatenate-leq-ℕ
      ( J *ℕ (exp-ℕ S ν *ℕ (exp-ℕ P ν +ℕ exp-ℕ Q ν)))
      ( Δ)
      ( Δ *ℕ (X *ℕ exp-ℕ P ν))
      ( concatenate-leq-ℕ
        ( J *ℕ (exp-ℕ S ν *ℕ (exp-ℕ P ν +ℕ exp-ℕ Q ν)))
        ( J *ℕ (exp-ℕ V ν *ℕ (exp-ℕ V ν +ℕ exp-ℕ V ν)))
        ( Δ)
        ( preserves-leq-right-mul-ℕ J
          ( exp-ℕ S ν *ℕ (exp-ℕ P ν +ℕ exp-ℕ Q ν))
          ( exp-ℕ V ν *ℕ (exp-ℕ V ν +ℕ exp-ℕ V ν))
          ( preserves-leq-mul-ℕ
            ( exp-ℕ S ν)
            ( exp-ℕ V ν)
            ( exp-ℕ P ν +ℕ exp-ℕ Q ν)
            ( exp-ℕ V ν +ℕ exp-ℕ V ν)
            ( preserves-leq-exp-base-ℕ ν S V HS)
            ( preserves-leq-add-ℕ
              { exp-ℕ P ν} {exp-ℕ V ν} {exp-ℕ Q ν} {exp-ℕ V ν}
              ( preserves-leq-exp-base-ℕ ν P V HP)
              ( preserves-leq-exp-base-ℕ ν Q V HQ))))
        ( concatenate-eq-leq-ℕ Δ E HΔ))
      ( leq-right-factor-mul-ℕ Δ _
        ( leq-one-mul-ℕ X _ HX (leq-one-exp-ℕ P ν HP1)))
    where
    E :
      J *ℕ (exp-ℕ V ν *ℕ (exp-ℕ V ν +ℕ exp-ℕ V ν)) ＝
      2 *ℕ (J *ℕ exp-ℕ V (2 *ℕ ν))
    E =
      ( ap
        ( J *ℕ_)
        ( ( left-distributive-mul-add-ℕ (exp-ℕ V ν) (exp-ℕ V ν) (exp-ℕ V ν)) ∙
          ( inv (left-two-law-mul-ℕ (exp-ℕ V ν *ℕ exp-ℕ V ν))) ∙
          ( ap
            ( 2 *ℕ_)
            ( ( inv (left-distributive-exp-add-ℕ V ν ν)) ∙
              ( ap (exp-ℕ V) (inv (left-two-law-mul-ℕ ν))))))) ∙
      ( left-swap-mul-ℕ J 2 (exp-ℕ V (2 *ℕ ν)))
```

### `approximate-schwarz-cauchy-series-ℂ` の右辺

$R \le \Delta Y$ なら $t(\Delta Y + R) \le t(\Delta Y + \Delta Y) = \Delta\cdot 2tY$．

```agda
abstract
  leq-upper-bound-schwarz-extrapolation :
    (t Δ Y R : ℕ) → leq-ℕ R (Δ *ℕ Y) →
    leq-ℕ (t *ℕ (Δ *ℕ Y +ℕ R)) (Δ *ℕ (2 *ℕ (t *ℕ Y)))
  leq-upper-bound-schwarz-extrapolation t Δ Y R H =
    concatenate-leq-eq-ℕ
      ( t *ℕ (Δ *ℕ Y +ℕ R))
      ( preserves-leq-right-mul-ℕ t _ _
        ( preserves-leq-right-add-ℕ (Δ *ℕ Y) R (Δ *ℕ Y) H))
      ( ( ap (t *ℕ_) (inv (left-two-law-mul-ℕ (Δ *ℕ Y)))) ∙
        ( left-swap-mul-ℕ t 2 (Δ *ℕ Y)) ∙
        ( ap (2 *ℕ_) (left-swap-mul-ℕ t Δ Y)) ∙
        ( left-swap-mul-ℕ 2 Δ (t *ℕ Y)))
```

### 点の大きさ

$b \le a$ なら $a + b + 1$，$2b + 1$，$\lvert a - b\rvert$ はどれも $2a + 1$ 以下．

```agda
abstract
  leq-succ-add-extrapolation :
    (a b : ℕ) → leq-ℕ b a → leq-ℕ (succ-ℕ (a +ℕ b)) (succ-ℕ (2 *ℕ a))
  leq-succ-add-extrapolation a b H =
    concatenate-leq-eq-ℕ
      ( a +ℕ b)
      ( preserves-leq-right-add-ℕ a b a H)
      ( inv (left-two-law-mul-ℕ a))

  leq-succ-double-extrapolation :
    (a b : ℕ) → leq-ℕ b a → leq-ℕ (succ-ℕ (2 *ℕ b)) (succ-ℕ (2 *ℕ a))
  leq-succ-double-extrapolation a b H = preserves-leq-right-mul-ℕ 2 b a H

  leq-dist-extrapolation :
    (a b : ℕ) → leq-ℕ b a → leq-ℕ (dist-ℕ a b) (succ-ℕ (2 *ℕ a))
  leq-dist-extrapolation a b H =
    transitive-leq-ℕ (dist-ℕ a b) a (succ-ℕ (2 *ℕ a))
      ( transitive-leq-ℕ a (2 *ℕ a) (succ-ℕ (2 *ℕ a))
        ( succ-leq-ℕ (2 *ℕ a))
        ( leq-left-factor-mul-ℕ 2 a star))
      ( concatenate-leq-eq-ℕ
        ( dist-ℕ a b)
        ( leq-add-ℕ' (dist-ℕ a b) b)
        ( ( ap (b +ℕ_) (commutative-dist-ℕ a b)) ∙
          ( is-additive-right-inverse-dist-ℕ b a H)))
```

## データの分母 $D_{t,h}$

段階 A の `leq-denominator-auxiliary`・`leq-one-denominator-auxiliary`（`Gelfond/Extrapolation/LowerBound`）を
`coordinate-data` の上で書き直したもの．証明は同じ．

```agda
module _
  (𝒟 : coordinate-data 3) (L : ℕ)
  where

  abstract
    leq-denominator-auxiliary-coordinate-data :
      (t h T₁ M : ℕ) → t ≤-ℕ T₁ → h ≤-ℕ M →
      denominator-auxiliary-coordinate-data 𝒟 L t h ≤-ℕ
      exp-ℕ
        ( max-denominator-coordinate-data 𝒟)
        ( T₁ +ℕ 2 *ℕ (L *ℕ M))
    leq-denominator-auxiliary-coordinate-data t h T₁ M Ht Hh =
      concatenate-leq-eq-ℕ
        ( denominator-auxiliary-coordinate-data 𝒟 L t h)
        ( preserves-leq-mul-ℕ
          ( exp-ℕ cβ t)
          ( exp-ℕ c T₁)
          ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
          ( exp-ℕ c (2 *ℕ (L *ℕ M)))
          ( transitive-leq-ℕ
            ( exp-ℕ cβ t)
            ( exp-ℕ c t)
            ( exp-ℕ c T₁)
            ( preserves-leq-exp-exponent-ℕ c t T₁ H1 Ht)
            ( preserves-leq-exp-base-ℕ t cβ c (Hc index-β-Fin-3)))
          ( transitive-leq-ℕ
            ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
            ( exp-ℕ c (L *ℕ h +ℕ L *ℕ h))
            ( exp-ℕ c (2 *ℕ (L *ℕ M)))
            ( preserves-leq-exp-exponent-ℕ c
              ( L *ℕ h +ℕ L *ℕ h)
              ( 2 *ℕ (L *ℕ M))
              ( H1)
              ( concatenate-leq-eq-ℕ
                ( L *ℕ h +ℕ L *ℕ h)
                ( preserves-leq-add-ℕ
                  { L *ℕ h} {L *ℕ M} {L *ℕ h} {L *ℕ M} HLh HLh)
                ( inv (left-two-law-mul-ℕ (L *ℕ M)))))
            ( concatenate-leq-eq-ℕ
              ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
              ( preserves-leq-exp-base-ℕ (L *ℕ h) (cα *ℕ cγ) (c *ℕ c)
                ( preserves-leq-mul-ℕ cα c cγ c
                  ( Hc index-α-Fin-3)
                  ( Hc index-γ-Fin-3)))
              ( ( right-distributive-exp-mul-ℕ c c (L *ℕ h)) ∙
                ( inv (left-distributive-exp-add-ℕ c (L *ℕ h) (L *ℕ h)))))))
        ( inv (left-distributive-exp-add-ℕ c T₁ (2 *ℕ (L *ℕ M))))
      where
      c cα cβ cγ : ℕ
      c = max-denominator-coordinate-data 𝒟
      cα = denominator-α-coordinate-data 𝒟
      cβ = denominator-β-coordinate-data 𝒟
      cγ = denominator-γ-coordinate-data 𝒟
      Hc : (i : Fin 3) → denominator-coordinate-data 𝒟 i ≤-ℕ c
      Hc = leq-max-Fin-ℕ 3 (denominator-coordinate-data 𝒟)
      H1 : 1 ≤-ℕ c
      H1 =
        transitive-leq-ℕ 1 cα c
          ( Hc index-α-Fin-3)
          ( is-positive-denominator-coordinate-data 𝒟 index-α-Fin-3)
      HLh : L *ℕ h ≤-ℕ L *ℕ M
      HLh = preserves-leq-mul-ℕ L L h M (refl-leq-ℕ L) Hh

    leq-one-denominator-auxiliary-coordinate-data :
      (t h : ℕ) → 1 ≤-ℕ denominator-auxiliary-coordinate-data 𝒟 L t h
    leq-one-denominator-auxiliary-coordinate-data t h =
      leq-one-mul-ℕ (exp-ℕ cβ t) (exp-ℕ (cα *ℕ cγ) (L *ℕ h))
        ( leq-one-exp-ℕ cβ t
          ( is-positive-denominator-coordinate-data 𝒟 index-β-Fin-3))
        ( leq-one-exp-ℕ (cα *ℕ cγ) (L *ℕ h)
          ( leq-one-mul-ℕ cα cγ
            ( is-positive-denominator-coordinate-data 𝒟 index-α-Fin-3)
            ( is-positive-denominator-coordinate-data 𝒟 index-γ-Fin-3)))
      where
      cα cβ cγ : ℕ
      cα = denominator-α-coordinate-data 𝒟
      cβ = denominator-β-coordinate-data 𝒟
      cγ = denominator-γ-coordinate-data 𝒟
```

## 外挿の不等式の左辺

$D \le D_{\max}$，$t \le T_1$ なら $(D\ell^\ast)\bigl(t!\,(nB\,3^{KM^3})P^\nu\bigr) \le$ `left-side-extrapolation-inequality c c₀ Λ L M B A`
（$\ell^\ast = (c_0(nBA+1))^{c_0}$，$K = L(\Lambda+1)$）．段階 A の `extrapolation-step` の `leq-ℕ-left-side` と同じ．

```agda
abstract
  leq-left-side-extrapolation-approximate :
    (c c₀ Λ L M B A D t : ℕ) →
    leq-ℕ D (max-denominator-extrapolation c L M) →
    leq-ℕ t (first-order-extrapolation M) →
    leq-ℕ
      ( ( D *ℕ
          liouville-bound-approximate c₀
            ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ A)) *ℕ
        ( factorial-ℕ t *ℕ
          ( ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ
              exp-ℕ 3 ((L *ℕ succ-ℕ Λ) *ℕ exp-ℕ M 3)) *ℕ
            exp-ℕ
              ( succ-ℕ (2 *ℕ (M *ℕ Λ)))
              ( number-of-zeros-extrapolation M))))
      ( left-side-extrapolation-inequality c c₀ Λ L M B A)
  leq-left-side-extrapolation-approximate c c₀ Λ L M B A D t HD Ht =
    concatenate-eq-leq-ℕ
      ( left-side-extrapolation-inequality c c₀ Λ L M B A)
      ( rearrange-left-side-extrapolation D ℓ (factorial-ℕ t) nB
        ( exp-ℕ 3 ((L *ℕ succ-ℕ Λ) *ℕ exp-ℕ M 3))
        ( exp-ℕ (succ-ℕ (2 *ℕ (M *ℕ Λ))) (number-of-zeros-extrapolation M)))
      ( preserves-leq-mul-ℕ D
        ( max-denominator-extrapolation c L M)
        ( _)
        ( _)
        ( HD)
        ( preserves-leq-mul-ℕ
          ( factorial-ℕ t)
          ( factorial-ℕ (first-order-extrapolation M))
          ( _)
          ( _)
          ( leq-factorial-leq-ℕ t (first-order-extrapolation M) Ht)
          ( leq-eq-ℕ _ _
            ( ap
              ( λ e →
                nB *ℕ
                ( exp-ℕ 3 e *ℕ
                  ( exp-ℕ
                      ( succ-ℕ (2 *ℕ (M *ℕ Λ)))
                      ( number-of-zeros-extrapolation M) *ℕ
                    ℓ)))
              ( associative-mul-ℕ L (succ-ℕ Λ) (exp-ℕ M 3))))))
    where
    nB ℓ : ℕ
    nB = number-of-unknowns-auxiliary L *ℕ B
    ℓ = liouville-bound-approximate c₀ (nB *ℕ A)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（`approximate-extrapolation-step`（`Gelfond.Approximate.Extrapolation`）の説明，
  `Gelfond/Approximate/Definitions` の予算 $\mathrm{budget}_M$ の説明にある計算）．
- 分母の上界と外挿の不等式の左辺は，段階 A の `Gelfond/Extrapolation/LowerBound`・`Step` の証明の書き直し．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-left-mul-ℕ`，`preserves-leq-right-mul-ℕ`，`leq-add-ℕ'`），
  `elementary-number-theory/exponentiation-natural-numbers`（`left-distributive-exp-add-ℕ`）．
