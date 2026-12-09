# 値の誤差（E）：自然数の不等式

`Gelfond.Approximate.Errors` の補助モジュール．誤差の係数の勘定に使う自然数の不等式をまとめる．

- `leq-power-error-base-approximate`：$Y_a = U(a+1)(G+1)$ は $Ua$，$Ga$，$U$，$GU$，$1$ 以上（$U \ge 1$）．
- `leq-step-power-error-approximate`：冪の誤差の帰納法の一段．
- `leq-factor-error-approximate`：$z^n$（$\lVert z\rVert_1 \le a$，$Y_a \le Y$）の大きさの評価．
- `leq-mul-step-error-approximate`，`leq-norm-mul-step-error-approximate`：積の一段での誤差と ℓ¹ ノルムの評価
  （すべて $Y$ の冪で書く）．
- `leq-base-error-term-approximate`：$v_{ab}$ の ℓ¹ ノルムの上界 $N_v = 2(L+1)U^2$ について $Y_{N_v} \le Y$．
- `leq-final-error-term-approximate`：項の誤差を $\mathrm{Err}(T,H)$ で抑える最後の段．

```agda
module GelfondSchneider.Gelfond.Approximate.Errors.Arithmetic where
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
open import elementary-number-theory.distance-natural-numbers

open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (split-exponent-coordinate-term-auxiliary)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( leq-one-exp-ℕ ;
      preserves-leq-exp-base-ℕ ;
      preserves-leq-exp-exponent-ℕ ;
      leq-mul-exp-ℕ ;
      leq-add-mul-ℕ ;
      left-swap-mul-ℕ)
```

</details>

## 小さな補題

```agda
abstract
  leq-left-factor-ℕ : (x y : ℕ) → leq-ℕ 1 y → leq-ℕ x (y *ℕ x)
  leq-left-factor-ℕ x y H =
    concatenate-eq-leq-ℕ (y *ℕ x)
      ( inv (left-unit-law-mul-ℕ x))
      ( preserves-leq-left-mul-ℕ x 1 y H)

  leq-right-factor-ℕ : (x y : ℕ) → leq-ℕ 1 y → leq-ℕ x (x *ℕ y)
  leq-right-factor-ℕ x y H =
    concatenate-leq-eq-ℕ x
      ( leq-left-factor-ℕ x y H)
      ( commutative-mul-ℕ y x)

  leq-one-mul-ℕ :
    (x y : ℕ) → leq-ℕ 1 x → leq-ℕ 1 y → leq-ℕ 1 (x *ℕ y)
  leq-one-mul-ℕ x y H K =
    preserves-leq-mul-ℕ 1 x 1 y H K

  leq-exp-succ-mul-ℕ :
    (Y n x : ℕ) → leq-ℕ x (Y *ℕ exp-ℕ Y n) → leq-ℕ x (exp-ℕ Y (succ-ℕ n))
  leq-exp-succ-mul-ℕ Y n x H =
    concatenate-leq-eq-ℕ x H (commutative-mul-ℕ Y (exp-ℕ Y n))
```

## 冪の誤差の底

$Y_a = U((a+1)(G+1))$．

```agda
module _
  (U G a : ℕ) (HU : leq-ℕ 1 U)
  where

  abstract
    leq-one-succ-mul-ℕ : leq-ℕ 1 (succ-ℕ a *ℕ succ-ℕ G)
    leq-one-succ-mul-ℕ = leq-one-mul-ℕ (succ-ℕ a) (succ-ℕ G) star star

    leq-power-error-base-approximate-mul-ℕ :
      (x : ℕ) → leq-ℕ x (succ-ℕ a *ℕ succ-ℕ G) →
      leq-ℕ x (power-error-base-approximate U G a)
    leq-power-error-base-approximate-mul-ℕ x H =
      transitive-leq-ℕ x
        ( succ-ℕ a *ℕ succ-ℕ G)
        ( power-error-base-approximate U G a)
        ( leq-left-factor-ℕ (succ-ℕ a *ℕ succ-ℕ G) U HU)
        ( H)

    leq-U-power-error-base-approximate :
      leq-ℕ U (power-error-base-approximate U G a)
    leq-U-power-error-base-approximate =
      leq-right-factor-ℕ U (succ-ℕ a *ℕ succ-ℕ G) leq-one-succ-mul-ℕ

    leq-mul-U-power-error-base-approximate :
      leq-ℕ (U *ℕ a) (power-error-base-approximate U G a)
    leq-mul-U-power-error-base-approximate =
      preserves-leq-right-mul-ℕ U a (succ-ℕ a *ℕ succ-ℕ G)
        ( transitive-leq-ℕ a (succ-ℕ a) (succ-ℕ a *ℕ succ-ℕ G)
          ( leq-mul-ℕ G (succ-ℕ a))
          ( succ-leq-ℕ a))

    leq-mul-G-power-error-base-approximate :
      leq-ℕ (G *ℕ a) (power-error-base-approximate U G a)
    leq-mul-G-power-error-base-approximate =
      leq-power-error-base-approximate-mul-ℕ (G *ℕ a)
        ( concatenate-eq-leq-ℕ (succ-ℕ a *ℕ succ-ℕ G)
          ( commutative-mul-ℕ G a)
          ( preserves-leq-mul-ℕ a (succ-ℕ a) G (succ-ℕ G)
            ( succ-leq-ℕ a)
            ( succ-leq-ℕ G)))

    leq-mul-GU-power-error-base-approximate :
      leq-ℕ (G *ℕ U) (power-error-base-approximate U G a)
    leq-mul-GU-power-error-base-approximate =
      concatenate-eq-leq-ℕ (power-error-base-approximate U G a)
        ( commutative-mul-ℕ G U)
        ( preserves-leq-right-mul-ℕ U G (succ-ℕ a *ℕ succ-ℕ G)
          ( transitive-leq-ℕ G (succ-ℕ G) (succ-ℕ a *ℕ succ-ℕ G)
            ( leq-left-factor-ℕ (succ-ℕ G) (succ-ℕ a) star)
            ( succ-leq-ℕ G)))

    leq-one-power-error-base-approximate :
      leq-ℕ 1 (power-error-base-approximate U G a)
    leq-one-power-error-base-approximate =
      leq-one-mul-ℕ U (succ-ℕ a *ℕ succ-ℕ G) HU leq-one-succ-mul-ℕ
```

## 冪の誤差の帰納法の一段

$P \le U(Ux)^n$，$x \le a$ なら $Px + ((nY^n)(Ga) + m\cdot 0) \le (n+1)Y^{n+1}$（$Y = Y_a$）．

```agda
  abstract
    leq-step-power-error-approximate :
      (n x P m : ℕ) →
      leq-ℕ P (U *ℕ exp-ℕ (U *ℕ x) n) → leq-ℕ x a →
      leq-ℕ
        ( (P *ℕ x) +ℕ
          ( ( (n *ℕ exp-ℕ (power-error-base-approximate U G a) n) *ℕ (G *ℕ a)) +ℕ
            ( m *ℕ 0)))
        ( succ-ℕ n *ℕ
          exp-ℕ (power-error-base-approximate U G a) (succ-ℕ n))
    leq-step-power-error-approximate n x P m HP Hx =
      concatenate-leq-eq-ℕ
        ( (P *ℕ x) +ℕ (((n *ℕ exp-ℕ Y n) *ℕ (G *ℕ a)) +ℕ (m *ℕ 0)))
        ( preserves-leq-add-ℕ
          { m = P *ℕ x}
          { m' = exp-ℕ Y (succ-ℕ n)}
          { n = ((n *ℕ exp-ℕ Y n) *ℕ (G *ℕ a)) +ℕ (m *ℕ 0)}
          { n' = n *ℕ exp-ℕ Y (succ-ℕ n)}
          ( transitive-leq-ℕ
            ( P *ℕ x)
            ( (U *ℕ exp-ℕ (U *ℕ x) n) *ℕ x)
            ( exp-ℕ Y (succ-ℕ n))
            ( concatenate-eq-leq-ℕ (exp-ℕ Y (succ-ℕ n))
              ( ( ap (_*ℕ x) (commutative-mul-ℕ U (exp-ℕ (U *ℕ x) n))) ∙
                ( associative-mul-ℕ (exp-ℕ (U *ℕ x) n) U x))
              ( preserves-leq-mul-ℕ
                ( exp-ℕ (U *ℕ x) n)
                ( exp-ℕ Y n)
                ( U *ℕ x)
                ( Y)
                ( preserves-leq-exp-base-ℕ n (U *ℕ x) Y HUx)
                ( HUx)))
            ( preserves-leq-left-mul-ℕ x P (U *ℕ exp-ℕ (U *ℕ x) n) HP))
          ( concatenate-eq-leq-ℕ (n *ℕ exp-ℕ Y (succ-ℕ n))
            ( ap
              ( ((n *ℕ exp-ℕ Y n) *ℕ (G *ℕ a)) +ℕ_)
              ( right-zero-law-mul-ℕ m))
            ( concatenate-leq-eq-ℕ
              ( (n *ℕ exp-ℕ Y n) *ℕ (G *ℕ a))
              ( preserves-leq-right-mul-ℕ (n *ℕ exp-ℕ Y n) (G *ℕ a) Y
                ( leq-mul-G-power-error-base-approximate))
              ( associative-mul-ℕ n (exp-ℕ Y n) Y))))
        ( commutative-add-ℕ
          ( exp-ℕ Y (succ-ℕ n))
          ( n *ℕ exp-ℕ Y (succ-ℕ n)))
      where
      Y : ℕ
      Y = power-error-base-approximate U G a
      HUx : leq-ℕ (U *ℕ x) Y
      HUx =
        transitive-leq-ℕ (U *ℕ x) (U *ℕ a) Y
          ( leq-mul-U-power-error-base-approximate)
          ( preserves-leq-right-mul-ℕ U x a Hx)
```

## 因子 $z^n$ の大きさ

$\lVert z\rVert_1 = x \le a$，$Y_a \le Y$，$P = \lVert z^n\rVert_1 \le U(Ux)^n$ なら
$P \le Y^{n+1}$，$GP \le Y^{n+1}$，$Gx \le Y$，$nY_a^n \le nY^n$．

```agda
  module _
    (Y : ℕ) (HY : leq-ℕ (power-error-base-approximate U G a) Y)
    (n x P : ℕ) (Hx : leq-ℕ x a) (HP : leq-ℕ P (U *ℕ exp-ℕ (U *ℕ x) n))
    where

    abstract
      leq-exp-norm-factor-error-approximate :
        leq-ℕ (exp-ℕ (U *ℕ x) n) (exp-ℕ Y n)
      leq-exp-norm-factor-error-approximate =
        preserves-leq-exp-base-ℕ n (U *ℕ x) Y
          ( transitive-leq-ℕ (U *ℕ x) (power-error-base-approximate U G a) Y
            ( HY)
            ( transitive-leq-ℕ (U *ℕ x) (U *ℕ a)
              ( power-error-base-approximate U G a)
              ( leq-mul-U-power-error-base-approximate)
              ( preserves-leq-right-mul-ℕ U x a Hx)))

      leq-norm-factor-error-approximate :
        leq-ℕ P (exp-ℕ Y (succ-ℕ n))
      leq-norm-factor-error-approximate =
        leq-exp-succ-mul-ℕ Y n P
          ( transitive-leq-ℕ P (U *ℕ exp-ℕ (U *ℕ x) n) (Y *ℕ exp-ℕ Y n)
            ( preserves-leq-mul-ℕ U Y (exp-ℕ (U *ℕ x) n) (exp-ℕ Y n)
              ( transitive-leq-ℕ U (power-error-base-approximate U G a) Y
                ( HY)
                ( leq-U-power-error-base-approximate))
              ( leq-exp-norm-factor-error-approximate))
            ( HP))

      leq-generator-norm-factor-error-approximate :
        leq-ℕ (G *ℕ P) (exp-ℕ Y (succ-ℕ n))
      leq-generator-norm-factor-error-approximate =
        leq-exp-succ-mul-ℕ Y n (G *ℕ P)
          ( transitive-leq-ℕ
            ( G *ℕ P)
            ( (G *ℕ U) *ℕ exp-ℕ (U *ℕ x) n)
            ( Y *ℕ exp-ℕ Y n)
            ( preserves-leq-mul-ℕ (G *ℕ U) Y (exp-ℕ (U *ℕ x) n) (exp-ℕ Y n)
              ( transitive-leq-ℕ (G *ℕ U) (power-error-base-approximate U G a) Y
                ( HY)
                ( leq-mul-GU-power-error-base-approximate))
              ( leq-exp-norm-factor-error-approximate))
            ( concatenate-leq-eq-ℕ (G *ℕ P)
              ( preserves-leq-right-mul-ℕ G P (U *ℕ exp-ℕ (U *ℕ x) n) HP)
              ( inv (associative-mul-ℕ G U (exp-ℕ (U *ℕ x) n)))))

      leq-value-factor-error-approximate : leq-ℕ (G *ℕ x) Y
      leq-value-factor-error-approximate =
        transitive-leq-ℕ (G *ℕ x) (power-error-base-approximate U G a) Y
          ( HY)
          ( transitive-leq-ℕ (G *ℕ x) (G *ℕ a)
            ( power-error-base-approximate U G a)
            ( leq-mul-G-power-error-base-approximate)
            ( preserves-leq-right-mul-ℕ G x a Hx))

      leq-error-factor-error-approximate :
        leq-ℕ
          ( n *ℕ exp-ℕ (power-error-base-approximate U G a) n)
          ( n *ℕ exp-ℕ Y n)
      leq-error-factor-error-approximate =
        preserves-leq-right-mul-ℕ n
          ( exp-ℕ (power-error-base-approximate U G a) n)
          ( exp-ℕ Y n)
          ( preserves-leq-exp-base-ℕ n
            ( power-error-base-approximate U G a)
            ( Y)
            ( HY))
```

## 積の一段

$N_1 \le Y^{n_1+o_1}$，$N_2, g \le Y^{n_2+o_2}$，$m \le Y^{n_1}$，$e_1 \le K_1Y^{n_1+j_1}$，$e_2 \le K_2Y^{n_2+j_2}$ と
$o_1+o_2$，$j_1+o_2$，$0+j_2 \le J$ から

$$
N_1N_2 + (e_1g + me_2) \le (1 + K_1 + K_2)\,Y^{(n_1+n_2)+J}.
$$

```agda
abstract
  leq-interchange-add-ℕ :
    (a b c d e : ℕ) → leq-ℕ (b +ℕ d) e →
    leq-ℕ ((a +ℕ b) +ℕ (c +ℕ d)) ((a +ℕ c) +ℕ e)
  leq-interchange-add-ℕ a b c d e H =
    concatenate-eq-leq-ℕ ((a +ℕ c) +ℕ e)
      ( interchange-law-add-add-ℕ a b c d)
      ( preserves-leq-right-add-ℕ (a +ℕ c) (b +ℕ d) e H)

  leq-exp-interchange-add-ℕ :
    (Y a b c d e x : ℕ) → leq-ℕ 1 Y → leq-ℕ (b +ℕ d) e →
    leq-ℕ x (exp-ℕ Y ((a +ℕ b) +ℕ (c +ℕ d))) →
    leq-ℕ x (exp-ℕ Y ((a +ℕ c) +ℕ e))
  leq-exp-interchange-add-ℕ Y a b c d e x HY H K =
    transitive-leq-ℕ x
      ( exp-ℕ Y ((a +ℕ b) +ℕ (c +ℕ d)))
      ( exp-ℕ Y ((a +ℕ c) +ℕ e))
      ( preserves-leq-exp-exponent-ℕ Y
        ( (a +ℕ b) +ℕ (c +ℕ d))
        ( (a +ℕ c) +ℕ e)
        ( HY)
        ( leq-interchange-add-ℕ a b c d e H))
      ( K)

  leq-mul-step-error-approximate :
    (Y n₁ n₂ o₁ o₂ j₁ j₂ J K₁ K₂ N₁ N₂ g m e₁ e₂ : ℕ) → leq-ℕ 1 Y →
    leq-ℕ N₁ (exp-ℕ Y (n₁ +ℕ o₁)) →
    leq-ℕ N₂ (exp-ℕ Y (n₂ +ℕ o₂)) →
    leq-ℕ g (exp-ℕ Y (n₂ +ℕ o₂)) →
    leq-ℕ m (exp-ℕ Y n₁) →
    leq-ℕ e₁ (K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁)) →
    leq-ℕ e₂ (K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂)) →
    leq-ℕ (o₁ +ℕ o₂) J → leq-ℕ (j₁ +ℕ o₂) J → leq-ℕ (0 +ℕ j₂) J →
    leq-ℕ
      ( (N₁ *ℕ N₂) +ℕ ((e₁ *ℕ g) +ℕ (m *ℕ e₂)))
      ( succ-ℕ (K₁ +ℕ K₂) *ℕ exp-ℕ Y ((n₁ +ℕ n₂) +ℕ J))
  leq-mul-step-error-approximate
    Y n₁ n₂ o₁ o₂ j₁ j₂ J K₁ K₂ N₁ N₂ g m e₁ e₂
    HY HN₁ HN₂ Hg Hm He₁ He₂ HJ₁ HJ₂ HJ₃ =
    concatenate-leq-eq-ℕ
      ( (N₁ *ℕ N₂) +ℕ ((e₁ *ℕ g) +ℕ (m *ℕ e₂)))
      ( leq-add-mul-ℕ 1 (K₁ +ℕ K₂) E
        ( N₁ *ℕ N₂)
        ( (e₁ *ℕ g) +ℕ (m *ℕ e₂))
        ( concatenate-leq-eq-ℕ (N₁ *ℕ N₂)
          ( leq-exp-interchange-add-ℕ Y n₁ o₁ n₂ o₂ J (N₁ *ℕ N₂) HY HJ₁
            ( leq-mul-exp-ℕ Y (n₁ +ℕ o₁) (n₂ +ℕ o₂) N₁ N₂ HN₁ HN₂))
          ( inv (left-unit-law-mul-ℕ E)))
        ( leq-add-mul-ℕ K₁ K₂ E
          ( e₁ *ℕ g)
          ( m *ℕ e₂)
          ( transitive-leq-ℕ
            ( e₁ *ℕ g)
            ( K₁ *ℕ (exp-ℕ Y (n₁ +ℕ j₁) *ℕ exp-ℕ Y (n₂ +ℕ o₂)))
            ( K₁ *ℕ E)
            ( preserves-leq-right-mul-ℕ K₁ _ E
              ( leq-exp-interchange-add-ℕ Y n₁ j₁ n₂ o₂ J
                ( exp-ℕ Y (n₁ +ℕ j₁) *ℕ exp-ℕ Y (n₂ +ℕ o₂))
                ( HY)
                ( HJ₂)
                ( leq-mul-exp-ℕ Y (n₁ +ℕ j₁) (n₂ +ℕ o₂)
                  ( exp-ℕ Y (n₁ +ℕ j₁))
                  ( exp-ℕ Y (n₂ +ℕ o₂))
                  ( refl-leq-ℕ (exp-ℕ Y (n₁ +ℕ j₁)))
                  ( refl-leq-ℕ (exp-ℕ Y (n₂ +ℕ o₂))))))
            ( concatenate-leq-eq-ℕ (e₁ *ℕ g)
              ( preserves-leq-mul-ℕ e₁ (K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁))
                g (exp-ℕ Y (n₂ +ℕ o₂)) He₁ Hg)
              ( associative-mul-ℕ K₁ _ _)))
          ( transitive-leq-ℕ
            ( m *ℕ e₂)
            ( K₂ *ℕ (exp-ℕ Y (n₁ +ℕ 0) *ℕ exp-ℕ Y (n₂ +ℕ j₂)))
            ( K₂ *ℕ E)
            ( preserves-leq-right-mul-ℕ K₂ _ E
              ( leq-exp-interchange-add-ℕ Y n₁ 0 n₂ j₂ J
                ( exp-ℕ Y n₁ *ℕ exp-ℕ Y (n₂ +ℕ j₂))
                ( HY)
                ( HJ₃)
                ( leq-mul-exp-ℕ Y n₁ (n₂ +ℕ j₂)
                  ( exp-ℕ Y n₁)
                  ( exp-ℕ Y (n₂ +ℕ j₂))
                  ( refl-leq-ℕ (exp-ℕ Y n₁))
                  ( refl-leq-ℕ (exp-ℕ Y (n₂ +ℕ j₂))))))
            ( concatenate-leq-eq-ℕ (m *ℕ e₂)
              ( preserves-leq-mul-ℕ m (exp-ℕ Y n₁)
                e₂ (K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂)) Hm He₂)
              ( left-swap-mul-ℕ (exp-ℕ Y n₁) K₂ _)))))
      ( ap (_*ℕ E) (commutative-add-ℕ 1 (K₁ +ℕ K₂)))
    where
    E : ℕ
    E = exp-ℕ Y ((n₁ +ℕ n₂) +ℕ J)

  leq-norm-mul-step-error-approximate :
    (Y c n₁ n₂ o₁ o₂ O N₁ N₂ : ℕ) → leq-ℕ 1 Y → leq-ℕ c Y →
    leq-ℕ N₁ (exp-ℕ Y (n₁ +ℕ o₁)) →
    leq-ℕ N₂ (exp-ℕ Y (n₂ +ℕ o₂)) →
    leq-ℕ (succ-ℕ (o₁ +ℕ o₂)) O →
    leq-ℕ (c *ℕ (N₁ *ℕ N₂)) (exp-ℕ Y ((n₁ +ℕ n₂) +ℕ O))
  leq-norm-mul-step-error-approximate Y c n₁ n₂ o₁ o₂ O N₁ N₂ HY Hc HN₁ HN₂ HO =
    leq-exp-interchange-add-ℕ Y n₁ o₁ n₂ (succ-ℕ o₂) O (c *ℕ (N₁ *ℕ N₂)) HY HO
      ( leq-exp-succ-mul-ℕ Y ((n₁ +ℕ o₁) +ℕ (n₂ +ℕ o₂)) (c *ℕ (N₁ *ℕ N₂))
        ( preserves-leq-mul-ℕ c Y (N₁ *ℕ N₂)
          ( exp-ℕ Y ((n₁ +ℕ o₁) +ℕ (n₂ +ℕ o₂)))
          ( Hc)
          ( leq-mul-exp-ℕ Y (n₁ +ℕ o₁) (n₂ +ℕ o₂) N₁ N₂ HN₁ HN₂)))
```

## $v_{ab}$ の ℓ¹ ノルムの上界と $Y$

$N_v = 2(L+1)U^2$ とすると $U \le N_v$，$Y_{N_v} = U(N_v+1)(G+1) \le Y = 3(L+1)U^3(G+1)$．

```agda
norm-node-error-term-approximate : (U L : ℕ) → ℕ
norm-node-error-term-approximate U L = 2 *ℕ (succ-ℕ L *ℕ (U *ℕ U))

module _
  (U G L : ℕ) (HU : leq-ℕ 1 U)
  where

  abstract
    leq-one-square-error-term-approximate :
      leq-ℕ 1 (succ-ℕ L *ℕ (U *ℕ U))
    leq-one-square-error-term-approximate =
      leq-one-mul-ℕ (succ-ℕ L) (U *ℕ U) star (leq-one-mul-ℕ U U HU HU)

    leq-double-error-term-approximate :
      (x : ℕ) → leq-ℕ x (succ-ℕ L *ℕ (U *ℕ U)) →
      leq-ℕ x (norm-node-error-term-approximate U L)
    leq-double-error-term-approximate x H =
      transitive-leq-ℕ x
        ( succ-ℕ L *ℕ (U *ℕ U))
        ( norm-node-error-term-approximate U L)
        ( leq-add-ℕ' (succ-ℕ L *ℕ (U *ℕ U)) (0 +ℕ (succ-ℕ L *ℕ (U *ℕ U))))
        ( H)

    leq-size-norm-node-error-term-approximate :
      leq-ℕ U (norm-node-error-term-approximate U L)
    leq-size-norm-node-error-term-approximate =
      leq-double-error-term-approximate U
        ( transitive-leq-ℕ U (U *ℕ U) (succ-ℕ L *ℕ (U *ℕ U))
          ( leq-left-factor-ℕ (U *ℕ U) (succ-ℕ L) star)
          ( leq-right-factor-ℕ U U HU))

    eq-error-base-approximate :
      U *ℕ ((3 *ℕ (succ-ℕ L *ℕ (U *ℕ U))) *ℕ succ-ℕ G) ＝
      error-base-approximate U G L
    eq-error-base-approximate =
      ( ap (U *ℕ_) (associative-mul-ℕ 3 (succ-ℕ L *ℕ (U *ℕ U)) (succ-ℕ G))) ∙
      ( left-swap-mul-ℕ U 3 ((succ-ℕ L *ℕ (U *ℕ U)) *ℕ succ-ℕ G)) ∙
      ( ap
        ( 3 *ℕ_)
        ( ( ap (U *ℕ_) (associative-mul-ℕ (succ-ℕ L) (U *ℕ U) (succ-ℕ G))) ∙
          ( left-swap-mul-ℕ U (succ-ℕ L) ((U *ℕ U) *ℕ succ-ℕ G)) ∙
          ( ap
            ( succ-ℕ L *ℕ_)
            ( ( inv (associative-mul-ℕ U (U *ℕ U) (succ-ℕ G))) ∙
              ( ap
                ( _*ℕ succ-ℕ G)
                ( ( commutative-mul-ℕ U (U *ℕ U)) ∙
                  ( ap (_*ℕ U) (inv (ap (_*ℕ U) (left-unit-law-mul-ℕ U))))))))))

    leq-power-error-base-error-term-approximate :
      leq-ℕ
        ( power-error-base-approximate U G (norm-node-error-term-approximate U L))
        ( error-base-approximate U G L)
    leq-power-error-base-error-term-approximate =
      concatenate-leq-eq-ℕ
        ( power-error-base-approximate U G (norm-node-error-term-approximate U L))
        ( preserves-leq-right-mul-ℕ U
          ( succ-ℕ (norm-node-error-term-approximate U L) *ℕ succ-ℕ G)
          ( (3 *ℕ (succ-ℕ L *ℕ (U *ℕ U))) *ℕ succ-ℕ G)
          ( preserves-leq-left-mul-ℕ (succ-ℕ G)
            ( succ-ℕ (norm-node-error-term-approximate U L))
            ( 3 *ℕ (succ-ℕ L *ℕ (U *ℕ U)))
            ( preserves-leq-right-add-ℕ
              ( norm-node-error-term-approximate U L)
              ( 1)
              ( succ-ℕ L *ℕ (U *ℕ U))
              ( leq-one-square-error-term-approximate))))
        ( eq-error-base-approximate)

    leq-one-error-base-approximate : leq-ℕ 1 (error-base-approximate U G L)
    leq-one-error-base-approximate =
      leq-one-mul-ℕ 3 (succ-ℕ L *ℕ (exp-ℕ U 3 *ℕ succ-ℕ G)) star
        ( leq-one-mul-ℕ (succ-ℕ L) (exp-ℕ U 3 *ℕ succ-ℕ G) star
          ( leq-one-mul-ℕ (exp-ℕ U 3) (succ-ℕ G) (leq-one-exp-ℕ U 3 HU) star))

    leq-size-error-base-approximate : leq-ℕ U (error-base-approximate U G L)
    leq-size-error-base-approximate =
      transitive-leq-ℕ U
        ( power-error-base-approximate U G (norm-node-error-term-approximate U L))
        ( error-base-approximate U G L)
        ( leq-power-error-base-error-term-approximate)
        ( leq-U-power-error-base-approximate U G
          ( norm-node-error-term-approximate U L)
          ( HU))
```

## 最後の段：$\mathrm{Err}(T,H)$ で抑える

$C = c_\alpha^{(L-a)h}c_\gamma^{(L-b)h}$（$c_\alpha, c_\gamma \le Y$）と，$(PQ)R$ の誤差
$e \le (2 + t + ah + bh)\,Y^{t+ah+bh+4}$ について $Ce \le \mathrm{Err}(T,H)$．

```agda
module _
  (U G L T H t h a b cα cγ e : ℕ)
  where

  abstract
    eq-exponent-error-term-approximate :
      leq-ℕ a L → leq-ℕ b L →
      ( (dist-ℕ L a *ℕ h) +ℕ (dist-ℕ L b *ℕ h)) +ℕ
      ( ((t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)) +ℕ 4) ＝
      (t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4
    eq-exponent-error-term-approximate Ha Hb =
      ( inv (associative-add-ℕ (A +ℕ B) ((t +ℕ a') +ℕ b') 4)) ∙
      ( ap
        ( _+ℕ 4)
        ( ( ap (A +ℕ B +ℕ_) (associative-add-ℕ t a' b')) ∙
          ( left-swap-add-ℕ (A +ℕ B) t (a' +ℕ b')) ∙
          ( ap
            ( t +ℕ_)
            ( ( interchange-law-add-add-ℕ A B a' b') ∙
              ( ap-add-ℕ
                ( split-exponent-coordinate-term-auxiliary L a h Ha)
                ( split-exponent-coordinate-term-auxiliary L b h Hb)) ∙
              ( ap (_+ℕ (L *ℕ h)) (inv (left-unit-law-add-ℕ (L *ℕ h))))))))
      where
      A B a' b' : ℕ
      A = dist-ℕ L a *ℕ h
      B = dist-ℕ L b *ℕ h
      a' = a *ℕ h
      b' = b *ℕ h

    leq-coefficient-error-term-approximate :
      leq-ℕ a L → leq-ℕ b L → leq-ℕ t T → leq-ℕ h H →
      leq-ℕ
        ( succ-ℕ (succ-ℕ (t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)))
        ( 2 *ℕ succ-ℕ (exponent-error-term-approximate L T H +ℕ U))
    leq-coefficient-error-term-approximate Ha Hb Ht Hh =
      concatenate-eq-leq-ℕ
        ( 2 *ℕ succ-ℕ (S +ℕ U))
        ( ap succ-ℕ (left-successor-law-add-ℕ (t +ℕ (a *ℕ h)) (b *ℕ h)))
        ( transitive-leq-ℕ
          ( succ-ℕ ((t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)))
          ( succ-ℕ (S +ℕ U))
          ( (0 +ℕ succ-ℕ (S +ℕ U)) +ℕ (S +ℕ U))
          ( concatenate-leq-eq-ℕ
            ( succ-ℕ (S +ℕ U))
            ( leq-add-ℕ (succ-ℕ (S +ℕ U)) (S +ℕ U))
            ( ap (_+ℕ (S +ℕ U)) (inv (left-unit-law-add-ℕ (succ-ℕ (S +ℕ U))))))
          ( transitive-leq-ℕ
            ( (t +ℕ (a *ℕ h)) +ℕ (b *ℕ h))
            ( S)
            ( S +ℕ U)
            ( leq-add-ℕ S U)
            ( transitive-leq-ℕ
              ( (t +ℕ (a *ℕ h)) +ℕ (b *ℕ h))
              ( t +ℕ 2 *ℕ (L *ℕ h))
              ( S)
              ( preserves-leq-add-ℕ
                { m = t} {m' = T}
                { n = 2 *ℕ (L *ℕ h)} {n' = 2 *ℕ (L *ℕ H)}
                ( Ht)
                ( preserves-leq-right-mul-ℕ 2 (L *ℕ h) (L *ℕ H)
                  ( preserves-leq-right-mul-ℕ L h H Hh)))
              ( concatenate-eq-leq-ℕ
                ( t +ℕ 2 *ℕ (L *ℕ h))
                ( associative-add-ℕ t (a *ℕ h) (b *ℕ h))
                ( preserves-leq-right-add-ℕ t
                  ( (a *ℕ h) +ℕ (b *ℕ h))
                  ( 2 *ℕ (L *ℕ h))
                  ( concatenate-leq-eq-ℕ
                    ( (a *ℕ h) +ℕ (b *ℕ h))
                    ( preserves-leq-add-ℕ
                      { m = a *ℕ h} {m' = L *ℕ h}
                      { n = b *ℕ h} {n' = L *ℕ h}
                      ( preserves-leq-left-mul-ℕ h a L Ha)
                      ( preserves-leq-left-mul-ℕ h b L Hb))
                    ( ap
                      ( _+ℕ (L *ℕ h))
                      ( inv (left-unit-law-add-ℕ (L *ℕ h))))))))))
      where
      S : ℕ
      S = exponent-error-term-approximate L T H

    leq-final-error-term-approximate :
      leq-ℕ 1 U → leq-ℕ a L → leq-ℕ b L → leq-ℕ t T → leq-ℕ h H →
      leq-ℕ cα (error-base-approximate U G L) →
      leq-ℕ cγ (error-base-approximate U G L) →
      leq-ℕ e
        ( succ-ℕ (succ-ℕ (t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)) *ℕ
          exp-ℕ
            ( error-base-approximate U G L)
            ( ((t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)) +ℕ 4)) →
      leq-ℕ
        ( (exp-ℕ cα (dist-ℕ L a *ℕ h) *ℕ exp-ℕ cγ (dist-ℕ L b *ℕ h)) *ℕ e)
        ( error-term-approximate U G L T H)
    leq-final-error-term-approximate HU Ha Hb Ht Hh Hα Hγ He =
      transitive-leq-ℕ
        ( (exp-ℕ cα A *ℕ exp-ℕ cγ B) *ℕ e)
        ( K *ℕ exp-ℕ Y ((t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4))
        ( error-term-approximate U G L T H)
        ( concatenate-leq-eq-ℕ
          ( K *ℕ exp-ℕ Y ((t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4))
          ( preserves-leq-mul-ℕ K (2 *ℕ succ-ℕ (S +ℕ U))
            ( exp-ℕ Y ((t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4))
            ( exp-ℕ Y (S +ℕ 4))
            ( leq-coefficient-error-term-approximate Ha Hb Ht Hh)
            ( preserves-leq-exp-exponent-ℕ Y
              ( (t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4)
              ( S +ℕ 4)
              ( HY)
              ( preserves-leq-left-add-ℕ 4 (t +ℕ 2 *ℕ (L *ℕ h)) S
                ( preserves-leq-add-ℕ
                  { m = t} {m' = T}
                  { n = 2 *ℕ (L *ℕ h)} {n' = 2 *ℕ (L *ℕ H)}
                  ( Ht)
                  ( preserves-leq-right-mul-ℕ 2 (L *ℕ h) (L *ℕ H)
                    ( preserves-leq-right-mul-ℕ L h H Hh))))))
          ( associative-mul-ℕ 2 (succ-ℕ (S +ℕ U)) (exp-ℕ Y (S +ℕ 4))))
        ( transitive-leq-ℕ
          ( (exp-ℕ cα A *ℕ exp-ℕ cγ B) *ℕ e)
          ( (exp-ℕ Y A *ℕ exp-ℕ Y B) *ℕ (K *ℕ exp-ℕ Y s₄))
          ( K *ℕ exp-ℕ Y ((t +ℕ 2 *ℕ (L *ℕ h)) +ℕ 4))
          ( leq-eq-ℕ _ _
            ( ( left-swap-mul-ℕ (exp-ℕ Y A *ℕ exp-ℕ Y B) K (exp-ℕ Y s₄)) ∙
              ( ap
                ( K *ℕ_)
                ( ( ap
                    ( _*ℕ exp-ℕ Y s₄)
                    ( inv (left-distributive-exp-add-ℕ Y A B))) ∙
                  ( inv (left-distributive-exp-add-ℕ Y (A +ℕ B) s₄)) ∙
                  ( ap (exp-ℕ Y) (eq-exponent-error-term-approximate Ha Hb))))))
          ( preserves-leq-mul-ℕ
            ( exp-ℕ cα A *ℕ exp-ℕ cγ B)
            ( exp-ℕ Y A *ℕ exp-ℕ Y B)
            ( e)
            ( K *ℕ exp-ℕ Y s₄)
            ( preserves-leq-mul-ℕ (exp-ℕ cα A) (exp-ℕ Y A) (exp-ℕ cγ B) (exp-ℕ Y B)
              ( preserves-leq-exp-base-ℕ A cα Y Hα)
              ( preserves-leq-exp-base-ℕ B cγ Y Hγ))
            ( He)))
      where
      Y A B K S s₄ : ℕ
      Y = error-base-approximate U G L
      A = dist-ℕ L a *ℕ h
      B = dist-ℕ L b *ℕ h
      K = succ-ℕ (succ-ℕ (t +ℕ (a *ℕ h)) +ℕ (b *ℕ h))
      S = exponent-error-term-approximate L T H
      s₄ = ((t +ℕ (a *ℕ h)) +ℕ (b *ℕ h)) +ℕ 4
      HY : leq-ℕ 1 Y
      HY = leq-one-error-base-approximate U G L HU
```

## 参考文献

- 自前の計算で，特定の文献には依っていない（`Gelfond.Approximate.Errors` の導出を，自然数の不等式に書き直した）．
- `Gelfond/Parameters/Inequalities`（段階 A のパラメータの選び方）の冪の単調性の補題を使った．
