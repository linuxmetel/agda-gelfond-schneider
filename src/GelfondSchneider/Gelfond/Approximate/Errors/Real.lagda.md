# 値の誤差（E）：複素数の差の評価

`Gelfond.Approximate.Errors` の補助モジュール．座標系によらない，複素数の差 $x - y$ の大きさの評価をまとめる．
誤差は「自然数 $\times\ \eta$」（$\eta \ge 0$）の形で持ち歩く．

| 名前 | 内容 |
|---|---|
| `leq-right-mul-real-ℕ` | $a \le b \Rightarrow a\eta \le b\eta$ |
| `add-right-mul-real-ℕ` | $a\eta + b\eta = (a+b)\eta$ |
| `magnitude-swap-diff-ℂ₀` | $\lvert x - y\rvert = \lvert y - x\rvert$ |
| `leq-magnitude-sum-ℂ₀` | 各項が $\lvert x_i\rvert \le b_i c$ なら $\lvert\sum x_i\rvert \le (\sum b_i) c$ |
| `leq-magnitude-diff-sum-ℂ₀` | 各項が $\lvert x_i - y_i\rvert \le b_i\eta$ なら $\lvert\sum x_i - \sum y_i\rvert \le (\sum b_i)\eta$ |
| `leq-magnitude-power-ℂ₀` | $\lvert z\rvert \le M \Rightarrow \lvert z^n\rvert \le M^n$ |
| `leq-magnitude-diff-mul-ℂ₀` | 積の誤差の伝播 |
| `leq-magnitude-diff-left-mul-complex-ℕ` | $\lvert Cz - Cw\rvert \le C\,e\,\eta$ |

```agda
module GelfondSchneider.Gelfond.Approximate.Errors.Real where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.raising-universe-levels-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.Inequalities
  using (magnitude-zero-commutative-ring-ℂ)
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (eq-one-commutative-ring-ℂ₀)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
  using (mul-real-ℕ)
open import GelfondSchneider.Gelfond.Schwarz.Basics
  using (magnitude-complex-ℕ)
```

</details>

## 自然数 $\times\ \eta$ の算術

```agda
diff-ℂ₀ : ℂ lzero → ℂ lzero → ℂ lzero
diff-ℂ₀ = right-subtraction-Commutative-Ring commutative-ring-ℂ₀

module _
  (η : ℝ lzero) (Hη : leq-ℝ zero-ℝ η)
  where

  nonnegative-error-ℝ : ℝ⁰⁺ lzero
  nonnegative-error-ℝ = (η , Hη)

  abstract
    leq-right-mul-real-ℕ :
      (a b : ℕ) → leq-ℕ a b → leq-ℝ (real-ℕ a *ℝ η) (real-ℕ b *ℝ η)
    leq-right-mul-real-ℕ a b H =
      preserves-leq-right-mul-ℝ⁰⁺ nonnegative-error-ℝ (preserves-leq-real-ℕ H)

    add-right-mul-real-ℕ :
      (a b : ℕ) →
      (real-ℕ a *ℝ η) +ℝ (real-ℕ b *ℝ η) ＝ real-ℕ (a +ℕ b) *ℝ η
    add-right-mul-real-ℕ a b =
      ( inv (right-distributive-mul-add-ℝ (real-ℕ a) (real-ℕ b) η)) ∙
      ( ap (_*ℝ η) (add-real-ℕ a b))

    is-nonnegative-right-mul-real-ℕ :
      (a : ℕ) → leq-ℝ zero-ℝ (real-ℕ a *ℝ η)
    is-nonnegative-right-mul-real-ℕ a =
      is-nonnegative-real-ℝ⁰⁺
        ( mul-ℝ⁰⁺ (nonnegative-real-ℕ a) nonnegative-error-ℝ)
```

## 差の大きさ

```agda
abstract
  magnitude-swap-diff-ℂ₀ :
    (x y : ℂ lzero) →
    magnitude-ℂ (diff-ℂ₀ x y) ＝ magnitude-ℂ (diff-ℂ₀ y x)
  magnitude-swap-diff-ℂ₀ x y =
    ( ap magnitude-ℂ
      ( ( inv
          ( neg-neg-Commutative-Ring commutative-ring-ℂ₀ (diff-ℂ₀ x y))) ∙
        ( ap
          ( neg-Commutative-Ring commutative-ring-ℂ₀)
          ( ( distributive-neg-add-Commutative-Ring commutative-ring-ℂ₀ x
              ( neg-ℂ y)) ∙
            ( ap
              ( add-ℂ (neg-ℂ x))
              ( neg-neg-Commutative-Ring commutative-ring-ℂ₀ y)) ∙
            ( commutative-add-Commutative-Ring commutative-ring-ℂ₀
              ( neg-ℂ x)
              ( y)))))) ∙
    ( magnitude-neg-ℂ (diff-ℂ₀ y x))

  eq-zero-magnitude-zero-ℂ₀ :
    magnitude-ℂ (zero-Commutative-Ring commutative-ring-ℂ₀) ＝ zero-ℝ
  eq-zero-magnitude-zero-ℂ₀ =
    magnitude-zero-commutative-ring-ℂ lzero ∙ inv (eq-raise-ℝ zero-ℝ)

  magnitude-diff-self-ℂ₀ :
    (x : ℂ lzero) → magnitude-ℂ (diff-ℂ₀ x x) ＝ zero-ℝ
  magnitude-diff-self-ℂ₀ x =
    ( ap magnitude-ℂ
      ( right-inverse-law-add-Commutative-Ring commutative-ring-ℂ₀ x)) ∙
    ( eq-zero-magnitude-zero-ℂ₀)
```

## 和の評価

```agda
module _
  (c : ℝ lzero) (Hc : leq-ℝ zero-ℝ c)
  where

  abstract
    leq-magnitude-sum-ℂ₀ :
      (n : ℕ) (x : Fin n → ℂ lzero) (b : Fin n → ℕ) →
      ((i : Fin n) → leq-ℝ (magnitude-ℂ (x i)) (real-ℕ (b i) *ℝ c)) →
      leq-ℝ
        ( magnitude-ℂ (sum-ℂ₀ n x))
        ( real-ℕ (sum-fin-sequence-ℕ n b) *ℝ c)
    leq-magnitude-sum-ℂ₀ zero-ℕ x b H =
      transitive-leq-ℝ _ _ _
        ( is-nonnegative-right-mul-real-ℕ c Hc zero-ℕ)
        ( leq-eq-ℝ eq-zero-magnitude-zero-ℂ₀)
    leq-magnitude-sum-ℂ₀ (succ-ℕ n) x b H =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( add-right-mul-real-ℕ c Hc
              ( sum-fin-sequence-ℕ n (b ∘ inl-Fin n))
              ( b (neg-one-Fin n))))
          ( preserves-leq-add-ℝ
            ( leq-magnitude-sum-ℂ₀ n (x ∘ inl-Fin n) (b ∘ inl-Fin n)
              ( H ∘ inl-Fin n))
            ( H (neg-one-Fin n))))
        ( triangle-inequality-magnitude-ℂ
          ( sum-ℂ₀ n (x ∘ inl-Fin n))
          ( x (neg-one-Fin n)))

module _
  (η : ℝ lzero) (Hη : leq-ℝ zero-ℝ η)
  where

  abstract
    leq-magnitude-diff-sum-ℂ₀ :
      (n : ℕ) (x y : Fin n → ℂ lzero) (b : Fin n → ℕ) →
      ( (i : Fin n) →
        leq-ℝ (magnitude-ℂ (diff-ℂ₀ (x i) (y i))) (real-ℕ (b i) *ℝ η)) →
      leq-ℝ
        ( magnitude-ℂ (diff-ℂ₀ (sum-ℂ₀ n x) (sum-ℂ₀ n y)))
        ( real-ℕ (sum-fin-sequence-ℕ n b) *ℝ η)
    leq-magnitude-diff-sum-ℂ₀ zero-ℕ x y b H =
      transitive-leq-ℝ _ _ _
        ( is-nonnegative-right-mul-real-ℕ η Hη zero-ℕ)
        ( leq-eq-ℝ (magnitude-diff-self-ℂ₀ _))
    leq-magnitude-diff-sum-ℂ₀ (succ-ℕ n) x y b H =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( add-right-mul-real-ℕ η Hη
              ( sum-fin-sequence-ℕ n (b ∘ inl-Fin n))
              ( b (neg-one-Fin n))))
          ( preserves-leq-add-ℝ
            ( leq-magnitude-diff-sum-ℂ₀ n (x ∘ inl-Fin n) (y ∘ inl-Fin n)
              ( b ∘ inl-Fin n)
              ( H ∘ inl-Fin n))
            ( H (neg-one-Fin n))))
        ( transitive-leq-ℝ _ _ _
          ( triangle-inequality-magnitude-ℂ
            ( diff-ℂ₀ (sum-ℂ₀ n (x ∘ inl-Fin n)) (sum-ℂ₀ n (y ∘ inl-Fin n)))
            ( diff-ℂ₀ (x (neg-one-Fin n)) (y (neg-one-Fin n))))
          ( leq-eq-ℝ
            ( ap magnitude-ℂ
              ( interchange-add-right-subtraction-Commutative-Ring
                ( commutative-ring-ℂ₀)
                ( sum-ℂ₀ n (x ∘ inl-Fin n))
                ( x (neg-one-Fin n))
                ( sum-ℂ₀ n (y ∘ inl-Fin n))
                ( y (neg-one-Fin n))))))
```

## 冪の大きさ

```agda
abstract
  leq-magnitude-power-ℂ₀ :
    (n : ℕ) (z : ℂ lzero) (M : ℕ) → leq-ℝ (magnitude-ℂ z) (real-ℕ M) →
    leq-ℝ (magnitude-ℂ (power-ℂ₀ n z)) (real-ℕ (exp-ℕ M n))
  leq-magnitude-power-ℂ₀ zero-ℕ z M H =
    leq-eq-ℝ
      ( ap magnitude-ℂ (inv eq-one-commutative-ring-ℂ₀) ∙ magnitude-one-ℂ)
  leq-magnitude-power-ℂ₀ (succ-ℕ n) z M H =
    transitive-leq-ℝ _ _ _
      ( transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (mul-real-ℕ (exp-ℕ M n) M))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ (exp-ℕ M n)) H)
          ( preserves-leq-right-mul-ℝ⁰⁺
            ( nonnegative-magnitude-ℂ z)
            ( leq-magnitude-power-ℂ₀ n z M H))))
      ( leq-eq-ℝ
        ( ( ap magnitude-ℂ
            ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n z)) ∙
          ( distributive-magnitude-mul-ℂ (power-ℂ₀ n z) z)))
```

## 積の誤差の伝播

$Z - xy = (Z - XW) + \bigl((X - x)W + x(W - y)\bigr)$ から

$$
\lvert Z - xy\rvert \le \lvert Z - XW\rvert + \lvert X - x\rvert\,\lvert W\rvert + \lvert x\rvert\,\lvert W - y\rvert .
$$

```agda
abstract
  rearrange-diff-mul-ℂ₀ :
    (Z X W x y : ℂ lzero) →
    diff-ℂ₀ Z (mul-ℂ x y) ＝
    add-ℂ
      ( diff-ℂ₀ Z (mul-ℂ X W))
      ( add-ℂ (mul-ℂ (diff-ℂ₀ X x) W) (mul-ℂ x (diff-ℂ₀ W y)))
  rearrange-diff-mul-ℂ₀ Z X W x y =
    ( inv
      ( add-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
        ( Z)
        ( mul-ℂ X W)
        ( mul-ℂ x y))) ∙
    ( ap
      ( add-ℂ (diff-ℂ₀ Z (mul-ℂ X W)))
      ( ( inv
          ( add-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
            ( mul-ℂ X W)
            ( mul-ℂ x W)
            ( mul-ℂ x y))) ∙
        ( ap-add-ℂ
          ( inv
            ( right-distributive-mul-right-subtraction-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( X)
              ( x)
              ( W)))
          ( inv
            ( left-distributive-mul-right-subtraction-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( x)
              ( W)
              ( y))))))

module _
  (η : ℝ lzero) (Hη : leq-ℝ zero-ℝ η)
  where

  abstract
    eq-right-mul-mul-real-ℕ :
      (a g : ℕ) →
      (real-ℕ a *ℝ η) *ℝ real-ℕ g ＝ real-ℕ (a *ℕ g) *ℝ η
    eq-right-mul-mul-real-ℕ a g =
      ( right-swap-mul-ℝ (real-ℕ a) η (real-ℕ g)) ∙
      ( ap (_*ℝ η) (mul-real-ℕ a g))

    eq-left-mul-mul-real-ℕ :
      (m a : ℕ) →
      real-ℕ m *ℝ (real-ℕ a *ℝ η) ＝ real-ℕ (m *ℕ a) *ℝ η
    eq-left-mul-mul-real-ℕ m a =
      ( inv (associative-mul-ℝ (real-ℕ m) (real-ℕ a) η)) ∙
      ( ap (_*ℝ η) (mul-real-ℕ m a))

    leq-magnitude-diff-mul-ℂ₀ :
      (Z X W x y : ℂ lzero) (e₀ e₁ g m e₂ : ℕ) →
      leq-ℝ (magnitude-ℂ (diff-ℂ₀ Z (mul-ℂ X W))) (real-ℕ e₀ *ℝ η) →
      leq-ℝ (magnitude-ℂ (diff-ℂ₀ X x)) (real-ℕ e₁ *ℝ η) →
      leq-ℝ (magnitude-ℂ W) (real-ℕ g) →
      leq-ℝ (magnitude-ℂ x) (real-ℕ m) →
      leq-ℝ (magnitude-ℂ (diff-ℂ₀ W y)) (real-ℕ e₂ *ℝ η) →
      leq-ℝ
        ( magnitude-ℂ (diff-ℂ₀ Z (mul-ℂ x y)))
        ( real-ℕ (e₀ +ℕ ((e₁ *ℕ g) +ℕ (m *ℕ e₂))) *ℝ η)
    leq-magnitude-diff-mul-ℂ₀ Z X W x y e₀ e₁ g m e₂ H₀ H₁ HW Hx H₂ =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ( ap
                ( (real-ℕ e₀ *ℝ η) +ℝ_)
                ( add-right-mul-real-ℕ η Hη (e₁ *ℕ g) (m *ℕ e₂))) ∙
              ( add-right-mul-real-ℕ η Hη e₀ ((e₁ *ℕ g) +ℕ (m *ℕ e₂)))))
          ( preserves-leq-add-ℝ
            ( H₀)
            ( transitive-leq-ℝ _ _ _
              ( preserves-leq-add-ℝ
                ( transitive-leq-ℝ _ _ _
                  ( leq-eq-ℝ (eq-right-mul-mul-real-ℕ e₁ g))
                  ( transitive-leq-ℝ _ _ _
                    ( preserves-leq-left-mul-ℝ⁰⁺
                      ( mul-ℝ⁰⁺ (nonnegative-real-ℕ e₁) (η , Hη))
                      ( HW))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-right-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ W)
                        ( H₁))
                      ( leq-eq-ℝ
                        ( distributive-magnitude-mul-ℂ (diff-ℂ₀ X x) W)))))
                ( transitive-leq-ℝ _ _ _
                  ( leq-eq-ℝ (eq-left-mul-mul-real-ℕ m e₂))
                  ( transitive-leq-ℝ _ _ _
                    ( preserves-leq-right-mul-ℝ⁰⁺
                      ( mul-ℝ⁰⁺ (nonnegative-real-ℕ e₂) (η , Hη))
                      ( Hx))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-left-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ x)
                        ( H₂))
                      ( leq-eq-ℝ
                        ( distributive-magnitude-mul-ℂ x (diff-ℂ₀ W y)))))))
              ( triangle-inequality-magnitude-ℂ
                ( mul-ℂ (diff-ℂ₀ X x) W)
                ( mul-ℂ x (diff-ℂ₀ W y))))))
        ( transitive-leq-ℝ _ _ _
          ( triangle-inequality-magnitude-ℂ
            ( diff-ℂ₀ Z (mul-ℂ X W))
            ( add-ℂ (mul-ℂ (diff-ℂ₀ X x) W) (mul-ℂ x (diff-ℂ₀ W y))))
          ( leq-eq-ℝ (ap magnitude-ℂ (rearrange-diff-mul-ℂ₀ Z X W x y))))
```

## 自然数倍

```agda
    leq-magnitude-diff-left-mul-complex-ℕ :
      (C : ℕ) (z w : ℂ lzero) (e : ℕ) →
      leq-ℝ (magnitude-ℂ (diff-ℂ₀ z w)) (real-ℕ e *ℝ η) →
      leq-ℝ
        ( magnitude-ℂ (diff-ℂ₀ (mul-ℂ (complex-ℕ C) z) (mul-ℂ (complex-ℕ C) w)))
        ( real-ℕ (C *ℕ e) *ℝ η)
    leq-magnitude-diff-left-mul-complex-ℕ C z w e H =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (eq-left-mul-mul-real-ℕ C e))
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ C) H))
        ( leq-eq-ℝ
          ( ( ap magnitude-ℂ
              ( inv
                ( left-distributive-mul-right-subtraction-Commutative-Ring
                  ( commutative-ring-ℂ₀)
                  ( complex-ℕ C)
                  ( z)
                  ( w)))) ∙
            ( distributive-magnitude-mul-ℂ (complex-ℕ C) (diff-ℂ₀ z w)) ∙
            ( ap (_*ℝ magnitude-ℂ (diff-ℂ₀ z w)) (magnitude-complex-ℕ C))))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（三角不等式と $\lvert zw\rvert = \lvert z\rvert\lvert w\rvert$ による標準的な評価）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/commutative-rings`（`add-right-subtraction-Commutative-Ring`，
  `interchange-add-right-subtraction-Commutative-Ring`，`…-distributive-mul-right-subtraction-Commutative-Ring`），
  `complex-numbers/magnitude-complex-numbers`（`magnitude-neg-ℂ`，`distributive-magnitude-mul-ℂ`，`magnitude-one-ℂ`），
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-left-mul-ℝ⁰⁺` など），
  `real-numbers/addition-real-numbers`（`add-real-ℕ`）．
