# 近似版の小さな根

$P(x) = \sum_{i \le m} c_i x^i$（$c \ne 0$，$\lvert c_i\rvert \le B$），$K \ge 1$，$K \ge (m+1)B$，$2\lvert x\rvert K \le 1$ なら

$$
\lvert x\rvert^{m} \le 2\,\lvert P(x)\rvert .
$$

近似 Liouville（`Gelfond.Approximate.Liouville`）で，$P(\xi)$ が小さいことから $\xi$ が小さいことを導くのに使う．
$(1-\lvert x\rvert K)\lvert x\rvert^{m} \le \lvert P(x)\rvert$ の形を，$2\lvert x\rvert K \le 1$ の場合に特殊化したものである．

## 方針

$m$ の帰納法．「最小の添字」も可逆性の場合分けも使わない（$c_0 = 0$ かどうかは ℤ で決定可能）．

- `ev-integer-coefficients-ℂ` は `Gelfond/Liouville/SmallRoots` の `evaluate-integer-polynomial-ℂ` と同じ式なので（`refl`），
  `compute-succ-evaluate-integer-polynomial-ℂ`，`leq-magnitude-evaluate-integer-polynomial-ℂ`，
  `leq-one-magnitude-complex-ℤ`，`decide-zero-or-inr-Fin` をそのまま使える．
- $\lvert x\rvert \le 1/2$（$2\lvert x\rvert K \le 1$，$K \ge 1$ から），$\lvert x\rvert^m \le 1$．
- $c_0 \ne 0$：逆三角不等式 $\lvert c_0 + xP'\rvert \ge \lvert c_0\rvert - \lvert x\rvert\lvert P'\rvert$．
- $c_0 = 0$：$P(x) = xP'(x)$，帰納法の仮定に同じ $K$（$mB \le (m+1)B \le K$）を渡す．
  $m = 0$ で $c_0 = 0$ の場合は $c \ne 0$ に矛盾する．

```agda
module GelfondSchneider.Gelfond.Approximate.SmallRoots where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.unit-type
open import foundation.function-types
open import foundation.binary-transport
open import foundation.transport-along-identifications

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.equality-integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.commutative-rings

open import group-theory.abelian-groups

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
  using (ev-integer-coefficients-ℂ)
open import GelfondSchneider.Analysis.Magnitude
  using (triangle-inequality-magnitude-ℂ)
open import GelfondSchneider.Gelfond.Liouville.SmallRoots
  using
    ( decide-zero-or-inr-Fin
    ; leq-one-magnitude-complex-ℤ
    ; complex-zero-ℤ
    ; evaluate-integer-polynomial-ℂ
    ; compute-succ-evaluate-integer-polynomial-ℂ
    ; leq-magnitude-evaluate-integer-polynomial-ℂ)
```

</details>

## 実数の小さな補題

$1 \le a + b$，$2b \le 1$ なら $1 \le 2a$（$1 + 1 = 2\cdot 1 \le 2a + 2b \le 2a + 1$）．

```agda
abstract
  leq-one-double-left-summand-ℝ :
    (a b : ℝ lzero) →
    leq-ℝ one-ℝ (a +ℝ b) → leq-ℝ (real-ℕ 2 *ℝ b) one-ℝ →
    leq-ℝ one-ℝ (real-ℕ 2 *ℝ a)
  leq-one-double-left-summand-ℝ a b H K =
    reflects-leq-right-add-ℝ one-ℝ one-ℝ (real-ℕ 2 *ℝ a)
      ( transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-add-ℝ (real-ℕ 2 *ℝ a) _ _ K)
          ( transitive-leq-ℝ _ _ _
            ( leq-eq-ℝ (left-distributive-mul-add-ℝ (real-ℕ 2) a b))
            ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ 2) H)))
        ( leq-eq-ℝ (inv (left-mul-real-ℕ 2 one-ℝ))))

  leq-double-nonnegative-ℝ :
    (y : ℝ⁰⁺ lzero) → leq-ℝ (real-ℝ⁰⁺ y) (real-ℕ 2 *ℝ real-ℝ⁰⁺ y)
  leq-double-nonnegative-ℝ y =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-right-mul-ℝ⁰⁺ y (preserves-leq-real-ℕ {1} {2} star))
      ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ (real-ℝ⁰⁺ y))))
```

## 小さい $x$ の大きさ

$2\lvert x\rvert K \le 1$，$K \ge 1$ なら $\lvert x\rvert \le \lvert x\rvert K \le 2\lvert x\rvert K \le 1$，したがって $\lvert x\rvert^m \le 1$．

```agda
module _
  (K : ℕ) (x : ℂ lzero) (K1 : leq-ℕ 1 K)
  (S : leq-ℝ (real-ℕ 2 *ℝ (magnitude-ℂ x *ℝ real-ℕ K)) one-ℝ)
  where

  abstract
    leq-one-magnitude-small-ℂ : leq-ℝ (magnitude-ℂ x) one-ℝ
    leq-one-magnitude-small-ℂ =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( S)
          ( leq-double-nonnegative-ℝ
            ( mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x) (nonnegative-real-ℕ K))))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
            ( preserves-leq-real-ℕ {1} {K} K1))
          ( leq-eq-ℝ (inv (right-unit-law-mul-ℝ (magnitude-ℂ x)))))

    leq-one-power-magnitude-small-ℂ :
      (m : ℕ) → leq-ℝ (power-ℝ m (magnitude-ℂ x)) one-ℝ
    leq-one-power-magnitude-small-ℂ m =
      transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (power-one-ℝ m))
        ( preserves-leq-power-real-ℝ⁰⁺ m
          ( nonnegative-magnitude-ℂ x)
          ( one-ℝ⁰⁺)
          ( leq-one-magnitude-small-ℂ))
```

## $c_0 \ne 0$ の場合

$1 \le \lvert c_0\rvert \le \lvert P(x)\rvert + \lvert xP'(x)\rvert$，$2\lvert xP'(x)\rvert \le 2\lvert x\rvert mB \le 2\lvert x\rvert K \le 1$
から $1 \le 2\lvert P(x)\rvert$，そして $\lvert x\rvert^m \le 1$．

```agda
module _
  (m B K : ℕ) (c : Fin (succ-ℕ m) → ℤ) (x : ℂ lzero)
  (N : is-nonzero-ℤ (c (zero-Fin m)))
  (H : (i : Fin (succ-ℕ m)) → leq-ℕ (abs-ℤ (c i)) B)
  (K1 : leq-ℕ 1 K) (KmB : leq-ℕ (succ-ℕ m *ℕ B) K)
  (S : leq-ℝ (real-ℕ 2 *ℝ (magnitude-ℂ x *ℝ real-ℕ K)) one-ℝ)
  where

  private
    P P' : ℂ lzero
    P = evaluate-integer-polynomial-ℂ (succ-ℕ m) c x
    P' = evaluate-integer-polynomial-ℂ m (c ∘ inr-Fin m) x

  abstract
    leq-magnitude-constant-small-root-ℂ :
      leq-ℝ
        ( magnitude-ℂ (complex-ℤ (c (zero-Fin m))))
        ( magnitude-ℂ P +ℝ magnitude-ℂ (mul-ℂ x P'))
    leq-magnitude-constant-small-root-ℂ =
      binary-tr leq-ℝ
        ( ap magnitude-ℂ
          ( ( ap
              ( λ z → add-ℂ z (neg-ℂ (mul-ℂ x P')))
              ( compute-succ-evaluate-integer-polynomial-ℂ m c x)) ∙
            ( is-retraction-right-subtraction-Ab
              ( ab-Commutative-Ring commutative-ring-ℂ₀)
              ( mul-ℂ x P')
              ( complex-ℤ (c (zero-Fin m))))))
        ( ap (magnitude-ℂ P +ℝ_) (magnitude-neg-ℂ (mul-ℂ x P')))
        ( triangle-inequality-magnitude-ℂ P (neg-ℂ (mul-ℂ x P')))

    leq-double-magnitude-shift-small-root-ℂ :
      leq-ℝ (real-ℕ 2 *ℝ magnitude-ℂ (mul-ℂ x P')) one-ℝ
    leq-double-magnitude-shift-small-root-ℂ =
      transitive-leq-ℝ _ _ _
        ( S)
        ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ 2)
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
              ( transitive-leq-ℝ _ _ _
                ( preserves-leq-real-ℕ
                  ( transitive-leq-ℕ (m *ℕ B) (succ-ℕ m *ℕ B) K
                    ( KmB)
                    ( leq-add-ℕ (m *ℕ B) B)))
                ( leq-magnitude-evaluate-integer-polynomial-ℂ m B
                  ( c ∘ inr-Fin m)
                  ( x)
                  ( leq-one-magnitude-small-ℂ K x K1 S)
                  ( H ∘ inr-Fin m))))
            ( leq-eq-ℝ (distributive-magnitude-mul-ℂ x P'))))

    leq-power-magnitude-nonzero-constant-small-root-ℂ :
      leq-ℝ
        ( power-ℝ m (magnitude-ℂ x))
        ( real-ℕ 2 *ℝ magnitude-ℂ P)
    leq-power-magnitude-nonzero-constant-small-root-ℂ =
      transitive-leq-ℝ _ _ _
        ( leq-one-double-left-summand-ℝ
          ( magnitude-ℂ P)
          ( magnitude-ℂ (mul-ℂ x P'))
          ( transitive-leq-ℝ _ _ _
            ( leq-magnitude-constant-small-root-ℂ)
            ( leq-one-magnitude-complex-ℤ (c (zero-Fin m)) N))
          ( leq-double-magnitude-shift-small-root-ℂ))
        ( leq-one-power-magnitude-small-ℂ K x K1 S m)
```

## $c_0 = 0$ の場合の一段

$P(x) = xP'(x)$ なので，$\lvert x\rvert^{m} \le 2\lvert P'(x)\rvert$ から
$\lvert x\rvert^{m+1} = \lvert x\rvert^m\lvert x\rvert \le 2\lvert P'(x)\rvert\lvert x\rvert = 2\lvert P(x)\rvert$．

```agda
abstract
  leq-power-magnitude-zero-constant-small-root-ℂ :
    (m : ℕ) (c : Fin (succ-ℕ (succ-ℕ m)) → ℤ) (x : ℂ lzero) →
    c (zero-Fin (succ-ℕ m)) ＝ zero-ℤ →
    leq-ℝ
      ( power-ℝ m (magnitude-ℂ x))
      ( real-ℕ 2 *ℝ
        magnitude-ℂ
          ( evaluate-integer-polynomial-ℂ (succ-ℕ m)
            ( c ∘ inr-Fin (succ-ℕ m))
            ( x))) →
    leq-ℝ
      ( power-ℝ (succ-ℕ m) (magnitude-ℂ x))
      ( real-ℕ 2 *ℝ
        magnitude-ℂ (evaluate-integer-polynomial-ℂ (succ-ℕ (succ-ℕ m)) c x))
  leq-power-magnitude-zero-constant-small-root-ℂ m c x c0=0 IH =
    binary-tr leq-ℝ
      ( inv (power-succ-ℝ m (magnitude-ℂ x)))
      ( ( associative-mul-ℝ (real-ℕ 2) (magnitude-ℂ P') (magnitude-ℂ x)) ∙
        ( ap
          ( real-ℕ 2 *ℝ_)
          ( ( commutative-mul-ℝ (magnitude-ℂ P') (magnitude-ℂ x)) ∙
            ( inv (distributive-magnitude-mul-ℂ x P')) ∙
            ( ap magnitude-ℂ (inv eq-P)))))
      ( preserves-leq-right-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x) IH)
    where
    P' : ℂ lzero
    P' =
      evaluate-integer-polynomial-ℂ (succ-ℕ m) (c ∘ inr-Fin (succ-ℕ m)) x

    eq-P :
      evaluate-integer-polynomial-ℂ (succ-ℕ (succ-ℕ m)) c x ＝ mul-ℂ x P'
    eq-P =
      ( compute-succ-evaluate-integer-polynomial-ℂ (succ-ℕ m) c x) ∙
      ( ap (λ z → add-ℂ (complex-ℤ z) (mul-ℂ x P')) c0=0) ∙
      ( ap (λ z → add-ℂ z (mul-ℂ x P')) (inv complex-zero-ℤ)) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ (mul-ℂ x P'))
```

## 近似版の小さな根

`ev-integer-coefficients-ℂ` は `evaluate-integer-polynomial-ℂ`（`Gelfond.Liouville.SmallRoots`）と同じ式である．

```agda
opaque
  approximate-small-root-integer-polynomial-ℂ :
    (m B K : ℕ) (c : Fin (succ-ℕ m) → ℤ) (x : ℂ lzero) →
    Σ (Fin (succ-ℕ m)) (λ j → is-nonzero-ℤ (c j)) →
    ((i : Fin (succ-ℕ m)) → leq-ℕ (abs-ℤ (c i)) B) →
    leq-ℕ 1 K → leq-ℕ (succ-ℕ m *ℕ B) K →
    leq-ℝ (mul-ℝ (real-ℕ 2) (mul-ℝ (magnitude-ℂ x) (real-ℕ K))) one-ℝ →
    leq-ℝ
      ( power-ℝ m (magnitude-ℂ x))
      ( mul-ℝ
        ( real-ℕ 2)
        ( magnitude-ℂ (ev-integer-coefficients-ℂ (succ-ℕ m) c x)))
  approximate-small-root-integer-polynomial-ℂ m B K c x (j , N) H K1 KmB S
    with has-decidable-equality-ℤ (c (zero-Fin m)) zero-ℤ
  ... | inr c0≠0 =
    leq-power-magnitude-nonzero-constant-small-root-ℂ m B K c x c0≠0 H K1 KmB S
  approximate-small-root-integer-polynomial-ℂ zero-ℕ B K c x (j , N) H K1 KmB S
    | inl c0=0 =
    ex-falso (nonzero-zero (decide-zero-or-inr-Fin zero-ℕ j))
    where
    nonzero-zero :
      (j ＝ zero-Fin zero-ℕ) + Σ (Fin zero-ℕ) (λ j' → inr-Fin zero-ℕ j' ＝ j) →
      empty
    nonzero-zero (inl p) = N (ap c p ∙ c0=0)
    nonzero-zero (inr (() , _))
  approximate-small-root-integer-polynomial-ℂ
    (succ-ℕ m) B K c x (j , N) H K1 KmB S | inl c0=0 =
    leq-power-magnitude-zero-constant-small-root-ℂ m c x c0=0
      ( approximate-small-root-integer-polynomial-ℂ m B K
        ( c ∘ inr-Fin (succ-ℕ m))
        ( x)
        ( nonzero-shift (decide-zero-or-inr-Fin (succ-ℕ m) j))
        ( H ∘ inr-Fin (succ-ℕ m))
        ( K1)
        ( transitive-leq-ℕ (succ-ℕ m *ℕ B) (succ-ℕ (succ-ℕ m) *ℕ B) K
          ( KmB)
          ( leq-add-ℕ (succ-ℕ m *ℕ B) B))
        ( S))
    where
    nonzero-shift :
      (j ＝ zero-Fin (succ-ℕ m)) +
      Σ (Fin (succ-ℕ m)) (λ j' → inr-Fin (succ-ℕ m) j' ＝ j) →
      Σ (Fin (succ-ℕ m)) (λ j' → is-nonzero-ℤ (c (inr-Fin (succ-ℕ m) j')))
    nonzero-shift (inl p) = ex-falso (N (ap c p ∙ c0=0))
    nonzero-shift (inr (j' , p)) = (j' , (λ e → N (ap c (inv p) ∙ e)))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）．
- 段階 A の `Gelfond/Liouville/SmallRoots` — 帰納法の骨組み（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`power-succ-ℝ`，`power-one-ℝ`，`preserves-leq-power-real-ℝ⁰⁺`），
  `real-numbers/inequalities-addition-and-subtraction-real-numbers`（`reflects-leq-right-add-ℝ`），
  `real-numbers/multiplication-real-numbers`（`left-mul-real-ℕ`），
  `group-theory/abelian-groups`（`is-retraction-right-subtraction-Ab`）．
