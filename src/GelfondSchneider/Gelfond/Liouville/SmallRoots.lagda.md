# 整数係数多項式の小さな根は 0

整数係数の多項式 $P(z) = \sum_{i<n} c_i z^i$（$c \ne 0$，$\lvert c_i\rvert \le B$）について，
$P(x) = 0$ かつ $\lvert x\rvert \cdot K < 1$（$K \ge 1$，$K \ge nB$）なら $x = 0$ であることを示す．

証明の筋道（行列式も「最小の添字」も使わない）：

1. $P_{n+1}(x) = c_0 + x \cdot P'_n(x)$（$P'$ は係数を一つずらした多項式）．
2. $\lvert x\rvert \le 1$ なら $\lvert P_n(x)\rvert \le nB$（$n$ の帰納法）．
3. $x$ が可逆で $\lvert x\rvert \le 1$，$c \ne 0$，$P_n(x) = 0$ なら $1 \le \lvert x\rvert \cdot nB$（$n$ の帰納法）．
   - $c_0 \ne 0$ なら $1 \le \lvert c_0\rvert = \lvert x\rvert\,\lvert P'(x)\rvert \le \lvert x\rvert \cdot nB$．
   - $c_0 = 0$ なら $x P'(x) = 0$，$x$ は可逆なので $P'(x) = 0$．帰納法の仮定を使う．
4. $x$ が可逆なら 3 と $\lvert x\rvert K < 1$ が矛盾する．ℂ は Heyting 体なので，
   可逆でない元は 0（`is-zero-is-not-invertible-element-Heyting-Field`）．

```agda
module GelfondSchneider.Gelfond.Liouville.SmallRoots where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.negation
open import foundation.function-types
open import foundation.decidable-types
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
open import commutative-algebra.heyting-fields
open import commutative-algebra.invertible-elements-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import group-theory.abelian-groups

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.negation-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.field-of-complex-numbers
open import complex-numbers.similarity-complex-numbers
open import real-numbers.similarity-real-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Transcendence.Complex
  using (eq-zero-heyting-field-ℂ)
open import real-numbers.raising-universe-levels-real-numbers
```

</details>

## `Fin (n+1)` の元は 0 か，ずらした元

```agda
decide-zero-or-inr-Fin :
  (n : ℕ) (i : Fin (succ-ℕ n)) →
  (i ＝ zero-Fin n) + Σ (Fin n) (λ j → inr-Fin n j ＝ i)
decide-zero-or-inr-Fin zero-ℕ (inr star) = inl refl
decide-zero-or-inr-Fin (succ-ℕ n) (inl i) with decide-zero-or-inr-Fin n i
... | inl p = inl (ap inl p)
... | inr (j , p) = inr (inl j , ap inl p)
decide-zero-or-inr-Fin (succ-ℕ n) (inr star) = inr (inr star , refl)
```

## 整数の大きさ

```agda
leq-one-abs-is-nonzero-ℤ : (k : ℤ) → is-nonzero-ℤ k → leq-ℕ 1 (abs-ℤ k)
leq-one-abs-is-nonzero-ℤ (inl n) H = star
leq-one-abs-is-nonzero-ℤ (inr (inl star)) H = ex-falso (H refl)
leq-one-abs-is-nonzero-ℤ (inr (inr n)) H = star

abs-real-ℤ : (k : ℤ) → abs-ℝ (real-ℤ k) ＝ real-ℕ (abs-ℤ k)
abs-real-ℤ (inl n) =
  ( ap abs-ℝ (inv (neg-real-ℤ (inr (inr n))))) ∙
  ( abs-neg-ℝ (real-ℕ (succ-ℕ n))) ∙
  ( abs-real-ℝ⁰⁺ (nonnegative-real-ℕ (succ-ℕ n)))
abs-real-ℤ (inr (inl star)) = abs-real-ℝ⁰⁺ (nonnegative-real-ℕ zero-ℕ)
abs-real-ℤ (inr (inr n)) = abs-real-ℝ⁰⁺ (nonnegative-real-ℕ (succ-ℕ n))

magnitude-complex-ℤ :
  (k : ℤ) → magnitude-ℂ (complex-ℤ k) ＝ real-ℕ (abs-ℤ k)
magnitude-complex-ℤ k = magnitude-complex-ℝ (real-ℤ k) ∙ abs-real-ℤ k

leq-magnitude-complex-ℤ :
  (k : ℤ) (B : ℕ) → leq-ℕ (abs-ℤ k) B →
  leq-ℝ (magnitude-ℂ (complex-ℤ k)) (real-ℕ B)
leq-magnitude-complex-ℤ k B H =
  transitive-leq-ℝ _ _ _
    ( preserves-leq-real-ℕ H)
    ( leq-eq-ℝ (magnitude-complex-ℤ k))

leq-one-magnitude-complex-ℤ :
  (k : ℤ) → is-nonzero-ℤ k → leq-ℝ one-ℝ (magnitude-ℂ (complex-ℤ k))
leq-one-magnitude-complex-ℤ k H =
  transitive-leq-ℝ _ _ _
    ( leq-eq-ℝ (inv (magnitude-complex-ℤ k)))
    ( preserves-leq-real-ℕ {1} {abs-ℤ k} (leq-one-abs-is-nonzero-ℤ k H))
```

```agda
complex-zero-ℤ :
  zero-Commutative-Ring commutative-ring-ℂ₀ ＝ complex-ℤ zero-ℤ
complex-zero-ℤ =
  eq-zero-heyting-field-ℂ ∙
  eq-sim-ℂ (refl-sim-ℝ zero-ℝ , sim-raise-ℝ lzero zero-ℝ)
```

## 大きさ 1 以下の数を掛ける

```agda
leq-magnitude-mul-left-leq-one-ℂ :
  (x y : ℂ lzero) (r : ℝ lzero) →
  leq-ℝ (magnitude-ℂ x) one-ℝ → leq-ℝ (magnitude-ℂ y) r →
  leq-ℝ (magnitude-ℂ (mul-ℂ x y)) r
leq-magnitude-mul-left-leq-one-ℂ x y r H K =
  transitive-leq-ℝ _ _ _
    ( transitive-leq-ℝ _ _ _
      ( K)
      ( transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (left-unit-law-mul-ℝ (magnitude-ℂ y)))
        ( preserves-leq-right-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ y) H)))
    ( leq-eq-ℝ (distributive-magnitude-mul-ℂ x y))
```

## 整数係数多項式の値

```agda
evaluate-integer-polynomial-ℂ : (n : ℕ) → (Fin n → ℤ) → ℂ lzero → ℂ lzero
evaluate-integer-polynomial-ℂ n c x =
  sum-ℂ₀ n (λ i → mul-ℂ (complex-ℤ (c i)) (power-ℂ₀ (nat-Fin n i) x))

compute-succ-evaluate-integer-polynomial-ℂ :
  (n : ℕ) (c : Fin (succ-ℕ n) → ℤ) (x : ℂ lzero) →
  evaluate-integer-polynomial-ℂ (succ-ℕ n) c x ＝
  add-ℂ
    ( complex-ℤ (c (zero-Fin n)))
    ( mul-ℂ x (evaluate-integer-polynomial-ℂ n (c ∘ inr-Fin n) x))
compute-succ-evaluate-integer-polynomial-ℂ n c x =
  ( snoc-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
    ( λ i → mul-ℂ (complex-ℤ (c i)) (power-ℂ₀ (nat-Fin (succ-ℕ n) i) x))
    ( ( ap
        ( λ k → mul-ℂ (complex-ℤ (c (zero-Fin n))) (power-ℂ₀ k x))
        ( is-zero-nat-zero-Fin {n})) ∙
      ( right-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))) ∙
  ( ap
    ( add-ℂ (complex-ℤ (c (zero-Fin n))))
    ( ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
        ( λ j →
          ( ap
            ( λ k → mul-ℂ (complex-ℤ (c (inr-Fin n j))) (power-ℂ₀ k x))
            ( nat-inr-Fin n j)) ∙
          ( ap
            ( mul-ℂ (complex-ℤ (c (inr-Fin n j))))
            ( ( power-succ-Commutative-Ring commutative-ring-ℂ₀
                ( nat-Fin n j)
                ( x)) ∙
              ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀ _ x))) ∙
          ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀ _ x _))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( n)
          ( x)
          ( _)))))
```

## $\lvert x\rvert \le 1$ のときの上界

```agda
leq-magnitude-evaluate-integer-polynomial-ℂ :
  (n B : ℕ) (c : Fin n → ℤ) (x : ℂ lzero) →
  leq-ℝ (magnitude-ℂ x) one-ℝ →
  ((i : Fin n) → leq-ℕ (abs-ℤ (c i)) B) →
  leq-ℝ
    ( magnitude-ℂ (evaluate-integer-polynomial-ℂ n c x))
    ( real-ℕ (n *ℕ B))
leq-magnitude-evaluate-integer-polynomial-ℂ zero-ℕ B c x H K =
  transitive-leq-ℝ _ _ _ (leq-sim-ℝ (sim-raise-ℝ' lzero zero-ℝ)) (leq-eq-ℝ (magnitude-zero-commutative-ring-ℂ lzero))
leq-magnitude-evaluate-integer-polynomial-ℂ (succ-ℕ n) B c x H K =
  binary-tr leq-ℝ
    ( inv (ap magnitude-ℂ (compute-succ-evaluate-integer-polynomial-ℂ n c x)))
    ( add-real-ℕ B (n *ℕ B) ∙ ap real-ℕ (commutative-add-ℕ B (n *ℕ B)))
    ( transitive-leq-ℝ _ _ _
      ( preserves-leq-add-ℝ
        ( leq-magnitude-complex-ℤ (c (zero-Fin n)) B (K (zero-Fin n)))
        ( leq-magnitude-mul-left-leq-one-ℂ x
          ( evaluate-integer-polynomial-ℂ n (c ∘ inr-Fin n) x)
          ( real-ℕ (n *ℕ B))
          ( H)
          ( leq-magnitude-evaluate-integer-polynomial-ℂ n B
            ( c ∘ inr-Fin n)
            ( x)
            ( H)
            ( K ∘ inr-Fin n))))
      ( triangle-inequality-magnitude-ℂ _ _))
```

## 可逆な根の下界

```agda
is-zero-right-factor-is-invertible-ℂ :
  (x z : ℂ lzero) →
  is-invertible-element-Commutative-Ring commutative-ring-ℂ₀ x →
  mul-ℂ x z ＝ zero-ℂ → z ＝ zero-ℂ
is-zero-right-factor-is-invertible-ℂ x z (y , _ , q) p =
  ( inv (left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ z)) ∙
  ( ap (λ w → mul-ℂ w z) (inv q)) ∙
  ( associative-mul-Commutative-Ring commutative-ring-ℂ₀ y x z) ∙
  ( ap (mul-ℂ y) (p ∙ inv eq-zero-heyting-field-ℂ)) ∙
  ( right-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ y) ∙
  ( eq-zero-heyting-field-ℂ)

leq-one-root-integer-polynomial-ℂ :
  (n B : ℕ) (c : Fin n → ℤ) (x : ℂ lzero) →
  is-invertible-element-Commutative-Ring commutative-ring-ℂ₀ x →
  leq-ℝ (magnitude-ℂ x) one-ℝ →
  Σ (Fin n) (λ j → is-nonzero-ℤ (c j)) →
  ((i : Fin n) → leq-ℕ (abs-ℤ (c i)) B) →
  evaluate-integer-polynomial-ℂ n c x ＝ zero-ℂ →
  leq-ℝ one-ℝ (mul-ℝ (magnitude-ℂ x) (real-ℕ (n *ℕ B)))
leq-one-root-integer-polynomial-ℂ zero-ℕ B c x I H (() , _) K P
leq-one-root-integer-polynomial-ℂ (succ-ℕ n) B c x I H (j , N) K P
  with has-decidable-equality-ℤ (c (zero-Fin n)) zero-ℤ
... | inl c0=0 =
  transitive-leq-ℝ _ _ _
    ( monotone-step)
    ( leq-one-root-integer-polynomial-ℂ n B (c ∘ inr-Fin n) x I H
      ( nonzero-shift (decide-zero-or-inr-Fin n j))
      ( K ∘ inr-Fin n)
      ( is-zero-right-factor-is-invertible-ℂ x P' I
        ( ( inv
            ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀
              ( mul-ℂ x P'))) ∙
          ( ap (λ z → add-ℂ z (mul-ℂ x P')) complex-zero-ℤ) ∙
          ( ap (λ z → add-ℂ (complex-ℤ z) (mul-ℂ x P')) (inv c0=0)) ∙
          ( inv (compute-succ-evaluate-integer-polynomial-ℂ n c x)) ∙
          ( P))))
  where
  P' : ℂ lzero
  P' = evaluate-integer-polynomial-ℂ n (c ∘ inr-Fin n) x

  monotone-step :
    leq-ℝ
      ( mul-ℝ (magnitude-ℂ x) (real-ℕ (n *ℕ B)))
      ( mul-ℝ (magnitude-ℂ x) (real-ℕ (succ-ℕ n *ℕ B)))
  monotone-step =
    preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
      ( preserves-leq-real-ℕ (leq-add-ℕ (n *ℕ B) B))

  nonzero-shift :
    (j ＝ zero-Fin n) + Σ (Fin n) (λ j' → inr-Fin n j' ＝ j) →
    Σ (Fin n) (λ j' → is-nonzero-ℤ (c (inr-Fin n j')))
  nonzero-shift (inl p) = ex-falso (N (ap c p ∙ c0=0))
  nonzero-shift (inr (j' , p)) = (j' , (λ e → N (ap c (inv p) ∙ e)))
... | inr c0≠0 =
  transitive-leq-ℝ _ _ _
    ( monotone-step)
    ( transitive-leq-ℝ _ _ _
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
          ( leq-magnitude-evaluate-integer-polynomial-ℂ n B
            ( c ∘ inr-Fin n)
            ( x)
            ( H)
            ( K ∘ inr-Fin n)))
        ( leq-eq-ℝ
          ( ( ap magnitude-ℂ
              ( unique-left-neg-Ab (ab-Commutative-Ring commutative-ring-ℂ₀)
                ( complex-ℤ (c (zero-Fin n)))
                ( mul-ℂ x P')
                ( ( inv (compute-succ-evaluate-integer-polynomial-ℂ n c x)) ∙
                  ( P) ∙
                  ( inv eq-zero-heyting-field-ℂ)))) ∙
            ( magnitude-neg-ℂ (mul-ℂ x P')) ∙
            ( distributive-magnitude-mul-ℂ x P'))))
      ( leq-one-magnitude-complex-ℤ (c (zero-Fin n)) c0≠0))
  where
  P' : ℂ lzero
  P' = evaluate-integer-polynomial-ℂ n (c ∘ inr-Fin n) x

  monotone-step :
    leq-ℝ
      ( mul-ℝ (magnitude-ℂ x) (real-ℕ (n *ℕ B)))
      ( mul-ℝ (magnitude-ℂ x) (real-ℕ (succ-ℕ n *ℕ B)))
  monotone-step =
    preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
      ( preserves-leq-real-ℕ (leq-add-ℕ (n *ℕ B) B))
```

## 小さな根は 0

```agda
is-zero-small-root-integer-polynomial-ℂ :
  (n B K : ℕ) (c : Fin n → ℤ) (x : ℂ lzero) →
  Σ (Fin n) (λ j → is-nonzero-ℤ (c j)) →
  ((i : Fin n) → leq-ℕ (abs-ℤ (c i)) B) →
  evaluate-integer-polynomial-ℂ n c x ＝ zero-ℂ →
  leq-ℕ 1 K → leq-ℕ (n *ℕ B) K →
  le-ℝ (mul-ℝ (magnitude-ℂ x) (real-ℕ K)) one-ℝ →
  x ＝ zero-ℂ
is-zero-small-root-integer-polynomial-ℂ n B K c x N H P K1 KnB S =
  ( is-zero-is-not-invertible-element-Heyting-Field (heyting-field-ℂ lzero) x
    ( λ I →
      not-leq-le-ℝ _ _ S
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
            ( preserves-leq-real-ℕ KnB))
          ( leq-one-root-integer-polynomial-ℂ n B c x I leq-one N H P)))) ∙
  ( eq-zero-heyting-field-ℂ)
  where
  leq-one : leq-ℝ (magnitude-ℂ x) one-ℝ
  leq-one =
    leq-le-ℝ
      ( concatenate-leq-le-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ x)
            ( preserves-leq-real-ℕ {1} {K} K1))
          ( leq-eq-ℝ (inv (right-unit-law-mul-ℝ (magnitude-ℂ x)))))
        ( S))
```

## 参考文献

- 自前の構成．Liouville 型の不等式の $P = X^k P'$ の議論（M. Waldschmidt, *Transcendence Methods*, Lemma 1.1.2 p. 1.3（未確認），STRUCTURE.md §4.2）を，
  最小の添字を取らずに $n$ の帰納法（$c_0 = 0$ なら $x$ で割る）に組み替えたもの．
