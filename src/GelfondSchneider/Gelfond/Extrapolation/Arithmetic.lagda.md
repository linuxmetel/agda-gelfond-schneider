# 外挿の一段：自然数・実数・複素数の補助補題

外挿（`Gelfond/Extrapolation`）で使う，小さな補題をまとめる．

- 自然数：階乗・冪の単調性．
- 実数：`real-ℕ` と積・冪・差・強い不等号の両立，$x \cdot q \le k < q \Rightarrow x < 1$．
- 複素数：`complex-ℕ k` を掛けたものの絶対値，$a < b$ なら $b\lambda \mathrel{\#} a\lambda$（$\lambda \mathrel{\#} 0$）．

```agda
module GelfondSchneider.Gelfond.Extrapolation.Arithmetic where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.negation
open import foundation.disjunction
open import foundation.functoriality-disjunction

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.nonzero-natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.multiplication-positive-rational-numbers
open import elementary-number-theory.strict-inequality-rational-numbers
open import elementary-number-theory.unit-fractions-rational-numbers

open import group-theory.abelian-groups

open import commutative-algebra.commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.positive-and-negative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.multiplication-positive-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.apartness-real-numbers
open import real-numbers.similarity-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.nonzero-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (add-complex-ℤ)
```

</details>

## 自然数

`max-Fin-ℕ` の上界の補題（`leq-max-Fin-ℕ`，`leq-bound-max-Fin-ℕ`）は
`Gelfond/Liouville/Norms` のものを使う．

### 階乗と冪の単調性

```agda
abstract
  leq-factorial-leq-ℕ :
    (m n : ℕ) → m ≤-ℕ n → factorial-ℕ m ≤-ℕ factorial-ℕ n
  leq-factorial-leq-ℕ zero-ℕ n H =
    leq-one-is-nonzero-ℕ (factorial-ℕ n) (is-nonzero-factorial-ℕ n)
  leq-factorial-leq-ℕ (succ-ℕ m) zero-ℕ H = ex-falso H
  leq-factorial-leq-ℕ (succ-ℕ m) (succ-ℕ n) H =
    preserves-leq-mul-ℕ
      ( factorial-ℕ m)
      ( factorial-ℕ n)
      ( succ-ℕ m)
      ( succ-ℕ n)
      ( leq-factorial-leq-ℕ m n H)
      ( H)

  preserves-leq-base-exp-ℕ :
    (n a b : ℕ) → a ≤-ℕ b → exp-ℕ a n ≤-ℕ exp-ℕ b n
  preserves-leq-base-exp-ℕ zero-ℕ a b H = refl-leq-ℕ 1
  preserves-leq-base-exp-ℕ (succ-ℕ n) a b H =
    preserves-leq-mul-ℕ (exp-ℕ a n) (exp-ℕ b n) a b
      ( preserves-leq-base-exp-ℕ n a b H)
      ( H)

  preserves-leq-exponent-exp-ℕ :
    (c : ℕ) → 1 ≤-ℕ c → (m n : ℕ) → m ≤-ℕ n → exp-ℕ c m ≤-ℕ exp-ℕ c n
  preserves-leq-exponent-exp-ℕ c H zero-ℕ n K =
    leq-one-is-nonzero-ℕ
      ( exp-ℕ c n)
      ( is-nonzero-exp-ℕ c n (is-nonzero-leq-one-ℕ c H))
  preserves-leq-exponent-exp-ℕ c H (succ-ℕ m) zero-ℕ K = ex-falso K
  preserves-leq-exponent-exp-ℕ c H (succ-ℕ m) (succ-ℕ n) K =
    preserves-leq-left-mul-ℕ c (exp-ℕ c m) (exp-ℕ c n)
      ( preserves-leq-exponent-exp-ℕ c H m n K)
```

## 実数

```agda
abstract
  eq-mul-real-ℕ :
    (a b : ℕ) → real-ℕ a *ℝ real-ℕ b ＝ real-ℕ (a *ℕ b)
  eq-mul-real-ℕ a b = mul-real-ℚ _ _ ∙ ap real-ℚ (mul-rational-ℕ a b)

  eq-power-real-ℕ :
    (k K : ℕ) → power-ℝ k (real-ℕ K) ＝ real-ℕ (exp-ℕ K k)
  eq-power-real-ℕ zero-ℕ K = power-one-ℝ 0
  eq-power-real-ℕ (succ-ℕ k) K =
    ( power-succ-ℝ k (real-ℕ K)) ∙
    ( ap (_*ℝ real-ℕ K) (eq-power-real-ℕ k K)) ∙
    ( eq-mul-real-ℕ (exp-ℕ K k) K)

  eq-diff-real-ℕ :
    (a k : ℕ) → diff-ℝ (real-ℕ (a +ℕ k)) (real-ℕ a) ＝ real-ℕ k
  eq-diff-real-ℕ a k =
    ( ap
      ( λ x → diff-ℝ x (real-ℕ a))
      ( ap real-ℕ (commutative-add-ℕ a k) ∙ inv (add-real-ℕ k a))) ∙
    ( eq-sim-ℝ (cancel-right-add-diff-ℝ (real-ℕ k) (real-ℕ a)))

  le-real-ℕ :
    (a b : ℕ) → le-ℕ a b → le-ℝ (real-ℕ a) (real-ℕ b)
  le-real-ℕ a b H = preserves-le-real-ℚ (preserves-le-rational-ℕ H)

  eq-one-real-ℕ : real-ℕ 1 ＝ one-ℝ
  eq-one-real-ℕ = refl
```

### $x \cdot q \le k < q$ なら $x < 1$

$x = (xq)\cdot q^{-1} \le k q^{-1} < q q^{-1} = 1$（$q^{-1}$ は有理数の逆数）．

```agda
abstract
  le-one-leq-mul-real-ℕ :
    (x : ℝ lzero) (k q : ℕ) → le-ℕ k q →
    leq-ℝ (x *ℝ real-ℕ q) (real-ℕ k) → le-ℝ x one-ℝ
  le-one-leq-mul-real-ℕ x k q H K =
    concatenate-leq-le-ℝ
      ( x)
      ( real-ℕ k *ℝ real-ℚ r)
      ( one-ℝ)
      ( tr
        ( λ y → leq-ℝ y (real-ℕ k *ℝ real-ℚ r))
        ( inv E)
        ( preserves-leq-right-mul-ℝ⁰⁺
          ( nonnegative-ℝ⁺ (positive-real-ℚ⁺ r⁺))
          ( K)))
      ( tr
        ( le-ℝ (real-ℕ k *ℝ real-ℚ r))
        ( ( mul-real-ℚ (rational-ℕ q) r) ∙
          ( ap real-ℚ (right-inverse-law-reciprocal-rational-ℕ⁺ q⁺)))
        ( tr
          ( λ y → le-ℝ y (real-ℕ q *ℝ real-ℚ r))
          ( inv (mul-real-ℚ (rational-ℕ k) r))
          ( tr
            ( le-ℝ (real-ℚ (rational-ℕ k *ℚ r)))
            ( inv (mul-real-ℚ (rational-ℕ q) r))
            ( preserves-le-real-ℚ
              ( preserves-le-right-mul-ℚ⁺ r⁺
                ( rational-ℕ k)
                ( rational-ℕ q)
                ( preserves-le-rational-ℕ H))))))
    where
    q⁺ : ℕ⁺
    q⁺ = (q , is-nonzero-le-ℕ k q H)
    r⁺ : ℚ⁺
    r⁺ = positive-reciprocal-rational-ℕ⁺ q⁺
    r : ℚ
    r = rational-ℚ⁺ r⁺
    E : x ＝ (x *ℝ real-ℕ q) *ℝ real-ℚ r
    E =
      ( inv (right-unit-law-mul-ℝ x)) ∙
      ( ap
        ( x *ℝ_)
        ( ( ap real-ℚ (inv (right-inverse-law-reciprocal-rational-ℕ⁺ q⁺))) ∙
          ( inv (mul-real-ℚ (rational-ℕ q) r)))) ∙
      ( inv (associative-mul-ℝ x (real-ℕ q) (real-ℚ r)))
```

## 複素数

```agda
abstract
  magnitude-complex-ℕ : (k : ℕ) → magnitude-ℂ (complex-ℕ k) ＝ real-ℕ k
  magnitude-complex-ℕ k =
    magnitude-complex-ℝ (real-ℕ k) ∙ abs-real-ℝ⁰⁺ (nonnegative-real-ℕ k)

  magnitude-mul-complex-ℕ :
    (k : ℕ) (z : ℂ lzero) →
    magnitude-ℂ (mul-ℂ (complex-ℕ k) z) ＝ real-ℕ k *ℝ magnitude-ℂ z
  magnitude-mul-complex-ℕ k z =
    ( distributive-magnitude-mul-ℂ (complex-ℕ k) z) ∙
    ( ap-mul-ℝ (magnitude-complex-ℕ k) refl)

  leq-magnitude-mul-complex-ℕ :
    (h M Λ : ℕ) (z : ℂ lzero) → h ≤-ℕ M →
    leq-ℝ (magnitude-ℂ z) (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ (mul-ℂ (complex-ℕ h) z)) (real-ℕ (M *ℕ Λ))
  leq-magnitude-mul-complex-ℕ h M Λ z H K =
    tr
      ( λ y → leq-ℝ y (real-ℕ (M *ℕ Λ)))
      ( inv (magnitude-mul-complex-ℕ h z))
      ( tr
        ( leq-ℝ (real-ℕ h *ℝ magnitude-ℂ z))
        ( eq-mul-real-ℕ M Λ)
        ( preserves-leq-mul-ℝ⁰⁺
          ( nonnegative-real-ℕ h)
          ( nonnegative-real-ℕ M)
          ( nonnegative-magnitude-ℂ z)
          ( nonnegative-real-ℕ Λ)
          ( preserves-leq-real-ℕ H)
          ( K)))

  is-nonzero-mul-complex-ℕ :
    (k : ℕ) → is-nonzero-ℕ k → (z : ℂ lzero) → is-nonzero-ℂ z →
    is-nonzero-ℂ (mul-ℂ (complex-ℕ k) z)
  is-nonzero-mul-complex-ℕ k H z K =
    is-nonzero-is-positive-magnitude-ℂ
      ( mul-ℂ (complex-ℕ k) z)
      ( tr
        ( is-positive-ℝ)
        ( inv (magnitude-mul-complex-ℕ k z))
        ( is-positive-mul-ℝ
          ( is-positive-real-is-nonzero-ℕ H)
          ( is-positive-magnitude-is-nonzero-ℂ z K)))

  apart-is-nonzero-diff-ℂ :
    (z w : ℂ lzero) → is-nonzero-ℂ (z +ℂ neg-ℂ w) → apart-ℂ z w
  apart-is-nonzero-diff-ℂ z w =
    map-disjunction
      ( apart-is-nonzero-diff-ℝ (re-ℂ z) (re-ℂ w))
      ( apart-is-nonzero-diff-ℝ (im-ℂ z) (im-ℂ w))
```

$a < b$，$\lambda \mathrel{\#} 0$ なら $b\lambda \mathrel{\#} a\lambda$：$b = k + a$（$k \ge 1$）とすると
$b\lambda - a\lambda = k\lambda$ で，$\lvert k\lambda\rvert = k\lvert\lambda\rvert > 0$．

```agda
abstract
  complex-ℕ-add-ℕ :
    (a b : ℕ) → complex-ℕ (a +ℕ b) ＝ add-ℂ (complex-ℕ a) (complex-ℕ b)
  complex-ℕ-add-ℕ a b =
    ( ap complex-ℤ (inv (add-int-ℕ a b))) ∙
    ( add-complex-ℤ (int-ℕ a) (int-ℕ b))

  apart-mul-complex-ℕ-le-ℕ :
    (z : ℂ lzero) → is-nonzero-ℂ z → (a b : ℕ) → le-ℕ a b →
    apart-ℂ (mul-ℂ (complex-ℕ b) z) (mul-ℂ (complex-ℕ a) z)
  apart-mul-complex-ℕ-le-ℕ z H a b K =
    apart-is-nonzero-diff-ℂ
      ( mul-ℂ (complex-ℕ b) z)
      ( mul-ℂ (complex-ℕ a) z)
      ( tr
        ( is-nonzero-ℂ)
        ( inv E)
        ( is-nonzero-mul-complex-ℕ k
          ( is-nonzero-le-ℕ zero-ℕ k
            ( concatenate-le-leq-ℕ
              { 0} {1} {k}
              ( star)
              ( leq-one-dist-le-ℕ)))
          ( z)
          ( H)))
    where
    k : ℕ
    k = dist-ℕ a b
    eq-b : k +ℕ a ＝ b
    eq-b =
      commutative-add-ℕ k a ∙
      is-additive-right-inverse-dist-ℕ a b (leq-le-ℕ a b K)
    leq-one-dist-le-ℕ : 1 ≤-ℕ k
    leq-one-dist-le-ℕ =
      leq-one-is-nonzero-ℕ k
        ( λ p →
          neq-le-ℕ K
            ( inv (right-unit-law-add-ℕ a) ∙
              ( ap (a +ℕ_) (inv p)) ∙
              ( is-additive-right-inverse-dist-ℕ a b (leq-le-ℕ a b K))))
    E :
      add-ℂ (mul-ℂ (complex-ℕ b) z) (neg-ℂ (mul-ℂ (complex-ℕ a) z)) ＝
      mul-ℂ (complex-ℕ k) z
    E =
      ( ap
        ( λ u → add-ℂ (mul-ℂ u z) (neg-ℂ (mul-ℂ (complex-ℕ a) z)))
        ( ap complex-ℕ (inv eq-b) ∙ complex-ℕ-add-ℕ k a)) ∙
      ( ap
        ( λ u → add-ℂ u (neg-ℂ (mul-ℂ (complex-ℕ a) z)))
        ( right-distributive-mul-add-ℂ (complex-ℕ k) (complex-ℕ a) z)) ∙
      ( is-retraction-right-subtraction-Ab
        ( ab-Commutative-Ring commutative-ring-ℂ₀)
        ( mul-ℂ (complex-ℕ a) z)
        ( mul-ℂ (complex-ℕ k) z))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/unit-fractions-rational-numbers`（`right-inverse-law-reciprocal-rational-ℕ⁺`），
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-mul-ℝ⁰⁺`），
  `real-numbers/strict-inequality-real-numbers`（`preserves-le-real-ℚ`，`concatenate-leq-le-ℝ`），
  `complex-numbers/magnitude-complex-numbers`（`magnitude-complex-ℝ`，`distributive-magnitude-mul-ℂ`），
  `complex-numbers/nonzero-complex-numbers`（`is-nonzero-is-positive-magnitude-ℂ`），
  `complex-numbers/apartness-complex-numbers`（`apart-ℂ`）．
- `apart-is-nonzero-diff-ℂ` は `GelfondSchneider.Transcendence.Complex` の
  `apart-heyting-field-iff-apart-ℂ` と同じ議論．
