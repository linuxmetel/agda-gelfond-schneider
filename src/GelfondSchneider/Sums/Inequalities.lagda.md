# 和の不等式

有限和についての不等式をまとめる．

- **実数：** 各項が $c$ 以下なら和は $n c$ 以下（`leq-bound-sum-fin-sequence-ℝ`），非負性
  （`is-nonnegative-sum-fin-sequence-ℝ`）．単調性は unimath の `preserves-leq-sum-fin-sequence-ℝ` をそのまま使う．
- **複素数：** 和の三角不等式 $\lvert \sum_i z_i \rvert \leq \sum_i \lvert z_i \rvert$
  （`triangle-inequality-sum-fin-sequence-ℂ`）．
- **整数：** $\lvert \sum_i x_i \rvert \leq \sum_i \lvert x_i \rvert$（`leq-abs-sum-fin-sequence-ℤ`，右辺は $\mathbb{N}$ の和）．
- **自然数：** 各項が $c$ 以下なら和は $n c$ 以下（`leq-bound-sum-fin-sequence-ℕ`）．
- **自然数で添字づけた和**（`GelfondSchneider.Sums.NaturalIndexed`）についての，実数の非負性・単調性・
  範囲を広げると増えること，複素数の三角不等式．

```agda
module GelfondSchneider.Sums.Inequalities where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.transport-along-identifications
open import foundation.unit-type
open import foundation.coproduct-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.difference-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.large-ring-of-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers
open import real-numbers.sums-of-finite-sequences-of-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
```

</details>

## 実数

```agda
abstract
  leq-bound-sum-fin-sequence-ℝ :
    {l : Level} (n : ℕ) (a : Fin n → ℝ l) (c : ℝ l) →
    ((i : Fin n) → leq-ℝ (a i) c) →
    leq-ℝ (sum-fin-sequence-ℝ n a) (real-ℕ n *ℝ c)
  leq-bound-sum-fin-sequence-ℝ n a c H =
    tr
      ( leq-ℝ (sum-fin-sequence-ℝ n a))
      ( sum-constant-fin-sequence-ℝ n c)
      ( preserves-leq-sum-fin-sequence-ℝ n a (λ _ → c) H)

  is-nonnegative-sum-fin-sequence-ℝ :
    {l : Level} (n : ℕ) (a : Fin n → ℝ l) →
    ((i : Fin n) → is-nonnegative-ℝ (a i)) →
    is-nonnegative-ℝ (sum-fin-sequence-ℝ n a)
  is-nonnegative-sum-fin-sequence-ℝ n a H =
    is-nonnegative-real-sum-fin-sequence-ℝ⁰⁺ n (λ i → (a i , H i))
```

## 複素数の和の三角不等式

```agda
abstract
  magnitude-zero-commutative-ring-ℂ :
    (l : Level) →
    magnitude-ℂ (zero-Commutative-Ring (commutative-ring-ℂ l)) ＝
    zero-Commutative-Ring (commutative-ring-ℝ l)
  magnitude-zero-commutative-ring-ℂ l =
    ( magnitude-complex-ℝ (raise-zero-ℝ l)) ∙
    ( abs-raise-ℝ l zero-ℝ) ∙
    ( ap (raise-ℝ l) abs-zero-ℝ)

  triangle-inequality-sum-fin-sequence-ℂ :
    {l : Level} (n : ℕ) (f : Fin n → ℂ l) →
    leq-ℝ
      ( magnitude-ℂ
        ( sum-fin-sequence-type-Commutative-Ring (commutative-ring-ℂ l) n f))
      ( sum-fin-sequence-ℝ n (magnitude-ℂ ∘ f))
  triangle-inequality-sum-fin-sequence-ℂ {l} zero-ℕ f =
    leq-eq-ℝ (magnitude-zero-commutative-ring-ℂ l)
  triangle-inequality-sum-fin-sequence-ℂ {l} (succ-ℕ n) f =
    transitive-leq-ℝ
      ( magnitude-ℂ
        ( sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ l)
          ( succ-ℕ n)
          ( f)))
      ( magnitude-ℂ
        ( sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ l)
          ( n)
          ( f ∘ inl-Fin n)) +ℝ
        magnitude-ℂ (f (neg-one-Fin n)))
      ( sum-fin-sequence-ℝ (succ-ℕ n) (magnitude-ℂ ∘ f))
      ( preserves-leq-right-add-ℝ
        ( magnitude-ℂ (f (neg-one-Fin n)))
        ( _)
        ( _)
        ( triangle-inequality-sum-fin-sequence-ℂ n (f ∘ inl-Fin n)))
      ( triangle-inequality-magnitude-ℂ
        ( sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ l)
          ( n)
          ( f ∘ inl-Fin n))
        ( f (neg-one-Fin n)))
```

## 整数と自然数

```agda
abstract
  leq-abs-sum-fin-sequence-ℤ :
    (n : ℕ) (f : Fin n → ℤ) →
    abs-ℤ (sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n f) ≤-ℕ
    sum-fin-sequence-ℕ n (abs-ℤ ∘ f)
  leq-abs-sum-fin-sequence-ℤ zero-ℕ f = star
  leq-abs-sum-fin-sequence-ℤ (succ-ℕ n) f =
    transitive-leq-ℕ
      ( abs-ℤ
        ( sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring
          ( succ-ℕ n)
          ( f)))
      ( abs-ℤ
        ( sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n
          ( f ∘ inl-Fin n)) +ℕ
        abs-ℤ (f (neg-one-Fin n)))
      ( sum-fin-sequence-ℕ (succ-ℕ n) (abs-ℤ ∘ f))
      ( preserves-leq-add-ℕ
        { m =
          abs-ℤ
            ( sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n
              ( f ∘ inl-Fin n))}
        { m' = sum-fin-sequence-ℕ n (abs-ℤ ∘ (f ∘ inl-Fin n))}
        { n = abs-ℤ (f (neg-one-Fin n))}
        { n' = abs-ℤ (f (neg-one-Fin n))}
        ( leq-abs-sum-fin-sequence-ℤ n (f ∘ inl-Fin n))
        ( refl-leq-ℕ (abs-ℤ (f (neg-one-Fin n)))))
      ( subadditive-abs-ℤ
        ( sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n
          ( f ∘ inl-Fin n))
        ( f (neg-one-Fin n)))

  leq-bound-sum-fin-sequence-ℕ :
    (n : ℕ) (f : Fin n → ℕ) (c : ℕ) →
    ((j : Fin n) → f j ≤-ℕ c) → sum-fin-sequence-ℕ n f ≤-ℕ n *ℕ c
  leq-bound-sum-fin-sequence-ℕ zero-ℕ f c H = star
  leq-bound-sum-fin-sequence-ℕ (succ-ℕ n) f c H =
    preserves-leq-add-ℕ
      { m = sum-fin-sequence-ℕ n (f ∘ inl)}
      { m' = n *ℕ c}
      { n = f (inr star)}
      { n' = c}
      ( leq-bound-sum-fin-sequence-ℕ n (f ∘ inl) c (H ∘ inl))
      ( H (inr star))
```

## 自然数で添字づけた和

`sum-ℕ-Commutative-Ring (commutative-ring-ℝ l)` と `sum-ℕ-Commutative-Ring (commutative-ring-ℂ l)` についての不等式．
`Analysis/Exponential/Addition/CauchyProduct` で使う `…-ℝ₀`，`…-ℂ₀` の補題を，
宇宙レベルについて一般化した．

```agda
abstract
  is-nonnegative-zero-commutative-ring-ℝ :
    (l : Level) →
    is-nonnegative-ℝ (zero-Commutative-Ring (commutative-ring-ℝ l))
  is-nonnegative-zero-commutative-ring-ℝ l = leq-sim-ℝ (sim-raise-ℝ l zero-ℝ)

  is-nonnegative-sum-ℕ-ℝ :
    {l : Level} (n : ℕ) (G : ℕ → ℝ l) → ((k : ℕ) → is-nonnegative-ℝ (G k)) →
    is-nonnegative-ℝ (sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) n G)
  is-nonnegative-sum-ℕ-ℝ {l} zero-ℕ G N =
    is-nonnegative-zero-commutative-ring-ℝ l
  is-nonnegative-sum-ℕ-ℝ {l} (succ-ℕ n) G N =
    is-nonnegative-real-add-ℝ⁰⁺
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) n G ,
        is-nonnegative-sum-ℕ-ℝ n G N)
      ( G n , N n)

  preserves-leq-sum-ℕ-ℝ :
    {l : Level} (n : ℕ) (g h : ℕ → ℝ l) →
    ((k : ℕ) → leq-ℕ (succ-ℕ k) n → leq-ℝ (g k) (h k)) →
    leq-ℝ
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) n g)
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) n h)
  preserves-leq-sum-ℕ-ℝ zero-ℕ g h H = refl-leq-ℝ _
  preserves-leq-sum-ℕ-ℝ (succ-ℕ n) g h H =
    preserves-leq-add-ℝ
      ( preserves-leq-sum-ℕ-ℝ n g h
        ( λ k K →
          H k (transitive-leq-ℕ (succ-ℕ k) n (succ-ℕ n) (succ-leq-ℕ n) K)))
      ( H n (refl-leq-ℕ n))

  leq-add-sum-ℕ-ℝ :
    {l : Level} (a d : ℕ) (G : ℕ → ℝ l) →
    ((k : ℕ) → is-nonnegative-ℝ (G k)) →
    leq-ℝ
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a G)
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) (a +ℕ d) G)
  leq-add-sum-ℕ-ℝ {l} a d G N =
    tr
      ( leq-ℝ (sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a G))
      ( inv (split-sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a d G))
      ( leq-left-add-real-ℝ⁰⁺
        ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a G)
        ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) d (λ k → G (a +ℕ k)) ,
          is-nonnegative-sum-ℕ-ℝ d (λ k → G (a +ℕ k)) (λ k → N (a +ℕ k))))

  leq-upper-sum-ℕ-ℝ :
    {l : Level} (a b : ℕ) (G : ℕ → ℝ l) →
    ((k : ℕ) → is-nonnegative-ℝ (G k)) →
    leq-ℕ a b →
    leq-ℝ
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a G)
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) b G)
  leq-upper-sum-ℕ-ℝ {l} a b G N H =
    tr
      ( λ m →
        leq-ℝ
          ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) a G)
          ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) m G))
      ( commutative-add-ℕ a (pr1 (subtraction-leq-ℕ a b H)) ∙
        pr2 (subtraction-leq-ℕ a b H))
      ( leq-add-sum-ℕ-ℝ a (pr1 (subtraction-leq-ℕ a b H)) G N)

  triangle-inequality-sum-ℕ-ℂ :
    {l : Level} (n : ℕ) (g : ℕ → ℂ l) →
    leq-ℝ
      ( magnitude-ℂ (sum-ℕ-Commutative-Ring (commutative-ring-ℂ l) n g))
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) n
        ( λ k → magnitude-ℂ (g k)))
  triangle-inequality-sum-ℕ-ℂ {l} zero-ℕ g =
    leq-eq-ℝ (magnitude-zero-commutative-ring-ℂ l)
  triangle-inequality-sum-ℕ-ℂ {l} (succ-ℕ n) g =
    transitive-leq-ℝ
      ( magnitude-ℂ
        ( sum-ℕ-Commutative-Ring (commutative-ring-ℂ l) (succ-ℕ n) g))
      ( magnitude-ℂ (sum-ℕ-Commutative-Ring (commutative-ring-ℂ l) n g) +ℝ
        magnitude-ℂ (g n))
      ( sum-ℕ-Commutative-Ring (commutative-ring-ℝ l) (succ-ℕ n)
        ( λ k → magnitude-ℂ (g k)))
      ( preserves-leq-right-add-ℝ
        ( magnitude-ℂ (g n))
        ( _)
        ( _)
        ( triangle-inequality-sum-ℕ-ℂ n g))
      ( triangle-inequality-magnitude-ℂ
        ( sum-ℕ-Commutative-Ring (commutative-ring-ℂ l) n g)
        ( g n))
```

## 参考文献

- agda-unimath, *Sums of finite sequences of real numbers*,
  https://unimath.github.io/agda-unimath/real-numbers.sums-of-finite-sequences-of-real-numbers.html
  （ソース `real-numbers/sums-of-finite-sequences-of-real-numbers.lagda.md`）
  — `preserves-leq-sum-fin-sequence-ℝ`（単調性）と `sum-constant-fin-sequence-ℝ`（定数の和）．
  `leq-bound-sum-fin-sequence-ℝ` で使った．
- agda-unimath, *Sums of finite sequences of nonnegative real numbers*
  — `is-nonnegative-real-sum-fin-sequence-ℝ⁰⁺`（`is-nonnegative-sum-fin-sequence-ℝ`）．
- agda-unimath, *The absolute value of integers*
  — `subadditive-abs-ℤ`（$\lvert x + y\rvert \leq \lvert x\rvert + \lvert y\rvert$）．`leq-abs-sum-fin-sequence-ℤ` で使った．
- agda-unimath, *The magnitude of complex numbers* — `magnitude-complex-ℝ`
  （`magnitude-zero-commutative-ring-ℂ`）．三角不等式の二項の場合は `GelfondSchneider.Analysis.Magnitude`．
- 和についての帰納法の組み立ては自前の構成で，特定の文献には依っていない．
