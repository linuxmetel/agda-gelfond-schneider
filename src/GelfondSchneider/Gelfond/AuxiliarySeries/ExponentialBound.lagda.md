# 実数の指数函数の部分和の評価

`GelfondSchneider.Gelfond.AuxiliarySeries` の補助．

$e_k(x) = x^k / k!$，$S_N(x) = \sum_{k<N} e_k(x)$（$x \in \mathbb{R}$）とおく．このファイルの主結果は，
自然数 $y$ とすべての $N$ について

$$
S_N(y) \le 3^y
$$

が成り立つこと（`leq-partial-sum-exp-real-ℕ`）．証明の流れ：

1. 二項定理（`term-exp-add-ℂ` を $\mathbb{C}$ から実部に戻す）で $e_k(x+y) = \sum_{i+j=k} e_i(x)e_j(y)$．
2. $x, y \ge 0$ なら，三角形の和は正方形の和以下なので $S_N(x+y) \le S_N(x)S_N(y)$．
3. $S_N(1) \le 3$：$u_k = 1/k!$ について $S_{n+1}(1) + 2u_{n+1} \le 3$ を $n$ の帰納法で示す
   （$2u_{n+2} \le (n+2)u_{n+2} = u_{n+1}$）．
4. $S_N(0) \le 1$ と 2, 3 から，$y$ の帰納法で $S_N(y) \le 3^y$．

```agda
module GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.unit-fractions-rational-numbers
open import elementary-number-theory.nonzero-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.inequality-nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.positive-and-negative-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.zero-real-numbers
open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.Binomial
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
```

</details>

## 自然数の実数への埋め込み

```agda
abstract
  mul-real-ℕ :
    (a b : ℕ) → real-ℕ a *ℝ real-ℕ b ＝ real-ℕ (a *ℕ b)
  mul-real-ℕ a b = mul-real-ℚ _ _ ∙ ap real-ℚ (mul-rational-ℕ a b)

  power-real-ℕ :
    (k K : ℕ) → power-ℝ k (real-ℕ K) ＝ real-ℕ (exp-ℕ K k)
  power-real-ℕ zero-ℕ K = power-one-ℝ 0
  power-real-ℕ (succ-ℕ k) K =
    ( power-succ-ℝ k (real-ℕ K)) ∙
    ( ap (_*ℝ real-ℕ K) (power-real-ℕ k K)) ∙
    ( mul-real-ℕ (exp-ℕ K k) K)

  leq-truncated-diff-self-ℕ :
    (n i : ℕ) → leq-ℕ (truncated-diff-ℕ n i) n
  leq-truncated-diff-self-ℕ n zero-ℕ = refl-leq-ℕ n
  leq-truncated-diff-self-ℕ zero-ℕ (succ-ℕ i) = star
  leq-truncated-diff-self-ℕ (succ-ℕ n) (succ-ℕ i) =
    transitive-leq-ℕ (truncated-diff-ℕ n i) n (succ-ℕ n)
      ( succ-leq-ℕ n)
      ( leq-truncated-diff-self-ℕ n i)
```

## 実数の指数函数の項と部分和

```agda
real-inverse-factorial-ℕ : ℕ → ℝ lzero
real-inverse-factorial-ℕ k = real-ℚ (inverse-factorial-ℚ k)

nonnegative-real-inverse-factorial-ℕ : ℕ → ℝ⁰⁺ lzero
nonnegative-real-inverse-factorial-ℕ k =
  nonnegative-ℝ⁺
    ( positive-real-ℚ⁺
      ( positive-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k)))

term-exp-ℝ : ℝ lzero → ℕ → ℝ lzero
term-exp-ℝ x k = real-inverse-factorial-ℕ k *ℝ power-ℝ k x

partial-sum-exp-ℝ : ℝ lzero → ℕ → ℝ lzero
partial-sum-exp-ℝ x n = sum-ℝ₀ n (term-exp-ℝ x)
```

### 非負性と単調性

```agda
abstract
  is-nonnegative-term-exp-ℝ :
    (x : ℝ⁰⁺ lzero) (k : ℕ) → is-nonnegative-ℝ (term-exp-ℝ (real-ℝ⁰⁺ x) k)
  is-nonnegative-term-exp-ℝ x k =
    is-nonnegative-real-ℝ⁰⁺
      ( nonnegative-real-inverse-factorial-ℕ k *ℝ⁰⁺ power-ℝ⁰⁺ k x)

  is-nonnegative-partial-sum-exp-ℝ :
    (x : ℝ⁰⁺ lzero) (n : ℕ) →
    is-nonnegative-ℝ (partial-sum-exp-ℝ (real-ℝ⁰⁺ x) n)
  is-nonnegative-partial-sum-exp-ℝ x n =
    is-nonnegative-sum-ℝ₀ n _ (is-nonnegative-term-exp-ℝ x)

  preserves-leq-term-exp-ℝ :
    (x y : ℝ⁰⁺ lzero) → leq-ℝ⁰⁺ x y → (k : ℕ) →
    leq-ℝ (term-exp-ℝ (real-ℝ⁰⁺ x) k) (term-exp-ℝ (real-ℝ⁰⁺ y) k)
  preserves-leq-term-exp-ℝ x y H k =
    preserves-leq-left-mul-ℝ⁰⁺
      ( nonnegative-real-inverse-factorial-ℕ k)
      ( preserves-leq-power-real-ℝ⁰⁺ k x y H)
```

### 複素数の項との関係

```agda
abstract
  complex-term-exp-ℝ :
    (x : ℝ lzero) (k : ℕ) →
    complex-ℝ (term-exp-ℝ x k) ＝ term-exp-ℂ (complex-ℝ x) k
  complex-term-exp-ℝ x k =
    ( preserves-mul-hom-Commutative-Ring ℝ₀ ℂ₀ (hom-ring-complex-ℝ lzero)) ∙
    ( ap
      ( mul-ℂ (inverse-factorial-ℂ k))
      ( preserves-powers-hom-Commutative-Ring ℝ₀ ℂ₀
        ( hom-ring-complex-ℝ lzero)
        ( k)
        ( x)))

  magnitude-term-exp-ℂ' :
    (z : ℂ lzero) (k : ℕ) →
    magnitude-ℂ (term-exp-ℂ z k) ＝ term-exp-ℝ (magnitude-ℂ z) k
  magnitude-term-exp-ℂ' z k =
    ( distributive-magnitude-mul-ℂ (inverse-factorial-ℂ k) _) ∙
    ( ap-mul-ℝ
      ( ( magnitude-complex-ℝ _) ∙
        ( abs-real-ℝ⁺
          ( positive-real-ℚ⁺
            ( positive-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k)))))
      ( magnitude-power-ℂ₀ k z))
```

### 二項展開

```agda
abstract
  term-exp-add-ℝ :
    (x y : ℝ lzero) (k : ℕ) →
    term-exp-ℝ (x +ℝ y) k ＝
    antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ k
      ( λ i j → term-exp-ℝ x i *ℝ term-exp-ℝ y j)
  term-exp-add-ℝ x y k =
    ap re-ℂ
      ( ( complex-term-exp-ℝ (x +ℝ y) k) ∙
        ( ap
          ( λ w → term-exp-ℂ w k)
          ( preserves-add-hom-Commutative-Ring ℝ₀ ℂ₀
            ( hom-ring-complex-ℝ lzero))) ∙
        ( term-exp-add-ℂ (complex-ℝ x) (complex-ℝ y) k) ∙
        ( htpy-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k)
          ( λ i →
            ( ap-mul-Commutative-Ring ℂ₀
              ( inv (complex-term-exp-ℝ x i))
              ( inv (complex-term-exp-ℝ y (dist-ℕ i k)))) ∙
            ( inv
              ( preserves-mul-hom-Commutative-Ring ℝ₀ ℂ₀
                ( hom-ring-complex-ℝ lzero))))) ∙
        ( inv
          ( preserves-sum-ℕ-hom-Commutative-Ring ℝ₀ ℂ₀
            ( hom-ring-complex-ℝ lzero)
            ( succ-ℕ k)
            ( _))))
```

### 部分和の劣乗法性

```agda
abstract
  leq-mul-partial-sum-exp-ℝ :
    (x y : ℝ⁰⁺ lzero) (n : ℕ) →
    leq-ℝ
      ( partial-sum-exp-ℝ (real-ℝ⁰⁺ x +ℝ real-ℝ⁰⁺ y) n)
      ( partial-sum-exp-ℝ (real-ℝ⁰⁺ x) n *ℝ partial-sum-exp-ℝ (real-ℝ⁰⁺ y) n)
  leq-mul-partial-sum-exp-ℝ x y n =
    trans
      ( leq-eq-ℝ
        ( ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
            ( term-exp-add-ℝ (real-ℝ⁰⁺ x) (real-ℝ⁰⁺ y))) ∙
          ( triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ n F)))
      ( trans
        ( preserves-leq-sum-ℝ₀ n _ _
          ( λ i _ →
            leq-upper-sum-ℝ₀ (truncated-diff-ℕ n i) n (F i)
              ( nonnegative-F i)
              ( leq-truncated-diff-self-ℕ n i)))
        ( leq-eq-ℝ
          ( inv
            ( mul-sum-ℕ-Commutative-Ring ℝ₀ n
              ( term-exp-ℝ (real-ℝ⁰⁺ x))
              ( term-exp-ℝ (real-ℝ⁰⁺ y))))))
    where
    trans : {a b c : ℝ lzero} → leq-ℝ a b → leq-ℝ b c → leq-ℝ a c
    trans {a} {b} {c} p q = transitive-leq-ℝ a b c q p
    F : ℕ → ℕ → ℝ lzero
    F i j = term-exp-ℝ (real-ℝ⁰⁺ x) i *ℝ term-exp-ℝ (real-ℝ⁰⁺ y) j
    nonnegative-F : (i j : ℕ) → is-nonnegative-ℝ (F i j)
    nonnegative-F i j =
      is-nonnegative-real-ℝ⁰⁺
        ( ( term-exp-ℝ (real-ℝ⁰⁺ x) i , is-nonnegative-term-exp-ℝ x i) *ℝ⁰⁺
          ( term-exp-ℝ (real-ℝ⁰⁺ y) j , is-nonnegative-term-exp-ℝ y j))
```

## $S_N(1) \le 3$

```agda
abstract
  mul-succ-inverse-factorial-ℚ :
    (k : ℕ) →
    rational-ℕ (succ-ℕ k) *ℚ inverse-factorial-ℚ (succ-ℕ k) ＝
    inverse-factorial-ℚ k
  mul-succ-inverse-factorial-ℚ k =
    equational-reasoning
      s *ℚ I1
      ＝ (s *ℚ I1) *ℚ (f *ℚ I0)
        by
          inv
            ( ( ap
                ( (s *ℚ I1) *ℚ_)
                ( right-inverse-law-reciprocal-rational-ℕ⁺
                  ( nonzero-factorial-ℕ k))) ∙
              ( right-unit-law-mul-ℚ _))
      ＝ ((s *ℚ I1) *ℚ f) *ℚ I0
        by inv (associative-mul-ℚ _ _ _)
      ＝ ((f *ℚ s) *ℚ I1) *ℚ I0
        by
          ap
            ( _*ℚ I0)
            ( commutative-mul-ℚ (s *ℚ I1) f ∙ inv (associative-mul-ℚ f s I1))
      ＝ (rational-ℕ (factorial-ℕ k *ℕ succ-ℕ k) *ℚ I1) *ℚ I0
        by ap (λ q → (q *ℚ I1) *ℚ I0) (mul-rational-ℕ (factorial-ℕ k) (succ-ℕ k))
      ＝ one-ℚ *ℚ I0
        by
          ap
            ( _*ℚ I0)
            ( right-inverse-law-reciprocal-rational-ℕ⁺
              ( nonzero-factorial-ℕ (succ-ℕ k)))
      ＝ I0
        by left-unit-law-mul-ℚ I0
    where
    s f I0 I1 : ℚ
    s = rational-ℕ (succ-ℕ k)
    f = rational-ℕ (factorial-ℕ k)
    I0 = inverse-factorial-ℚ k
    I1 = inverse-factorial-ℚ (succ-ℕ k)

  mul-succ-real-inverse-factorial-ℕ :
    (k : ℕ) →
    real-ℕ (succ-ℕ k) *ℝ real-inverse-factorial-ℕ (succ-ℕ k) ＝
    real-inverse-factorial-ℕ k
  mul-succ-real-inverse-factorial-ℕ k =
    mul-real-ℚ _ _ ∙ ap real-ℚ (mul-succ-inverse-factorial-ℚ k)

  inverse-factorial-zero-ℚ : inverse-factorial-ℚ 0 ＝ one-ℚ
  inverse-factorial-zero-ℚ =
    inv (right-unit-law-mul-ℚ _) ∙
    left-inverse-law-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ 0)

  inverse-factorial-one-ℚ : inverse-factorial-ℚ 1 ＝ one-ℚ
  inverse-factorial-one-ℚ =
    inv (right-unit-law-mul-ℚ _) ∙
    left-inverse-law-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ 1)

  double-real-ℝ : (a : ℝ lzero) → a +ℝ a ＝ real-ℕ 2 *ℝ a
  double-real-ℝ a =
    ( ap-add-ℝ (inv (left-unit-law-mul-ℝ a)) (inv (left-unit-law-mul-ℝ a))) ∙
    ( inv (right-distributive-mul-add-ℝ one-ℝ one-ℝ a)) ∙
    ( ap (_*ℝ a) (add-real-ℕ 1 1))

  leq-double-real-inverse-factorial-ℕ :
    (n : ℕ) →
    leq-ℝ
      ( real-inverse-factorial-ℕ (succ-ℕ (succ-ℕ n)) +ℝ
        real-inverse-factorial-ℕ (succ-ℕ (succ-ℕ n)))
      ( real-inverse-factorial-ℕ (succ-ℕ n))
  leq-double-real-inverse-factorial-ℕ n =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (mul-succ-real-inverse-factorial-ℕ (succ-ℕ n)))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-right-mul-ℝ⁰⁺
          ( nonnegative-real-inverse-factorial-ℕ (succ-ℕ (succ-ℕ n)))
          ( preserves-leq-real-ℕ {2} {succ-ℕ (succ-ℕ n)} star))
        ( leq-eq-ℝ (double-real-ℝ _)))

  eq-term-exp-one-ℝ :
    (k : ℕ) → term-exp-ℝ one-ℝ k ＝ real-inverse-factorial-ℕ k
  eq-term-exp-one-ℝ k =
    ap (real-inverse-factorial-ℕ k *ℝ_) (power-one-ℝ k) ∙
    right-unit-law-mul-ℝ _

  invariant-partial-sum-exp-one-ℝ :
    (n : ℕ) →
    leq-ℝ
      ( sum-ℝ₀ (succ-ℕ n) real-inverse-factorial-ℕ +ℝ
        ( real-inverse-factorial-ℕ (succ-ℕ n) +ℝ
          real-inverse-factorial-ℕ (succ-ℕ n)))
      ( real-ℕ 3)
  invariant-partial-sum-exp-one-ℝ zero-ℕ =
    leq-eq-ℝ
      ( ( ap-add-ℝ
          ( ( left-unit-law-add-Commutative-Ring ℝ₀ _) ∙
            ( ap real-ℚ inverse-factorial-zero-ℚ))
          ( ap-add-ℝ
            ( ap real-ℚ inverse-factorial-one-ℚ)
            ( ap real-ℚ inverse-factorial-one-ℚ))) ∙
        ( ap (one-ℝ +ℝ_) (add-real-ℕ 1 1)) ∙
        ( add-real-ℕ 1 2))
  invariant-partial-sum-exp-one-ℝ (succ-ℕ n) =
    transitive-leq-ℝ _ _ _
      ( invariant-partial-sum-exp-one-ℝ n)
      ( transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (associative-add-ℝ _ _ _))
        ( preserves-leq-left-add-ℝ
          ( sum-ℝ₀ (succ-ℕ n) u +ℝ u (succ-ℕ n))
          ( _)
          ( _)
          ( leq-double-real-inverse-factorial-ℕ n)))
    where
    u : ℕ → ℝ lzero
    u = real-inverse-factorial-ℕ

  leq-partial-sum-exp-one-ℝ :
    (N : ℕ) → leq-ℝ (partial-sum-exp-ℝ one-ℝ N) (real-ℕ 3)
  leq-partial-sum-exp-one-ℝ N =
    transitive-leq-ℝ _ _ _
      ( invariant-partial-sum-exp-one-ℝ N)
      ( transitive-leq-ℝ _ _ _
        ( leq-left-add-real-ℝ⁰⁺
          ( sum-ℝ₀ (succ-ℕ N) u)
          ( nonnegative-real-inverse-factorial-ℕ (succ-ℕ N) +ℝ⁰⁺
            nonnegative-real-inverse-factorial-ℕ (succ-ℕ N)))
        ( transitive-leq-ℝ _ _ _
          ( leq-upper-sum-ℝ₀ N (succ-ℕ N) u
            ( λ k → is-nonnegative-real-ℝ⁰⁺ (nonnegative-real-inverse-factorial-ℕ k))
            ( succ-leq-ℕ N))
          ( leq-eq-ℝ (htpy-sum-ℕ-Commutative-Ring ℝ₀ N eq-term-exp-one-ℝ))))
    where
    u : ℕ → ℝ lzero
    u = real-inverse-factorial-ℕ
```

## $S_N(0) \le 1$

```agda
abstract
  eq-term-exp-succ-zero-ℝ :
    (k : ℕ) → term-exp-ℝ zero-ℝ (succ-ℕ k) ＝ zero-Commutative-Ring ℝ₀
  eq-term-exp-succ-zero-ℝ k =
    ( ap
      ( real-inverse-factorial-ℕ (succ-ℕ k) *ℝ_)
      ( ( power-succ-ℝ k zero-ℝ) ∙
        ( eq-raise-zero-is-zero-ℝ (right-zero-law-mul-ℝ (power-ℝ k zero-ℝ))))) ∙
    ( right-zero-law-mul-Commutative-Ring ℝ₀ _)

  eq-partial-sum-exp-zero-ℝ :
    (N : ℕ) → partial-sum-exp-ℝ zero-ℝ (succ-ℕ N) ＝ one-ℝ
  eq-partial-sum-exp-zero-ℝ zero-ℕ =
    ( left-unit-law-add-Commutative-Ring ℝ₀ _) ∙
    ( ap (real-inverse-factorial-ℕ 0 *ℝ_) (power-one-ℝ 0)) ∙
    ( right-unit-law-mul-ℝ _) ∙
    ( ap real-ℚ inverse-factorial-zero-ℚ)
  eq-partial-sum-exp-zero-ℝ (succ-ℕ N) =
    ( ap-add-Commutative-Ring ℝ₀
      ( eq-partial-sum-exp-zero-ℝ N)
      ( eq-term-exp-succ-zero-ℝ N)) ∙
    ( right-unit-law-add-Commutative-Ring ℝ₀ one-ℝ)

  leq-partial-sum-exp-zero-ℝ :
    (N : ℕ) → leq-ℝ (partial-sum-exp-ℝ zero-ℝ N) one-ℝ
  leq-partial-sum-exp-zero-ℝ N =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (eq-partial-sum-exp-zero-ℝ N))
      ( leq-upper-sum-ℝ₀ N (succ-ℕ N) _
        ( is-nonnegative-term-exp-ℝ (zero-ℝ , refl-leq-ℝ zero-ℝ))
        ( succ-leq-ℕ N))
```

## $S_N(y) \le 3^y$

```agda
abstract
  leq-partial-sum-exp-real-ℕ :
    (y N : ℕ) →
    leq-ℝ (partial-sum-exp-ℝ (real-ℕ y) N) (real-ℕ (exp-ℕ 3 y))
  leq-partial-sum-exp-real-ℕ zero-ℕ N = leq-partial-sum-exp-zero-ℝ N
  leq-partial-sum-exp-real-ℕ (succ-ℕ y) N =
    trans
      ( leq-eq-ℝ
        ( ap (λ x → partial-sum-exp-ℝ x N) (inv (add-real-ℕ y 1))))
      ( trans
        ( leq-mul-partial-sum-exp-ℝ (nonnegative-real-ℕ y) (nonnegative-real-ℕ 1) N)
        ( trans
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( partial-sum-exp-ℝ (real-ℕ y) N ,
              is-nonnegative-partial-sum-exp-ℝ (nonnegative-real-ℕ y) N)
            ( leq-partial-sum-exp-one-ℝ N))
          ( trans
            ( preserves-leq-right-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ 3)
              ( leq-partial-sum-exp-real-ℕ y N))
            ( leq-eq-ℝ (mul-real-ℕ (exp-ℕ 3 y) 3)))))
    where
    trans : {a b c : ℝ lzero} → leq-ℝ a b → leq-ℝ b c → leq-ℝ a c
    trans {a} {b} {c} p q = transitive-leq-ℝ a b c q p
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（$\sum_{k<N} y^k/k! \le e^y \le 3^y$ を，
  部分和の劣乗法性 $S_N(x+y) \le S_N(x)S_N(y)$ と $S_N(1) \le 3$ から直接示したもの）．
- 二項展開は `term-exp-add-ℂ`（`GelfondSchneider.Analysis.Exponential.Addition.Binomial`）を，
  三角形・正方形の和は `GelfondSchneider.Sums.NaturalIndexed` を使った．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`power-succ-ℝ`，`power-one-ℝ`，`preserves-leq-power-real-ℝ⁰⁺`），
  `elementary-number-theory/unit-fractions-rational-numbers`
  （`left-` / `right-inverse-law-reciprocal-rational-ℕ⁺`），
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-left-mul-ℝ⁰⁺` など）．
