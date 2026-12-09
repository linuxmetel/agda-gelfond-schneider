# 部分和の積と，和の部分和の差の評価（加法公式の補助）

$S_n(z) = \sum_{k < n} z^k / k!$ とし，$\rho = \lvert z \rvert + \lvert w \rvert$（実数を複素数とみたもの）とおく．
このファイルの主結果は，すべての $n$ について

$$
\lvert S_n(z) S_n(w) - S_n(z + w) \rvert \leq \lvert S_{2n}(\rho) - S_n(\rho) \rvert
$$

が成り立つこと（`bound-cauchy-product-exp-ℂ`）．

証明の流れ（$t_k(z) = z^k/k!$，$f(i,j) = t_i(z)\,t_j(w)$，$F(i,j) = \lvert t_i(z)\rvert\,\lvert t_j(w)\rvert$）：

1. $S_n(z) S_n(w) = \sum_{i<n}\sum_{j<n} f(i,j)$，二項定理から $S_n(z+w) = \sum_{i<n}\sum_{j < n - i} f(i,j)$．
2. 差は $\sum_{i<n} \sum_{n - i \leq j < n} f(i,j)$．三角不等式で $F$ の同じ和で抑える．
3. $F \geq 0$ なので，和の範囲を $\{(i,j) : n \leq i + j < 2n\}$ に広げてよい．
4. その和は二項定理（実数版を複素数で計算）で $S_{2n}(\rho) - S_n(\rho)$ に等しい．

```agda
module GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.binary-transport

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.difference-natural-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.unit-fractions-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.negation-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Exponential.Addition.Sums
open import GelfondSchneider.Analysis.Exponential.Addition.Magnitude
open import GelfondSchneider.Analysis.Exponential.Addition.Binomial
open import GelfondSchneider.Sums.Inequalities
```

</details>

## 環についての小さな補題

和の差の補題（`diff-add-left-Commutative-Ring`，`diff-sum-ℕ-Commutative-Ring`，
`diff-truncated-sum-ℕ-Commutative-Ring`）と `truncated-diff-add-ℕ` は，
`GelfondSchneider.Sums.NaturalIndexed` に移した（`Addition.Sums` から再び公開される）．

```agda
abstract
  leq-pred-ℕ : (i n : ℕ) → leq-ℕ (succ-ℕ i) n → leq-ℕ i n
  leq-pred-ℕ i n H = transitive-leq-ℕ i (succ-ℕ i) n H (succ-leq-ℕ i)
```

## 実数の和の不等式

```agda
ℝ₀ : Commutative-Ring (lsuc lzero)
ℝ₀ = commutative-ring-ℝ lzero

ℂ₀ : Commutative-Ring (lsuc lzero)
ℂ₀ = commutative-ring-ℂ₀

sum-ℝ₀ : ℕ → (ℕ → ℝ lzero) → ℝ lzero
sum-ℝ₀ = sum-ℕ-Commutative-Ring ℝ₀

sum-ℂ₀ : ℕ → (ℕ → ℂ lzero) → ℂ lzero
sum-ℂ₀ = sum-ℕ-Commutative-Ring ℂ₀
```

以下の補題の証明は，宇宙レベルについて一般化して `GelfondSchneider.Sums.Inequalities` に移した．
ここではレベル `lzero` の場合として，これまでの名前で参照できるようにしておく．

```agda
is-nonnegative-zero-ℝ₀ : is-nonnegative-ℝ (zero-Commutative-Ring ℝ₀)
is-nonnegative-zero-ℝ₀ = is-nonnegative-zero-commutative-ring-ℝ lzero

is-nonnegative-sum-ℝ₀ :
  (n : ℕ) (G : ℕ → ℝ lzero) → ((k : ℕ) → is-nonnegative-ℝ (G k)) →
  is-nonnegative-ℝ (sum-ℝ₀ n G)
is-nonnegative-sum-ℝ₀ = is-nonnegative-sum-ℕ-ℝ

preserves-leq-sum-ℝ₀ :
  (n : ℕ) (g h : ℕ → ℝ lzero) →
  ((k : ℕ) → leq-ℕ (succ-ℕ k) n → leq-ℝ (g k) (h k)) →
  leq-ℝ (sum-ℝ₀ n g) (sum-ℝ₀ n h)
preserves-leq-sum-ℝ₀ = preserves-leq-sum-ℕ-ℝ

leq-add-sum-ℝ₀ :
  (a d : ℕ) (G : ℕ → ℝ lzero) → ((k : ℕ) → is-nonnegative-ℝ (G k)) →
  leq-ℝ (sum-ℝ₀ a G) (sum-ℝ₀ (a +ℕ d) G)
leq-add-sum-ℝ₀ = leq-add-sum-ℕ-ℝ

leq-upper-sum-ℝ₀ :
  (a b : ℕ) (G : ℕ → ℝ lzero) → ((k : ℕ) → is-nonnegative-ℝ (G k)) →
  leq-ℕ a b → leq-ℝ (sum-ℝ₀ a G) (sum-ℝ₀ b G)
leq-upper-sum-ℝ₀ = leq-upper-sum-ℕ-ℝ
```

## 複素数の和の三角不等式

```agda
magnitude-zero-ℂ₀ :
  magnitude-ℂ (zero-Commutative-Ring ℂ₀) ＝ zero-Commutative-Ring ℝ₀
magnitude-zero-ℂ₀ = magnitude-zero-commutative-ring-ℂ lzero

triangle-inequality-sum-ℂ₀ :
  (n : ℕ) (g : ℕ → ℂ lzero) →
  leq-ℝ (magnitude-ℂ (sum-ℂ₀ n g)) (sum-ℝ₀ n (λ k → magnitude-ℂ (g k)))
triangle-inequality-sum-ℂ₀ = triangle-inequality-sum-ℕ-ℂ

abstract
  magnitude-one-ℂ₀ :
    magnitude-ℂ (one-Commutative-Ring ℂ₀) ＝ one-Commutative-Ring ℝ₀
  magnitude-one-ℂ₀ = magnitude-raise-ℂ lzero one-ℂ ∙ ap (raise-ℝ lzero) magnitude-one-ℂ

  magnitude-power-ℂ₀ :
    (n : ℕ) (u : ℂ lzero) →
    magnitude-ℂ (power-Commutative-Ring ℂ₀ n u) ＝
    power-Commutative-Ring ℝ₀ n (magnitude-ℂ u)
  magnitude-power-ℂ₀ zero-ℕ u = magnitude-one-ℂ₀
  magnitude-power-ℂ₀ (succ-ℕ n) u =
    ( ap magnitude-ℂ (power-succ-Commutative-Ring ℂ₀ n u)) ∙
    ( distributive-magnitude-mul-ℂ _ u) ∙
    ( ap-mul-ℝ (magnitude-power-ℂ₀ n u) refl) ∙
    ( inv (power-succ-Commutative-Ring ℝ₀ n (magnitude-ℂ u)))
```

## 項の絶対値

```agda
complex-ℝ₀ : ℝ lzero → ℂ lzero
complex-ℝ₀ =
  map-hom-Commutative-Ring ℝ₀ ℂ₀ (hom-ring-complex-ℝ lzero)

abstract
  complex-magnitude-term-exp-ℂ :
    (u : ℂ lzero) (i : ℕ) →
    complex-ℝ (magnitude-ℂ (term-exp-ℂ u i)) ＝
    term-exp-ℂ (complex-ℝ (magnitude-ℂ u)) i
  complex-magnitude-term-exp-ℂ u i =
    ( ap
      ( complex-ℝ)
      ( ( distributive-magnitude-mul-ℂ (inverse-factorial-ℂ i) _) ∙
        ( ap-mul-ℝ
          ( ( magnitude-complex-ℝ _) ∙
            ( abs-real-ℝ⁺
              ( positive-real-ℚ⁺
                ( positive-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ i)))))
          ( magnitude-power-ℂ₀ i u)))) ∙
    ( preserves-mul-hom-Commutative-Ring ℝ₀ ℂ₀ (hom-ring-complex-ℝ lzero)) ∙
    ( ap
      ( mul-ℂ (inverse-factorial-ℂ i))
      ( preserves-powers-hom-Commutative-Ring ℝ₀ ℂ₀
        ( hom-ring-complex-ℝ lzero)
        ( i)
        ( magnitude-ℂ u)))
```

## 主な評価

```agda
module _
  (z w : ℂ lzero)
  where

  f-cauchy-product-exp-ℂ : ℕ → ℕ → ℂ lzero
  f-cauchy-product-exp-ℂ i j = mul-ℂ (term-exp-ℂ z i) (term-exp-ℂ w j)

  F-cauchy-product-exp-ℂ : ℕ → ℕ → ℝ lzero
  F-cauchy-product-exp-ℂ i j =
    magnitude-ℂ (term-exp-ℂ z i) *ℝ magnitude-ℂ (term-exp-ℂ w j)

  radius-cauchy-product-exp-ℂ : ℂ lzero
  radius-cauchy-product-exp-ℂ =
    add-ℂ (complex-ℝ (magnitude-ℂ z)) (complex-ℝ (magnitude-ℂ w))

  abstract
    eq-partial-sum-exp-ℂ :
      (u : ℂ lzero) (n : ℕ) →
      partial-sum-exp-ℂ u n ＝ sum-ℂ₀ n (term-exp-ℂ u)
    eq-partial-sum-exp-ℂ u n =
      eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℂ₀ n (term-exp-ℂ u)

    is-nonnegative-F-cauchy-product-exp-ℂ :
      (i j : ℕ) → is-nonnegative-ℝ (F-cauchy-product-exp-ℂ i j)
    is-nonnegative-F-cauchy-product-exp-ℂ i j =
      is-nonnegative-real-ℝ⁰⁺
        ( nonnegative-magnitude-ℂ (term-exp-ℂ z i) *ℝ⁰⁺
          nonnegative-magnitude-ℂ (term-exp-ℂ w j))

    complex-sum-antidiagonal-F-cauchy-product-exp-ℂ :
      (m : ℕ) →
      complex-ℝ
        ( sum-ℝ₀ m
          ( λ k →
            antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ k
              F-cauchy-product-exp-ℂ)) ＝
      partial-sum-exp-ℂ radius-cauchy-product-exp-ℂ m
    complex-sum-antidiagonal-F-cauchy-product-exp-ℂ m =
      ( preserves-sum-ℕ-hom-Commutative-Ring ℝ₀ ℂ₀
        ( hom-ring-complex-ℝ lzero) m _) ∙
      ( htpy-sum-ℕ-Commutative-Ring ℂ₀ m
        ( λ k →
          ( preserves-sum-ℕ-hom-Commutative-Ring ℝ₀ ℂ₀
            ( hom-ring-complex-ℝ lzero) (succ-ℕ k) _) ∙
          ( htpy-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k)
            ( λ i →
              ( preserves-mul-hom-Commutative-Ring ℝ₀ ℂ₀
                ( hom-ring-complex-ℝ lzero)) ∙
              ( ap-mul-Commutative-Ring ℂ₀
                ( complex-magnitude-term-exp-ℂ z i)
                ( complex-magnitude-term-exp-ℂ w (dist-ℕ i k))))) ∙
          ( inv
            ( term-exp-add-ℂ
              ( complex-ℝ (magnitude-ℂ z))
              ( complex-ℝ (magnitude-ℂ w))
              ( k))))) ∙
      ( inv (eq-partial-sum-exp-ℂ radius-cauchy-product-exp-ℂ m))

    bound-cauchy-product-exp-ℂ :
      (n : ℕ) →
      leq-ℝ
        ( magnitude-ℂ
          ( add-ℂ
            ( mul-ℂ (partial-sum-exp-ℂ z n) (partial-sum-exp-ℂ w n))
            ( neg-ℂ (partial-sum-exp-ℂ (add-ℂ z w) n))))
        ( magnitude-ℂ
          ( add-ℂ
            ( partial-sum-exp-ℂ radius-cauchy-product-exp-ℂ (n +ℕ n))
            ( neg-ℂ (partial-sum-exp-ℂ radius-cauchy-product-exp-ℂ n))))
    bound-cauchy-product-exp-ℂ n =
      trans
        ( leq-eq-ℝ (ap magnitude-ℂ eq-lhs))
        ( trans
          ( triangle-inequality-sum-ℂ₀ n _)
          ( trans
            ( preserves-leq-sum-ℝ₀ n _ _
              ( λ i _ → triangle-inequality-sum-ℂ₀ i _))
            ( trans
              ( leq-eq-ℝ
                ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
                  ( λ i →
                    htpy-sum-ℕ-Commutative-Ring ℝ₀ i
                      ( λ k → distributive-magnitude-mul-ℂ _ _))))
              ( trans
                ( leq-eq-ℝ eq-real-side)
                ( trans
                  ( preserves-leq-sum-ℝ₀ n _ _
                    ( λ i H → leq-step i (leq-pred-ℕ i n H)))
                  ( trans
                    ( leq-upper-sum-ℝ₀ n (n +ℕ n) D nonnegative-D
                      ( leq-add-ℕ n n))
                    ( trans
                      ( leq-eq-ℝ eq-D-sum)
                      ( leq-rhs))))))))
      where
      f : ℕ → ℕ → ℂ lzero
      f = f-cauchy-product-exp-ℂ
      F : ℕ → ℕ → ℝ lzero
      F = F-cauchy-product-exp-ℂ
      ρ : ℂ lzero
      ρ = radius-cauchy-product-exp-ℂ
      td : ℕ → ℕ → ℕ
      td = truncated-diff-ℕ
      trans :
        {x y z : ℝ lzero} → leq-ℝ x y → leq-ℝ y z → leq-ℝ x z
      trans {x} {y} {z} p q = transitive-leq-ℝ x y z q p
      AD : ℕ → ℝ lzero
      AD k = antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ k F
      D : ℕ → ℝ lzero
      D i =
        add-ℝ (sum-ℝ₀ (td (n +ℕ n) i) (F i)) (neg-ℝ (sum-ℝ₀ (td n i) (F i)))
      Dr : ℝ lzero
      Dr = add-ℝ (sum-ℝ₀ (n +ℕ n) AD) (neg-ℝ (sum-ℝ₀ n AD))
      eq-lhs :
        add-ℂ
          ( mul-ℂ (partial-sum-exp-ℂ z n) (partial-sum-exp-ℂ w n))
          ( neg-ℂ (partial-sum-exp-ℂ (add-ℂ z w) n)) ＝
        sum-ℂ₀ n (λ i → sum-ℂ₀ i (λ k → f i (td n i +ℕ k)))
      eq-lhs =
        ( ap-add-Commutative-Ring ℂ₀
          ( ( ap-mul-Commutative-Ring ℂ₀
              ( eq-partial-sum-exp-ℂ z n)
              ( eq-partial-sum-exp-ℂ w n)) ∙
            ( mul-sum-ℕ-Commutative-Ring ℂ₀ n (term-exp-ℂ z) (term-exp-ℂ w)))
          ( ap neg-ℂ
            ( ( eq-partial-sum-exp-ℂ (add-ℂ z w) n) ∙
              ( htpy-sum-ℕ-Commutative-Ring ℂ₀ n (term-exp-add-ℂ z w)) ∙
              ( triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring ℂ₀ n f)))) ∙
        ( diff-sum-ℕ-Commutative-Ring ℂ₀ n _ _) ∙
        ( htpy-bounded-sum-ℕ-Commutative-Ring ℂ₀ n
          ( λ i H →
            diff-truncated-sum-ℕ-Commutative-Ring ℂ₀ n i (f i)
              ( leq-pred-ℕ i n H)))
      eq-real-side :
        sum-ℝ₀ n (λ i → sum-ℝ₀ i (λ k → F i (td n i +ℕ k))) ＝
        sum-ℝ₀ n
          ( λ i →
            add-ℝ (sum-ℝ₀ n (F i)) (neg-ℝ (sum-ℝ₀ (td n i) (F i))))
      eq-real-side =
        inv
          ( htpy-bounded-sum-ℕ-Commutative-Ring ℝ₀ n
            ( λ i H →
              diff-truncated-sum-ℕ-Commutative-Ring ℝ₀ n i (F i)
                ( leq-pred-ℕ i n H)))
      nonnegative-F : (i k : ℕ) → is-nonnegative-ℝ (F i k)
      nonnegative-F = is-nonnegative-F-cauchy-product-exp-ℂ
      leq-step :
        (i : ℕ) → leq-ℕ i n →
        leq-ℝ
          ( add-ℝ (sum-ℝ₀ n (F i)) (neg-ℝ (sum-ℝ₀ (td n i) (F i))))
          ( D i)
      leq-step i H =
        preserves-leq-right-add-ℝ
          ( neg-ℝ (sum-ℝ₀ (td n i) (F i)))
          ( _)
          ( _)
          ( leq-upper-sum-ℝ₀ n (td (n +ℕ n) i) (F i) (nonnegative-F i)
            ( tr
              ( leq-ℕ n)
              ( inv (truncated-diff-add-ℕ n n i H))
              ( leq-add-ℕ' n (td n i))))
      nonnegative-D : (i : ℕ) → is-nonnegative-ℝ (D i)
      nonnegative-D i =
        is-nonnegative-diff-leq-ℝ
          ( leq-upper-sum-ℝ₀ (td n i) (td (n +ℕ n) i) (F i) (nonnegative-F i)
            ( leq-truncated-diff-ℕ n (n +ℕ n) i (leq-add-ℕ n n)))
      eq-D-sum : sum-ℝ₀ (n +ℕ n) D ＝ Dr
      eq-D-sum =
        ( inv (diff-sum-ℕ-Commutative-Ring ℝ₀ (n +ℕ n) _ _)) ∙
        ( ap-add-ℝ
          ( inv (triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ (n +ℕ n) F))
          ( ap neg-ℝ
            ( ( extend-triangle-sum-ℕ-Commutative-Ring ℝ₀ n n F) ∙
              ( inv (triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring ℝ₀ n F)))))
      eq-complex-Dr :
        complex-ℝ Dr ＝
        add-ℂ
          ( partial-sum-exp-ℂ ρ (n +ℕ n))
          ( neg-ℂ (partial-sum-exp-ℂ ρ n))
      eq-complex-Dr =
        ( preserves-add-hom-Commutative-Ring ℝ₀ ℂ₀ (hom-ring-complex-ℝ lzero)) ∙
        ( ap-add-Commutative-Ring ℂ₀
          ( complex-sum-antidiagonal-F-cauchy-product-exp-ℂ (n +ℕ n))
          ( ( preserves-neg-hom-Commutative-Ring ℝ₀ ℂ₀
              ( hom-ring-complex-ℝ lzero)) ∙
            ( ap neg-ℂ (complex-sum-antidiagonal-F-cauchy-product-exp-ℂ n))))
      leq-rhs :
        leq-ℝ Dr
          ( magnitude-ℂ
            ( add-ℂ
              ( partial-sum-exp-ℂ ρ (n +ℕ n))
              ( neg-ℂ (partial-sum-exp-ℂ ρ n))))
      leq-rhs =
        tr
          ( leq-ℝ Dr)
          ( inv (magnitude-complex-ℝ Dr) ∙ ap magnitude-ℂ eq-complex-Dr)
          ( leq-abs-ℝ Dr)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（Cauchy 積の標準的な評価：
  $\lvert S_n(z)S_n(w) - S_n(z+w)\rvert \leq S_{2n}(\lvert z\rvert + \lvert w\rvert) - S_n(\lvert z\rvert + \lvert w\rvert)$）．
- 和の差の補題と，実数・複素数の和の不等式（`…-sum-ℝ₀`，`triangle-inequality-sum-ℂ₀`）の証明は
  `GelfondSchneider.Sums.NaturalIndexed` と `GelfondSchneider.Sums.Inequalities` に移した（出典はそちらを見る）．
