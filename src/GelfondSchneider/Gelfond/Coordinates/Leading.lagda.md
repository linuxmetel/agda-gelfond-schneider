# 主係数とモニックな関係，一つの根の座標系

$f \in \mathbb{Z}[x]$，$f \ne 0$，$f(x) = 0$ とする．

1. **主係数の取り出し**（`leading-index-integer-polynomial`）：
   「$f_D \ne 0$ かつ $n > D$ なら $f_n = 0$」となる $D$ は一意なので，この型は命題である．
   よって多項式の次数の上界の ∃ を外し，上界 $N$ から下へ $f_n = 0$ かを判定して $D$ を探せる．
   すべての係数が $0$ なら $f = 0$ となり仮定に反する．
2. **モニックな関係**（`monic-relation-leading-ℂ`）：$a = f_D$，$z = a x$ とおくと
   $$
   z^{D+1} = \sum_{n<D+1} r_n z^n, \qquad r_0 = 0,\quad r_{n+1} = -f_n a^{D-1-n}\ (n < D).
   $$
   証明：$0 = a^D x \cdot \sum_{n \le D} f_n x^n = \sum_{n<D} f_n a^{D-1-n} z^{n+1} + z^{D+1}$．
   （次数 $D = 0$ でも成り立つ．そのとき関係は $z = 0$．）
3. **座標系**（`single-coordinate-system-root-ℂ`）：$c = \lvert a \rvert \ge 1$．
   $a > 0$ なら $c x = z$，$a < 0$ なら $c x = -z$ で，$z$ の座標は簡約 $R_1$（`Coordinates.Reduction`）．

```agda
module GelfondSchneider.Gelfond.Coordinates.Leading where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.negation
open import foundation.propositions
open import foundation.subtypes
open import foundation.dependent-products-propositions
open import foundation.conjunction
open import foundation.function-extensionality
open import foundation.propositional-truncations
open import foundation.transport-along-identifications
open import foundation.sets

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.equality-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.equality-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers

open import group-theory.abelian-groups

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Transcendence.Complex.Evaluation
open import GelfondSchneider.Gelfond.Coordinates.Basics
open import GelfondSchneider.Gelfond.Coordinates.Reduction
```

</details>

## 主係数の取り出し

```agda
module _
  (f : integer-polynomial 1)
  where

  coefficient-leading : ℕ → ℤ
  coefficient-leading =
    coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring f

  is-leading-index-prop-integer-polynomial : ℕ → Prop lzero
  is-leading-index-prop-integer-polynomial D =
    product-Prop
      ( neg-type-Prop (coefficient-leading D ＝ zero-ℤ))
      ( Π-Prop ℕ
        ( λ n →
          function-Prop
            ( leq-ℕ (succ-ℕ D) n)
            ( Id-Prop ℤ-Set (coefficient-leading n) zero-ℤ)))

  leading-index-integer-polynomial-type : UU lzero
  leading-index-integer-polynomial-type =
    type-subtype is-leading-index-prop-integer-polynomial

  abstract
    eq-leading-index-integer-polynomial :
      (D D' : ℕ) →
      type-Prop (is-leading-index-prop-integer-polynomial D) →
      type-Prop (is-leading-index-prop-integer-polynomial D') →
      D ＝ D'
    eq-leading-index-integer-polynomial D D' (nD , HD) (nD' , HD')
      with has-decidable-equality-ℕ D D'
    ... | inl e = e
    ... | inr ne =
      ex-falso
        ( rec-coproduct
          ( λ D≤D' →
            nD' (HD D' (leq-succ-le-ℕ D D' (le-leq-neq-ℕ D≤D' ne))))
          ( λ D'≤D →
            nD (HD' D (leq-succ-le-ℕ D' D (le-leq-neq-ℕ D'≤D (ne ∘ inv)))))
          ( linear-leq-ℕ D D'))

    is-prop-leading-index-integer-polynomial-type :
      is-prop leading-index-integer-polynomial-type
    is-prop-leading-index-integer-polynomial-type =
      is-prop-all-elements-equal
        ( λ (D , HD) (D' , HD') →
          eq-type-subtype is-leading-index-prop-integer-polynomial
            ( eq-leading-index-integer-polynomial D D' HD HD'))

  leading-index-prop-integer-polynomial : Prop lzero
  leading-index-prop-integer-polynomial =
    ( leading-index-integer-polynomial-type ,
      is-prop-leading-index-integer-polynomial-type)

  search-leading-index-integer-polynomial :
    (N : ℕ) → ((n : ℕ) → leq-ℕ N n → coefficient-leading n ＝ zero-ℤ) →
    ((n : ℕ) → coefficient-leading n ＝ zero-ℤ) +
    leading-index-integer-polynomial-type
  search-leading-index-integer-polynomial zero-ℕ H =
    inl (λ n → H n (leq-zero-ℕ n))
  search-leading-index-integer-polynomial (succ-ℕ N) H
    with has-decidable-equality-ℤ (coefficient-leading N) zero-ℤ
  ... | inr np = inr (N , np , H)
  ... | inl p =
    search-leading-index-integer-polynomial N H'
    where
    H' : (n : ℕ) → leq-ℕ N n → coefficient-leading n ＝ zero-ℤ
    H' n K with has-decidable-equality-ℕ N n
    ... | inl e = tr (λ m → coefficient-leading m ＝ zero-ℤ) e p
    ... | inr ne = H n (leq-succ-le-ℕ N n (le-leq-neq-ℕ K ne))

  abstract
    is-zero-all-coefficients-integer-polynomial :
      ((n : ℕ) → coefficient-leading n ＝ zero-ℤ) →
      f ＝ zero-integer-polynomial 1
    is-zero-all-coefficients-integer-polynomial H =
      eq-polynomial-Commutative-Ring ℤ-Commutative-Ring
        ( ap formal-power-series-coefficients-Commutative-Semiring (eq-htpy H))

  leading-index-integer-polynomial :
    is-nonzero-integer-polynomial-one-variable f →
    leading-index-integer-polynomial-type
  leading-index-integer-polynomial nz =
    map-universal-property-trunc-Prop
      ( leading-index-prop-integer-polynomial)
      ( λ (N , HN) →
        rec-coproduct
          ( λ H → ex-falso (nz (is-zero-all-coefficients-integer-polynomial H)))
          ( id)
          ( search-leading-index-integer-polynomial N HN))
      ( is-polynomial-formal-power-series-polynomial-Commutative-Ring
        ( ℤ-Commutative-Ring)
        ( f))
```

## モニックな関係

```agda
module _
  (x : ℂ lzero) (D : ℕ) (c : ℕ → ℤ)
  (H0 :
    sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
      ( λ n → mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)) ＝
    zero-Commutative-Ring commutative-ring-ℂ₀)
  where

  element-leading-ℂ : ℂ lzero
  element-leading-ℂ = mul-ℂ (complex-ℤ (c D)) x

  relation-coefficient-leading-ℂ : ℕ → ℤ
  relation-coefficient-leading-ℂ zero-ℕ = zero-ℤ
  relation-coefficient-leading-ℂ (succ-ℕ n) =
    neg-ℤ
      ( mul-ℤ
        ( c n)
        ( power-Commutative-Ring ℤ-Commutative-Ring
          ( truncated-diff-ℕ D (succ-ℕ n))
          ( c D)))

  private
    A : ℂ lzero
    A = complex-ℤ (c D)

    z : ℂ lzero
    z = element-leading-ℂ

    T : ℕ → ℂ lzero
    T n =
      mul-ℂ
        ( complex-ℤ (c n))
        ( mul-ℂ
          ( power-ℂ₀ (truncated-diff-ℕ D (succ-ℕ n)) A)
          ( power-ℂ₀ (succ-ℕ n) z))

  abstract
    ev-relation-coefficient-leading-ℂ :
      ev-power-basis-ℂ z D relation-coefficient-leading-ℂ ＝
      neg-Commutative-Ring commutative-ring-ℂ₀
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
    ev-relation-coefficient-leading-ℂ =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D _) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ z)) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))
        ( ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
            ( λ n →
              ( ap
                ( λ t → mul-ℂ t (power-ℂ₀ (succ-ℕ n) z))
                ( ( neg-complex-ℤ _) ∙
                  ( ap
                    ( neg-Commutative-Ring commutative-ring-ℂ₀)
                    ( ( mul-complex-ℤ _ _) ∙
                      ( ap
                        ( mul-ℂ (complex-ℤ (c n)))
                        ( power-complex-ℤ
                          ( truncated-diff-ℕ D (succ-ℕ n))
                          ( c D))))))) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ _) ∙
              ( ap
                ( neg-Commutative-Ring commutative-ring-ℂ₀)
                ( associative-mul-Commutative-Ring commutative-ring-ℂ₀
                  _ _ _)))) ∙
          ( neg-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

    pointwise-leading-ℂ :
      (n : ℕ) → leq-ℕ (succ-ℕ n) D →
      mul-ℂ
        ( mul-ℂ (power-ℂ₀ D A) x)
        ( mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)) ＝
      T n
    pointwise-leading-ℂ n K =
      ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
        ( power-ℂ₀ D A)
        ( x)
        ( complex-ℤ (c n))
        ( power-ℂ₀ n x)) ∙
      ( ap-mul-ℂ
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( power-ℂ₀ D A)
          ( complex-ℤ (c n)))
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( x)
          ( power-ℂ₀ n x))) ∙
      ( associative-mul-Commutative-Ring commutative-ring-ℂ₀
        ( complex-ℤ (c n))
        ( power-ℂ₀ D A)
        ( mul-ℂ (power-ℂ₀ n x) x)) ∙
      ( ap
        ( mul-ℂ (complex-ℤ (c n)))
        ( inv
          ( ( ap
              ( mul-ℂ (power-ℂ₀ (truncated-diff-ℕ D (succ-ℕ n)) A))
              ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                ( succ-ℕ n)
                ( A)
                ( x))) ∙
            ( inv (associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _)) ∙
            ( ap
              ( λ t → mul-ℂ t (power-ℂ₀ (succ-ℕ n) x))
              ( ( inv
                  ( distributive-power-add-Commutative-Ring commutative-ring-ℂ₀
                    ( truncated-diff-ℕ D (succ-ℕ n))
                    ( succ-ℕ n))) ∙
                ( ap
                  ( λ m → power-ℂ₀ m A)
                  ( add-truncated-diff-ℕ D (succ-ℕ n) K)))) ∙
            ( ap
              ( mul-ℂ (power-ℂ₀ D A))
              ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n x)))))

    top-leading-ℂ :
      mul-ℂ
        ( mul-ℂ (power-ℂ₀ D A) x)
        ( mul-ℂ A (power-ℂ₀ D x)) ＝
      power-ℂ₀ (succ-ℕ D) z
    top-leading-ℂ =
      ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
        ( power-ℂ₀ D A)
        ( x)
        ( A)
        ( power-ℂ₀ D x)) ∙
      ( ap
        ( mul-ℂ (mul-ℂ (power-ℂ₀ D A) A))
        ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀
          ( x)
          ( power-ℂ₀ D x))) ∙
      ( inv
        ( ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ D)
            ( A)
            ( x)) ∙
          ( ap-mul-ℂ
            ( power-succ-Commutative-Ring commutative-ring-ℂ₀ D A)
            ( power-succ-Commutative-Ring commutative-ring-ℂ₀ D x))))

    sum-top-leading-ℂ :
      add-Commutative-Ring commutative-ring-ℂ₀
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
        ( power-ℂ₀ (succ-ℕ D) z) ＝
      zero-Commutative-Ring commutative-ring-ℂ₀
    sum-top-leading-ℂ =
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( inv
          ( htpy-bounded-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D
            ( pointwise-leading-ℂ)))
        ( inv top-leading-ℂ)) ∙
      ( inv
        ( left-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( mul-ℂ (power-ℂ₀ D A) x)
          ( λ n → mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)))) ∙
      ( ap (mul-ℂ (mul-ℂ (power-ℂ₀ D A) x)) H0) ∙
      ( right-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)

    monic-relation-leading-ℂ :
      power-ℂ₀ (succ-ℕ D) z ＝
      ev-power-basis-ℂ z D relation-coefficient-leading-ℂ
    monic-relation-leading-ℂ =
      ( unique-right-neg-Ab (ab-Commutative-Ring commutative-ring-ℂ₀)
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ D T)
        ( power-ℂ₀ (succ-ℕ D) z)
        ( sum-top-leading-ℂ)) ∙
      ( inv ev-relation-coefficient-leading-ℂ)
```

## 一つの根の座標系

```agda
module _
  (x : ℂ lzero) (D : ℕ) (c : ℕ → ℤ)
  (H0 :
    sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
      ( λ n → mul-ℂ (complex-ℤ (c n)) (power-ℂ₀ n x)) ＝
    zero-Commutative-Ring commutative-ring-ℂ₀)
  where

  private
    z : ℂ lzero
    z = element-leading-ℂ x D c H0

    r : ℕ → ℤ
    r = relation-coefficient-leading-ℂ x D c H0

    H : power-ℂ₀ (succ-ℕ D) z ＝ ev-power-basis-ℂ z D r
    H = monic-relation-leading-ℂ x D c H0

  single-coordinate-system-leading-ℂ :
    (a : ℤ) → c D ＝ a → ¬ (a ＝ zero-ℤ) → coordinate-system-ℂ 1 (λ _ → x)
  single-coordinate-system-leading-ℂ (inr (inr k)) p nz =
    single-coordinate-system-ℂ z D r H x (succ-ℕ k) (leq-zero-ℕ k)
      ( reduce-power-ℂ z D r H 1)
      ( ( ap (λ t → mul-ℂ (complex-ℤ t) x) (inv p)) ∙
        ( ev-reduce-power-ℂ z D r H 1))
  single-coordinate-system-leading-ℂ (inr (inl star)) p nz = ex-falso (nz refl)
  single-coordinate-system-leading-ℂ (inl k) p nz =
    single-coordinate-system-ℂ z D r H x (succ-ℕ k) (leq-zero-ℕ k)
      ( λ n → neg-ℤ (reduce-power-ℂ z D r H 1 n))
      ( inv
        ( ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
            ( λ n →
              ( ap (λ t → mul-ℂ t (power-ℂ₀ n z)) (neg-complex-ℤ _)) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ _))) ∙
          ( neg-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) _) ∙
          ( ap
            ( neg-Commutative-Ring commutative-ring-ℂ₀)
            ( ( inv (ev-reduce-power-ℂ z D r H 1)) ∙
              ( ap (λ t → mul-ℂ (complex-ℤ t) x) p) ∙
              ( ap (λ t → mul-ℂ t x) (neg-complex-ℤ (inr (inr k)))) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ x))) ∙
          ( neg-neg-Commutative-Ring commutative-ring-ℂ₀ _)))
```

```agda
abstract
  sum-root-integer-polynomial-ℂ :
    (f : integer-polynomial 1) (x : ℂ lzero) (D : ℕ) →
    ( (n : ℕ) → leq-ℕ (succ-ℕ D) n →
      coefficient-leading f n ＝ zero-ℤ) →
    is-root-integer-polynomial-ℂ f x →
    sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
      ( λ n → mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n x)) ＝
    zero-Commutative-Ring commutative-ring-ℂ₀
  sum-root-integer-polynomial-ℂ f x D HD root =
    ( inv
      ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
        ( succ-ℕ D)
        ( λ n →
          mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n x)))) ∙
    ( inv (ev-integer-polynomial-degree-bound-ℂ f x (succ-ℕ D) HD)) ∙
    ( root)

single-coordinate-system-root-ℂ :
  (x : ℂ lzero) (f : integer-polynomial 1) →
  is-nonzero-integer-polynomial-one-variable f →
  is-root-integer-polynomial-ℂ f x →
  coordinate-system-ℂ 1 (λ _ → x)
single-coordinate-system-root-ℂ x f nz root =
  single-coordinate-system-leading-ℂ x D (coefficient-leading f)
    ( sum-root-integer-polynomial-ℂ f x D (pr2 (pr2 L)) root)
    ( coefficient-leading f D)
    ( refl)
    ( pr1 (pr2 L))
  where
  L : leading-index-integer-polynomial-type f
  L = leading-index-integer-polynomial f nz

  D : ℕ
  D = pr1 L
```

## 参考文献

- agda-unimath, *Polynomials in commutative semirings / rings*（ソース `commutative-algebra/polynomials-commutative-semirings.lagda.md`，
  `polynomials-commutative-rings.lagda.md`）— 多項式が「次数の上界が存在する（∃）形式的冪級数」であること
  （`is-polynomial-formal-power-series-polynomial-Commutative-Ring`）と `eq-polynomial-Commutative-Ring`．
  `leading-index-integer-polynomial`，`is-zero-all-coefficients-integer-polynomial` に使用．
- `GelfondSchneider.Transcendence.Complex.Evaluation` の `ev-integer-polynomial-degree-bound-ℂ`（このプロジェクト）．
- 主係数を掛けて代数的整数にする構成（$a x$ はモニックな整数係数多項式の根）は，このプロジェクトでの構成（STRUCTURE.md §4.1）．
  式の導出は自前の計算で，特定の文献には依っていない．
