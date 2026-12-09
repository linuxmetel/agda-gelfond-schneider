# 結論（Vandermonde）

## 方針

1. $F_t(0) = \sum p(a,b)(a+b\beta)^t$（$\alpha^0 = \gamma^0 = 1$）．
2. $(a,b) \ne (a',b')$ なら節点は等しくない：$b \ne b'$ なら等しいと $\beta = (a'-a)/(b-b') \in \mathbb{Q}$，
   $b = b'$ なら $a \ne a'$．よって $\neg\neg$（節点が離れている）（tight なアパートネス）．
   （`GelfondSchneider.Gelfond.Conclusion.Nodes`）
3. 目標 $p(a,b) = 0$ は決定可能なので $\neg\neg$ を外せる．$\neg\neg$ の中で有限個の対の離れを集め
   （`GelfondSchneider.Gelfond.Conclusion.DoubleNegation`），
   添字を `product-Fin` で `Fin ((L+1)(L+1))` に並べ替えて Vandermonde（`vandermonde-uniqueness`）を使う．
   $\mathbb{C}$ で $p(a,b) = 0$ なら $\mathbb{Z}$ でも $0$．

```agda
module GelfondSchneider.Gelfond.Conclusion where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.transport-along-identifications
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.equivalences
open import foundation.injective-maps
open import foundation.negation
open import foundation.double-negation
open import foundation.decidable-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.equality-integers
open import elementary-number-theory.rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.cartesian-product-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.Reindexing
open import GelfondSchneider.Combinatorics.Vandermonde
open import GelfondSchneider.Transcendence.Complex
open import GelfondSchneider.Gelfond.Conclusion.Nodes
open import GelfondSchneider.Gelfond.Conclusion.DoubleNegation
```

</details>

## 添字の並べ替えと冪和

```agda
module _
  (L : ℕ) (p : coefficient-auxiliary L) (α β γ : ℂ lzero)
  (H : (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q)))
  (V :
    (t : ℕ) → le-ℕ t (number-of-unknowns-auxiliary L) →
    auxiliary-value-ℂ L p α β γ t 0 ＝ zero-ℂ)
  where

  private
    F : Heyting-Field (lsuc lzero)
    F = heyting-field-ℂ lzero

    R : Commutative-Ring (lsuc lzero)
    R = commutative-ring-ℂ₀

    m : ℕ
    m = succ-ℕ L

    N : ℕ
    N = m *ℕ m

    e : (Fin m × Fin m) ≃ Fin N
    e = product-Fin m m

    index : Fin N → Fin m × Fin m
    index = map-inv-equiv e

    c : Fin N → ℂ lzero
    c k = complex-ℤ (p (pr1 (index k)) (pr2 (index k)))

    w : Fin N → ℂ lzero
    w k = node-auxiliary-ℂ L β (pr1 (index k)) (pr2 (index k))

    eq-N : number-of-unknowns-auxiliary L ＝ N
    eq-N = ap (_*ℕ m) (left-unit-law-mul-ℕ m)

    eq-term :
      (t : ℕ) (a b : Fin m) →
      term-auxiliary-ℂ L p α β γ t 0 a b ＝
      mul-ℂ (complex-ℤ (p a b)) (power-ℂ₀ t (node-auxiliary-ℂ L β a b))
    eq-term t a b =
      ap
        ( mul-ℂ (complex-ℤ (p a b)))
        ( ( ap
            ( mul-ℂ (power-ℂ₀ t (node-auxiliary-ℂ L β a b)))
            ( ( ap-mul-Commutative-Ring R
                ( ap
                  ( λ n → power-ℂ₀ n α)
                  ( right-zero-law-mul-ℕ (nat-Fin m a)))
                ( ap
                  ( λ n → power-ℂ₀ n γ)
                  ( right-zero-law-mul-ℕ (nat-Fin m b)))) ∙
              ( left-unit-law-mul-Commutative-Ring R _))) ∙
          ( right-unit-law-mul-Commutative-Ring R _))

    eq-power-sum :
      (t : ℕ) →
      sum-fin-sequence-type-Commutative-Ring R N
        ( λ k → mul-ℂ (c k) (power-ℂ₀ t (w k))) ＝
      auxiliary-value-ℂ L p α β γ t 0
    eq-power-sum t =
      ( fubini-sum-fin-sequence-type-Commutative-Ring' R m m
        ( λ a b →
          mul-ℂ (complex-ℤ (p a b)) (power-ℂ₀ t (node-auxiliary-ℂ L β a b)))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring R m
        ( λ a →
          htpy-sum-fin-sequence-type-Commutative-Ring R m
            ( λ b → inv (eq-term t a b))))

    hyp-vandermonde :
      (t : Fin N) →
      sum-fin-sequence-type-Commutative-Ring R N
        ( λ k → mul-ℂ (c k) (power-ℂ₀ (nat-Fin N t) (w k))) ＝
      zero-Heyting-Field F
    hyp-vandermonde t =
      ( eq-power-sum (nat-Fin N t)) ∙
      ( ( V
          ( nat-Fin N t)
          ( tr (le-ℕ (nat-Fin N t)) (inv eq-N) (strict-upper-bound-nat-Fin N t))) ∙
        ( inv eq-zero-heyting-field-ℂ))
```

## 節点が離れていること（二重否定の中で）

```agda
    all-apart : UU (lsuc lzero)
    all-apart =
      (i j : Fin N) → ¬ (i ＝ j) → apart-Heyting-Field F (w i) (w j)

    double-negation-apart :
      (i j : Fin N) → ¬ (i ＝ j) → ¬¬ (apart-Heyting-Field F (w i) (w j))
    double-negation-apart i j n =
      map-double-negation
        ( pr2 (apart-heyting-field-iff-apart-ℂ (w i) (w j)))
        ( λ na →
          neq-node-auxiliary-ℂ β H L _ _ _ _
            ( λ q → n (is-injective-map-inv-equiv e q))
            ( is-tight-apartness-relation-ℂ lzero (w i) (w j) na))

    double-negation-all-apart : ¬¬ all-apart
    double-negation-all-apart =
      double-negation-Π-Fin N
        ( λ i →
          double-negation-Π-Fin N
            ( λ j → double-negation-implication (double-negation-apart i j)))
```

## 結論

```agda
    is-zero-coefficient-all-apart :
      all-apart → (a b : Fin m) → p a b ＝ zero-ℤ
    is-zero-coefficient-all-apart A a b =
      is-zero-is-zero-complex-ℤ (p a b)
        ( ( ap
            ( λ x → complex-ℤ (p (pr1 x) (pr2 x)))
            ( inv (is-retraction-map-inv-equiv e (a , b)))) ∙
          ( vandermonde-uniqueness F N w c A hyp-vandermonde
            ( map-equiv e (a , b))))

  is-zero-coefficient-conclusion-vandermonde :
    (a b : Fin (succ-ℕ L)) → p a b ＝ zero-ℤ
  is-zero-coefficient-conclusion-vandermonde a b =
    double-negation-elim-is-decidable
      ( has-decidable-equality-ℤ (p a b) zero-ℤ)
      ( map-double-negation
        ( λ A → is-zero-coefficient-all-apart A a b)
        ( double-negation-all-apart))

```

$\beta$ が有理数でなく，$t < (L+1)^2$ のすべてで $F_t(0) = \sum p(a,b)(a+b\beta)^t = 0$ なら $p = 0$．

節点 $a + b\beta$ が互いに離れていることは $\neg\neg$ でしか言えない（$\neg(z = 0) \Rightarrow \neg\neg(z \mathrel{\#} 0)$）が，
$p(a,b) = 0$ は決定可能なので，$\neg\neg$ の中で Vandermonde 型の一意性を使ってよい．

```agda
opaque
  conclusion-vandermonde :
    (L : ℕ) (p : coefficient-auxiliary L) (α β γ : ℂ lzero) →
    ((q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q))) →
    ( (t : ℕ) → le-ℕ t (number-of-unknowns-auxiliary L) →
      auxiliary-value-ℂ L p α β γ t 0 ＝ zero-ℂ) →
    (a b : Fin (succ-ℕ L)) → p a b ＝ zero-ℤ
  conclusion-vandermonde L p α β γ H V =
    is-zero-coefficient-conclusion-vandermonde L p α β γ H V
```

## 参考文献

- K. Soundararajan, Math 249A notes, http://math.stanford.edu/~ksound/TransNotes.pdf, p. 10 — Vandermonde（未確認）．
- 証明の組み立て（$\neg\neg$ の中で Vandermonde を使い，決定可能性で $\neg\neg$ を外す）は自前の構成で，特定の文献には依っていない．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `complex-numbers/apartness-complex-numbers`（`is-tight-apartness-relation-ℂ`：離れていなければ等しい），
  `complex-numbers/field-of-complex-numbers`（`heyting-field-ℂ`），
  `foundation/decidable-types`（`double-negation-elim-is-decidable`），
  `foundation/double-negation`（`map-double-negation`）．
- このプロジェクトの補題：`vandermonde-uniqueness`（`Combinatorics/Vandermonde`），`apart-heyting-field-iff-apart-ℂ` と
  `eq-zero-heyting-field-ℂ`（`Transcendence/Complex`），`fubini-sum-fin-sequence-type-Commutative-Ring'`（`Sums/Reindexing`）．
