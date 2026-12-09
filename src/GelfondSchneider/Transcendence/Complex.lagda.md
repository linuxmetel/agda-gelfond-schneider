# 複素数の超越性：素朴な定義との同値，実数との関係

複素数の超越性の定義が意図どおりであることを，次の三つで確かめる．

- 一般の定義に $\mathbb{C}$ を入れたものと，素朴な定義の同値（`is-transcendental-iff-naive-ℂ`）．
- Heyting field のアパートネスと unimath の $\mathbb{C}$ のアパートネスの同値（`apart-heyting-field-iff-apart-ℂ`．
  unimath の `field-of-complex-numbers` で ℂ が Heyting field であることを示している部分を使う）．
- $\mathbb{R} \hookrightarrow \mathbb{C}$ で超越性が変わらないこと（`is-transcendental-real-iff-complex`）．

補助モジュール：
- `GelfondSchneider.Transcendence.Complex.FiniteSequences`：有限列を自然数上の列に延ばす．
- `GelfondSchneider.Transcendence.Complex.Evaluation`：次数の上界があるときの，一変数整数係数多項式の ℂ での値．

```agda
module GelfondSchneider.Transcendence.Complex where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation
open import foundation.function-extensionality
open import foundation.propositional-truncations
open import foundation.existential-quantification
open import foundation.logical-equivalences
open import foundation.functoriality-disjunction
open import foundation.propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.field-of-real-numbers
open import real-numbers.apartness-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.field-of-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.multiplicative-inverses-nonzero-complex-numbers
open import complex-numbers.raising-universe-levels-complex-numbers
open import complex-numbers.similarity-complex-numbers
open import complex-numbers.nonzero-complex-numbers
open import complex-numbers.addition-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Polynomials.DecidableEquality
open import GelfondSchneider.Transcendence.Homomorphisms
open import GelfondSchneider.Transcendence.Complex.FiniteSequences
open import GelfondSchneider.Transcendence.Complex.Evaluation
```

</details>

## ℂ の Heyting field としての零

```agda
eq-zero-heyting-field-ℂ : zero-Heyting-Field (heyting-field-ℂ lzero) ＝ zero-ℂ
eq-zero-heyting-field-ℂ = eq-sim-ℂ (sim-raise-ℂ' lzero zero-ℂ)
```

## 素朴な定義との同値

素朴な定義は，多項式を係数の有限列 $c_0, \ldots, c_d$ で与え，$\sum_k c_k z^k$ を直接計算する．
`Transcendence.Definitions` の多項式の型や値の写像を**使わずに**書く．
これが同値であることが，定義が意図どおりであることの確認になる（STRUCTURE.md §2）．

```agda
naive-ev-ℂ : (d : ℕ) → (Fin (succ-ℕ d) → ℤ) → ℂ lzero → ℂ lzero
naive-ev-ℂ d c z =
  sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ d)
    ( λ k →
      mul-ℂ
        ( complex-ℝ (real-ℤ (c k)))
        ( power-Commutative-Ring commutative-ring-ℂ₀ (nat-Fin (succ-ℕ d) k) z))

is-naively-transcendental-ℂ : ℂ lzero → UU (lsuc lzero)
is-naively-transcendental-ℂ z =
  (d : ℕ) (c : Fin (succ-ℕ d) → ℤ) →
  ¬ ((k : Fin (succ-ℕ d)) → c k ＝ zero-ℤ) →
  ¬ (naive-ev-ℂ d c z ＝ zero-ℂ)
```

係数の有限列 $c_0, \ldots, c_d$ から，係数の列を $c$ の延長とし，次数の上界を $d+1$ とする多項式を作る．

```agda
polynomial-fin-sequence-ℤ :
  (d : ℕ) → (Fin (succ-ℕ d) → ℤ) → integer-polynomial 1
polynomial-fin-sequence-ℤ d c =
  ( formal-power-series-coefficients-Commutative-Semiring
    ( extend-fin-sequence zero-ℤ (succ-ℕ d) c) ,
    intro-exists (succ-ℕ d) (extend-fin-sequence-leq-ℕ zero-ℤ (succ-ℕ d) c))

compute-ev-polynomial-fin-sequence-ℤ :
  (d : ℕ) (c : Fin (succ-ℕ d) → ℤ) (z : ℂ lzero) →
  ev-integer-polynomial-Heyting-Field (heyting-field-ℂ lzero) 1 (λ _ → z)
    ( polynomial-fin-sequence-ℤ d c) ＝
  naive-ev-ℂ d c z
compute-ev-polynomial-fin-sequence-ℤ d c z =
  ( ev-integer-polynomial-degree-bound-ℂ
    ( polynomial-fin-sequence-ℤ d c)
    ( z)
    ( succ-ℕ d)
    ( extend-fin-sequence-leq-ℕ zero-ℤ (succ-ℕ d) c)) ∙
  ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ d)
    ( λ k →
      ap
        ( λ a →
          mul-ℂ
            ( complex-ℝ (real-ℤ a))
            ( power-Commutative-Ring commutative-ring-ℂ₀
              ( nat-Fin (succ-ℕ d) k)
              ( z)))
        ( compute-extend-fin-sequence zero-ℤ (succ-ℕ d) c k)))
```

逆向きには，次数の上界 $M$ を持つ多項式 $f$ の係数 $c_k = f_k$（$k \le M$）を取る．
これらがすべて $0$ なら $f = 0$ である．

```agda
module _
  (f : integer-polynomial 1) (M : ℕ)
  (H :
    (n : ℕ) → leq-ℕ M n →
    coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring f n ＝ zero-ℤ)
  where

  coefficient-fin-sequence-integer-polynomial : Fin (succ-ℕ M) → ℤ
  coefficient-fin-sequence-integer-polynomial k =
    coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring f
      ( nat-Fin (succ-ℕ M) k)

  is-zero-is-zero-coefficient-fin-sequence-integer-polynomial :
    ( (k : Fin (succ-ℕ M)) →
      coefficient-fin-sequence-integer-polynomial k ＝ zero-ℤ) →
    f ＝ zero-integer-polynomial 1
  is-zero-is-zero-coefficient-fin-sequence-integer-polynomial K =
    eq-polynomial-Commutative-Ring ℤ-Commutative-Ring
      ( ap formal-power-series-coefficients-Commutative-Semiring (eq-htpy h))
    where
    h :
      (n : ℕ) →
      coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring f n ＝ zero-ℤ
    h n with decide-le-leq-ℕ n M
    ... | inl n<M =
      let (k , q) = fin-le-ℕ (succ-ℕ M) n (preserves-le-succ-ℕ n M n<M)
      in
        ( inv
          ( ap
            ( coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring f)
            ( q))) ∙
        ( K k)
    ... | inr M≤n = H n M≤n

  compute-ev-coefficient-fin-sequence-integer-polynomial :
    (z : ℂ lzero) →
    ev-integer-polynomial-Heyting-Field (heyting-field-ℂ lzero) 1 (λ _ → z) f ＝
    naive-ev-ℂ M coefficient-fin-sequence-integer-polynomial z
  compute-ev-coefficient-fin-sequence-integer-polynomial z =
    ev-integer-polynomial-degree-bound-ℂ f z (succ-ℕ M)
      ( λ n K → H n (transitive-leq-ℕ M (succ-ℕ M) n K (succ-leq-ℕ M)))
```

```agda
is-transcendental-iff-naive-ℂ :
  (z : ℂ lzero) → is-transcendental-ℂ z ↔ is-naively-transcendental-ℂ z
pr1 (is-transcendental-iff-naive-ℂ z) T d c nz e =
  nz
    ( λ k →
      ( inv (compute-extend-fin-sequence zero-ℤ (succ-ℕ d) c k)) ∙
      ( ap
        ( λ q →
          coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring q
            ( nat-Fin (succ-ℕ d) k))
        ( T ( polynomial-fin-sequence-ℤ d c)
            ( ( compute-ev-polynomial-fin-sequence-ℤ d c z) ∙
              ( e ∙ inv eq-zero-heyting-field-ℂ)))))
pr2 (is-transcendental-iff-naive-ℂ z) N f e
  with has-decidable-equality-integer-polynomial 1 f (zero-integer-polynomial 1)
... | inl p = p
... | inr np =
  ex-falso
    ( apply-universal-property-trunc-Prop
      ( is-polynomial-formal-power-series-polynomial-Commutative-Ring
        ( ℤ-Commutative-Ring)
        ( f))
      ( empty-Prop)
      ( λ (M , H) →
        N M
          ( coefficient-fin-sequence-integer-polynomial f M H)
          ( λ K →
            np
              ( is-zero-is-zero-coefficient-fin-sequence-integer-polynomial
                f M H K))
          ( ( inv
              ( compute-ev-coefficient-fin-sequence-integer-polynomial
                f M H z)) ∙
            ( e ∙ eq-zero-heyting-field-ℂ))))
```

## アパートネスが一致すること

肯定形（強い代数的独立）は Heyting field のアパートネス（差が可逆であること）で定義している．
これが unimath の ℂ のアパートネス（実部か虚部が離れていること）と一致することを確かめる．

Heyting field のアパートネスは「$z - w$ が可逆」であり，unimath ではこれが「$z - w$ が $0$ から離れている」と同値である
（`is-invertible-iff-is-nonzero-ℂ`）．$z - w$ の実部・虚部はそれぞれ実部・虚部の差なので，
実数の `apart-iff-is-nonzero-diff-ℝ` を実部と虚部に当てればよい．

```agda
apart-heyting-field-iff-apart-ℂ :
  (z w : ℂ lzero) →
  apart-Heyting-Field (heyting-field-ℂ lzero) z w ↔
  type-Prop (apart-prop-ℂ z w)
pr1 (apart-heyting-field-iff-apart-ℂ z w) =
  ( map-disjunction
    ( apart-is-nonzero-diff-ℝ (re-ℂ z) (re-ℂ w))
    ( apart-is-nonzero-diff-ℝ (im-ℂ z) (im-ℂ w))) ∘
  ( is-nonzero-is-invertible-ℂ (z +ℂ neg-ℂ w))
pr2 (apart-heyting-field-iff-apart-ℂ z w) =
  ( is-invertible-is-nonzero-ℂ (z +ℂ neg-ℂ w)) ∘
  ( map-disjunction
    ( is-nonzero-diff-is-apart-ℝ (re-ℂ z) (re-ℂ w))
    ( is-nonzero-diff-is-apart-ℝ (im-ℂ z) (im-ℂ w)))
```

## 実数と複素数

$\mathbb{R} \hookrightarrow \mathbb{C}$ で超越性は変わらない．
`Transcendence.Homomorphisms` を `hom-heyting-field-complex-ℝ` に適用すれば出る．

```agda
is-transcendental-real-iff-complex :
  (x : ℝ lzero) →
  is-transcendental-Heyting-Field (heyting-field-ℝ lzero) x ↔
  is-transcendental-ℂ (complex-ℝ x)
is-transcendental-real-iff-complex x =
  preserves-reflects-algebraic-independence-hom-Heyting-Field
    ( heyting-field-ℝ lzero)
    ( heyting-field-ℂ lzero)
    ( hom-heyting-field-complex-ℝ lzero)
    ( 1)
    ( λ _ → x)
```

## 参考文献

- agda-unimath, *The field of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.field-of-complex-numbers.html
  （ソース `complex-numbers/field-of-complex-numbers.lagda.md`）
  — `heyting-field-ℂ`（零は `raise-ℂ l zero-ℂ`）と `hom-heyting-field-complex-ℝ`．
  `eq-zero-heyting-field-ℂ`，`is-transcendental-real-iff-complex` で使用．
- agda-unimath, *Multiplicative inverses of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.multiplicative-inverses-nonzero-complex-numbers.html
  （ソースを読んだ）— `is-nonzero-is-invertible-ℂ`，`is-invertible-is-nonzero-ℂ`（可逆 ⇔ $0$ から離れている）．
  `apart-heyting-field-iff-apart-ℂ` で使用．
- agda-unimath, *Apartness of complex numbers* と *Nonzero complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.apartness-complex-numbers.html，
  https://unimath.github.io/agda-unimath/complex-numbers.nonzero-complex-numbers.html
  （ソースを読んだ）— `apart-prop-ℂ`（実部か虚部が離れている），`is-nonzero-ℂ z = apart-ℂ z zero-ℂ`．
- agda-unimath, *Apartness of real numbers*,
  https://unimath.github.io/agda-unimath/real-numbers.apartness-real-numbers.html
  （ソースを読んだ）— `apart-is-nonzero-diff-ℝ`，`is-nonzero-diff-is-apart-ℝ`．`apart-heyting-field-iff-apart-ℂ` で使用．
- agda-unimath, *Raising universe levels of complex numbers* と *Similarity of complex numbers*
  （ソースを読んだ）— `sim-raise-ℂ'`，`eq-sim-ℂ`．`eq-zero-heyting-field-ℂ` で使用．
- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  （ソースを読んだ）— 多項式は係数の列と（切り詰められた）次数の上界の組．`polynomial-fin-sequence-ℤ` の構成に使用．
- 多項式の等号の判定（`has-decidable-equality-integer-polynomial`）は
  `GelfondSchneider.Polynomials.DecidableEquality` のもの．
  `is-transcendental-iff-naive-ℂ` の逆向きで，零かどうかの場合分けに使う
  （零でないなら次数の上界を取り出して素朴な定義に矛盾させる．結論が `f ＝ 0` なので，場合分けが必要）．
- 二つの定義の同値の議論の組み立ては自前の構成で，特定の文献には依っていない．
