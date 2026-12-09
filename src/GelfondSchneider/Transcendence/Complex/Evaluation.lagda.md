# 一変数の整数係数多項式の複素数での値

$\mathbb{Z} \to \mathbb{C}$ の始準同型が `complex-ℝ ∘ real-ℤ` に一致すること，
次数の上界 $N$ を持つ $f \in \mathbb{Z}[x]$ の値が $\sum_{k<N} f_k z^k$（素朴な形）であることを示す．

```agda
module GelfondSchneider.Transcendence.Complex.Evaluation where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.ring-of-rational-numbers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings
open import commutative-algebra.polynomials-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.MapCoefficients
open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
```

</details>

## 整数の像

```agda
hom-ring-complex-ℤ :
  hom-Ring ℤ-Ring (ring-Commutative-Ring commutative-ring-ℂ₀)
hom-ring-complex-ℤ =
  comp-hom-Ring ℤ-Ring
    ( ring-Commutative-Ring (commutative-ring-ℝ lzero))
    ( ring-Commutative-Ring commutative-ring-ℂ₀)
    ( hom-ring-complex-ℝ lzero)
    ( comp-hom-Ring ℤ-Ring ring-ℚ
      ( ring-Commutative-Ring (commutative-ring-ℝ lzero))
      ( hom-ring-real-ℚ)
      ( hom-ring-rational-ℤ))

compute-map-initial-hom-ring-ℂ :
  (k : ℤ) →
  map-initial-hom-Ring (ring-Commutative-Ring commutative-ring-ℂ₀) k ＝
  complex-ℝ (real-ℤ k)
compute-map-initial-hom-ring-ℂ =
  htpy-initial-hom-Ring
    ( ring-Commutative-Ring commutative-ring-ℂ₀)
    ( hom-ring-complex-ℤ)
```

## 次数の上界があるときの値

```agda
ev-integer-polynomial-degree-bound-ℂ :
  (p : integer-polynomial 1) (z : ℂ lzero) (N : ℕ) →
  ( (n : ℕ) → leq-ℕ N n →
    coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring p n ＝ zero-ℤ) →
  ev-integer-polynomial-Heyting-Field (heyting-field-ℂ lzero) 1 (λ _ → z) p ＝
  sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ N
    ( λ k →
      mul-ℂ
        ( complex-ℝ
          ( real-ℤ
            ( coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring p
              ( nat-Fin N k))))
        ( power-Commutative-Ring commutative-ring-ℂ₀ (nat-Fin N k) z))
ev-integer-polynomial-degree-bound-ℂ p z N H =
  ( eq-ev-polynomial-degree-bound-Commutative-Semiring
    ( map-polynomial-Commutative-Ring
      ( ℤ-Commutative-Ring)
      ( commutative-ring-ℂ₀)
      ( map-initial-hom-Ring (ring-Commutative-Ring commutative-ring-ℂ₀))
      ( ev-zero-integer-polynomial commutative-ring-ℂ₀ 0 (λ ()))
      ( p))
    ( z)
    ( N)
    ( λ n K →
      ( ap (map-initial-hom-Ring (ring-Commutative-Ring commutative-ring-ℂ₀))
        ( H n K)) ∙
      ( ev-zero-integer-polynomial commutative-ring-ℂ₀ 0 (λ ())))) ∙
  ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ N
    ( λ k →
      ap
        ( λ w →
          mul-ℂ w (power-Commutative-Ring commutative-ring-ℂ₀ (nat-Fin N k) z))
        ( compute-map-initial-hom-ring-ℂ
          ( coefficient-polynomial-Commutative-Ring ℤ-Commutative-Ring p
            ( nat-Fin N k)))))
```

## 参考文献

- agda-unimath, *The ring of integers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.ring-of-integers.html
  （ソースを読んだ）— `htpy-initial-hom-Ring`（$\mathbb{Z}$ からの環準同型は始準同型 `initial-hom-Ring` に一致する）．
  `compute-map-initial-hom-ring-ℂ` で使用．
- agda-unimath, *The ring of rational numbers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.ring-of-rational-numbers.html
  （ソースを読んだ）— `hom-ring-rational-ℤ`．
- agda-unimath, *The large ring of real numbers*,
  https://unimath.github.io/agda-unimath/real-numbers.large-ring-of-real-numbers.html
  （ソースを読んだ）— `hom-ring-real-ℚ`．
- agda-unimath, *The large ring of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.large-ring-of-complex-numbers.html
  （ソースを読んだ）— `hom-ring-complex-ℝ`．これら三つを合成して `hom-ring-complex-ℤ` を作った．
- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  （ソースを読んだ）— `eq-ev-polynomial-degree-bound-Commutative-Semiring`（次数の上界 $N$ があれば値は $\sum_{k<N} a_k x^k$）．
  `ev-integer-polynomial-degree-bound-ℂ` で使用．
- 補題の組み立ては自前の構成で，特定の文献には依っていない．
