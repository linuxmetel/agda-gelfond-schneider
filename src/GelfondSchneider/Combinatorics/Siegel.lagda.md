# Siegel の補題

整数係数の連立一次方程式が，未知数が方程式より多いとき，小さい整数解をもつこと．
鳩の巣原理の形で述べる．

> $a_{ij} \in \mathbb{Z}$（$i < M$, $j < N$）は $\lvert a_{ij}\rvert \leq A$ を満たすとする．
> $B \in \mathbb{N}$ が $(NAB + 1)^M < (B + 1)^N$ を満たすなら，
> ある $x \in \mathbb{Z}^N$ があって，
> - ある $j$ で $x_j \neq 0$
> - すべての $j$ で $\lvert x_j\rvert \leq B$
> - すべての $i$ で $\sum_j a_{ij} x_j = 0$
>
> となる．

**証明の概略：** $\{0, \ldots, B\}^N$ の $(B+1)^N$ 個の点を写像 $x \mapsto (\sum_j a_{ij} x_j)_i$ で写す．
各成分は長さ $NAB$ の区間に入るので，値は高々 $(NAB+1)^M$ 通りしかない．
鳩の巣原理（unimath の `univalent-combinatorics.pigeonhole-principle`）により同じ値をとる二点があり，その差が求める解になる．

$\mathbb{Q}$ 上の基底で展開すれば，数体上の方程式もこの形に帰着できる（`GelfondSchneider.Gelfond.Siegel` では座標系の上の整数方程式として使う）．

## 証明の流れ

1. 点 `x : Fin N → Fin (B + 1)` の座標を `y_j = nat-Fin (x j) ∈ {0, …, B}`，`d_j = B - y_j` とする．
2. 各 `i` について自然数
   `value-siegel x i = Σ_j term-siegel (a i j) y_j d_j`
   を考える（`Siegel/Lemmas` 参照）．各項は `|a_ij| B ≤ A B` 以下なので，`value-siegel x i ≤ N A B`．
   また整数としては `value-siegel x i = Σ_j a_ij y_j + C_i`（`C_i` は `x` によらない）．
3. `x ↦ (value-siegel x i)_i` を `Fin N → Fin (B+1)` から `Fin M → Fin (NAB+1)` への写像とみなす．
   要素数はそれぞれ `(B+1)^N` と `(NAB+1)^M` なので，仮定と鳩の巣原理
   （`repetition-of-values-le-count`）から，同じ値をとる相異なる二点 `x₁ ≠ x₂` が得られる．
4. `z_j = y₁_j - y₂_j` が解：`Σ_j a_ij z_j = 0`，`|z_j| ≤ B`，`x₁ ≠ x₂` からある `j` で `z_j ≠ 0`．

```agda
module GelfondSchneider.Combinatorics.Siegel where
```

<details><summary>Imports</summary>

```agda
open import GelfondSchneider.Combinatorics.Siegel.Lemmas

open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.transport-along-identifications
open import foundation.function-extensionality
open import foundation.negated-equality
open import foundation.pairs-of-distinct-elements
open import foundation.repetitions-of-values

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.difference-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.well-ordering-principle-standard-finite-types

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.equality-standard-finite-types
open import univalent-combinatorics.classical-finite-types
open import univalent-combinatorics.counting
open import univalent-combinatorics.pigeonhole-principle
```

</details>

## 構成

```agda
sum-ℤ : (n : ℕ) → (Fin n → ℤ) → ℤ
sum-ℤ = sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring

module _
  (M N A B : ℕ) (a : Fin M → Fin N → ℤ)
  (H : (i : Fin M) (j : Fin N) → leq-ℕ (abs-ℤ (a i j)) A)
  where

  bound-siegel : ℕ
  bound-siegel = N *ℕ A *ℕ B

  point-siegel : UU lzero
  point-siegel = Fin N → Fin (succ-ℕ B)

  coord-siegel : point-siegel → Fin N → ℕ
  coord-siegel x j = nat-Fin (succ-ℕ B) (x j)

  leq-coord-siegel : (x : point-siegel) (j : Fin N) → coord-siegel x j ≤-ℕ B
  leq-coord-siegel x j = upper-bound-nat-Fin B (x j)

  co-coord-siegel : point-siegel → Fin N → ℕ
  co-coord-siegel x j = diff-leq-ℕ B (coord-siegel x j) (leq-coord-siegel x j)

  eq-co-coord-siegel :
    (x : point-siegel) (j : Fin N) →
    co-coord-siegel x j +ℕ coord-siegel x j ＝ B
  eq-co-coord-siegel x j =
    left-add-diff-leq-ℕ B (coord-siegel x j) (leq-coord-siegel x j)

  value-siegel : point-siegel → Fin M → ℕ
  value-siegel x i =
    sum-fin-sequence-ℕ N
      ( λ j → term-siegel (a i j) (coord-siegel x j) (co-coord-siegel x j))

  leq-value-siegel :
    (x : point-siegel) (i : Fin M) → value-siegel x i ≤-ℕ bound-siegel
  leq-value-siegel x i =
    concatenate-leq-eq-ℕ
      ( value-siegel x i)
      ( leq-sum-fin-sequence-ℕ-bound N
        ( λ j → term-siegel (a i j) (coord-siegel x j) (co-coord-siegel x j))
        ( A *ℕ B)
        ( λ j →
          transitive-leq-ℕ
            ( term-siegel (a i j) (coord-siegel x j) (co-coord-siegel x j))
            ( abs-ℤ (a i j) *ℕ B)
            ( A *ℕ B)
            ( preserves-leq-left-mul-ℕ B (abs-ℤ (a i j)) A (H i j))
            ( leq-term-siegel (a i j)
              ( coord-siegel x j)
              ( co-coord-siegel x j)
              ( B)
              ( eq-co-coord-siegel x j))))
      ( inv (associative-mul-ℕ N A B))

  le-value-siegel :
    (x : point-siegel) (i : Fin M) →
    le-ℕ (value-siegel x i) (succ-ℕ bound-siegel)
  le-value-siegel x i =
    le-succ-leq-ℕ (value-siegel x i) bound-siegel (leq-value-siegel x i)

  map-siegel : point-siegel → (Fin M → Fin (succ-ℕ bound-siegel))
  map-siegel x i =
    standard-classical-Fin
      ( succ-ℕ bound-siegel)
      ( value-siegel x i , le-value-siegel x i)

  eq-value-eq-map-siegel :
    (x x' : point-siegel) → map-siegel x ＝ map-siegel x' →
    (i : Fin M) → value-siegel x i ＝ value-siegel x' i
  eq-value-eq-map-siegel x x' e i =
    ap pr1
      ( ( inv
          ( is-retraction-classical-standard-Fin
            { succ-ℕ bound-siegel}
            ( value-siegel x i , le-value-siegel x i))) ∙
        ( ap (classical-standard-Fin (succ-ℕ bound-siegel)) (ap (λ g → g i) e)) ∙
        ( is-retraction-classical-standard-Fin
          { succ-ℕ bound-siegel}
          ( value-siegel x' i , le-value-siegel x' i)))
```

### 整数としての値

```agda
  linear-form-siegel : point-siegel → Fin M → ℤ
  linear-form-siegel x i =
    sum-ℤ N (λ j → a i j *ℤ int-ℕ (coord-siegel x j))

  constant-siegel : Fin M → ℤ
  constant-siegel i = sum-ℤ N (λ j → int-ℕ (shift-siegel (a i j) B))

  int-value-siegel :
    (x : point-siegel) (i : Fin M) →
    int-ℕ (value-siegel x i) ＝ linear-form-siegel x i +ℤ constant-siegel i
  int-value-siegel x i =
    ( int-sum-fin-sequence-ℕ N _) ∙
    ( htpy-sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring N
      ( λ j →
        int-term-siegel (a i j)
          ( coord-siegel x j)
          ( co-coord-siegel x j)
          ( B)
          ( eq-co-coord-siegel x j))) ∙
    ( inv
      ( interchange-add-sum-fin-sequence-type-Commutative-Ring
        ℤ-Commutative-Ring N _ _))

  eq-linear-form-eq-map-siegel :
    (x x' : point-siegel) → map-siegel x ＝ map-siegel x' →
    (i : Fin M) → linear-form-siegel x i ＝ linear-form-siegel x' i
  eq-linear-form-eq-map-siegel x x' e i =
    is-injective-right-add-ℤ
      ( constant-siegel i)
      ( ( inv (int-value-siegel x i)) ∙
        ( ap int-ℕ (eq-value-eq-map-siegel x x' e i)) ∙
        ( int-value-siegel x' i))
```

### 鳩の巣原理

```agda
  le-number-of-elements-siegel :
    le-ℕ (exp-ℕ (succ-ℕ bound-siegel) M) (exp-ℕ (succ-ℕ B) N) →
    le-ℕ
      ( number-of-elements-count (count-function-Fin M (succ-ℕ bound-siegel)))
      ( number-of-elements-count (count-function-Fin N (succ-ℕ B)))
  le-number-of-elements-siegel K =
    tr
      ( λ u →
        le-ℕ u (number-of-elements-count (count-function-Fin N (succ-ℕ B))))
      ( inv (number-of-elements-count-function-Fin M (succ-ℕ bound-siegel)))
      ( tr
        ( le-ℕ (exp-ℕ (succ-ℕ bound-siegel) M))
        ( inv (number-of-elements-count-function-Fin N (succ-ℕ B)))
        ( K))

  module _
    (K : le-ℕ (exp-ℕ (succ-ℕ bound-siegel) M) (exp-ℕ (succ-ℕ B) N))
    where

    repetition-siegel : repetition-of-values map-siegel
    repetition-siegel =
      repetition-of-values-le-count
        ( count-function-Fin N (succ-ℕ B))
        ( count-function-Fin M (succ-ℕ bound-siegel))
        ( map-siegel)
        ( le-number-of-elements-siegel K)

    first-point-siegel : point-siegel
    first-point-siegel = first-repetition-of-values-le-count
        ( count-function-Fin N (succ-ℕ B))
        ( count-function-Fin M (succ-ℕ bound-siegel))
        ( map-siegel)
        ( le-number-of-elements-siegel K)

    second-point-siegel : point-siegel
    second-point-siegel = second-repetition-of-values-le-count
        ( count-function-Fin N (succ-ℕ B))
        ( count-function-Fin M (succ-ℕ bound-siegel))
        ( map-siegel)
        ( le-number-of-elements-siegel K)

    distinct-points-siegel : first-point-siegel ≠ second-point-siegel
    distinct-points-siegel = distinction-repetition-of-values-le-count
        ( count-function-Fin N (succ-ℕ B))
        ( count-function-Fin M (succ-ℕ bound-siegel))
        ( map-siegel)
        ( le-number-of-elements-siegel K)

    eq-map-points-siegel :
      map-siegel first-point-siegel ＝ map-siegel second-point-siegel
    eq-map-points-siegel =
      is-repetition-of-values-repetition-of-values-le-count
        ( count-function-Fin N (succ-ℕ B))
        ( count-function-Fin M (succ-ℕ bound-siegel))
        ( map-siegel)
        ( le-number-of-elements-siegel K)
```

### 解

```agda
    solution-siegel : Fin N → ℤ
    solution-siegel j =
      int-ℕ (coord-siegel first-point-siegel j) -ℤ
      int-ℕ (coord-siegel second-point-siegel j)

    nonzero-solution-siegel : Σ (Fin N) (λ j → is-nonzero-ℤ (solution-siegel j))
    nonzero-solution-siegel =
      map-Σ-nonzero
        ( exists-not-not-for-all-Fin N
          ( λ j →
            has-decidable-equality-Fin (succ-ℕ B)
              ( first-point-siegel j)
              ( second-point-siegel j))
          ( λ L → distinct-points-siegel (eq-htpy L)))
      where
      map-Σ-nonzero :
        Σ (Fin N) (λ j → first-point-siegel j ≠ second-point-siegel j) →
        Σ (Fin N) (λ j → is-nonzero-ℤ (solution-siegel j))
      map-Σ-nonzero (j , n) =
        ( j ,
          λ z →
          n ( is-injective-nat-Fin (succ-ℕ B)
              ( is-injective-int-ℕ (eq-diff-ℤ z))))

    bounded-solution-siegel :
      (j : Fin N) → leq-ℕ (abs-ℤ (solution-siegel j)) B
    bounded-solution-siegel j =
      leq-le-succ-ℕ (abs-ℤ (solution-siegel j)) B
        ( le-abs-diff-int-ℕ (succ-ℕ B)
          ( coord-siegel first-point-siegel j)
          ( coord-siegel second-point-siegel j)
          ( strict-upper-bound-nat-Fin (succ-ℕ B) (first-point-siegel j))
          ( strict-upper-bound-nat-Fin (succ-ℕ B) (second-point-siegel j)))

    is-solution-siegel :
      (i : Fin M) →
      sum-ℤ N (λ j → a i j *ℤ solution-siegel j) ＝ zero-ℤ
    is-solution-siegel i =
      is-injective-right-add-ℤ
        ( linear-form-siegel second-point-siegel i)
        ( ( interchange-add-sum-fin-sequence-type-Commutative-Ring
            ℤ-Commutative-Ring N _ _) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring N
            ( λ j →
              ( inv
                ( left-distributive-mul-add-ℤ
                  ( a i j)
                  ( solution-siegel j)
                  ( int-ℕ (coord-siegel second-point-siegel j)))) ∙
              ( ap
                ( a i j *ℤ_)
                ( is-section-right-add-neg-ℤ
                  ( int-ℕ (coord-siegel second-point-siegel j))
                  ( int-ℕ (coord-siegel first-point-siegel j)))))) ∙
          ( eq-linear-form-eq-map-siegel
            ( first-point-siegel)
            ( second-point-siegel)
            ( eq-map-points-siegel)
            ( i)))
```

## Siegel の補題

```agda
siegel-lemma :
  (M N A B : ℕ) (a : Fin M → Fin N → ℤ) →
  ((i : Fin M) (j : Fin N) → leq-ℕ (abs-ℤ (a i j)) A) →
  le-ℕ (exp-ℕ (succ-ℕ (N *ℕ A *ℕ B)) M) (exp-ℕ (succ-ℕ B) N) →
  Σ ( Fin N → ℤ)
    ( λ x →
      ( Σ (Fin N) (λ j → is-nonzero-ℤ (x j))) ×
      ( ((j : Fin N) → leq-ℕ (abs-ℤ (x j)) B) ×
        ( (i : Fin M) →
          sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring N
            ( λ j → mul-ℤ (a i j) (x j)) ＝
          zero-ℤ)))
siegel-lemma M N A B a H K =
  ( solution-siegel M N A B a H K ,
    nonzero-solution-siegel M N A B a H K ,
    bounded-solution-siegel M N A B a H K ,
    is-solution-siegel M N A B a H K)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．証明の筋は冒頭の概略
  （$\{0,\dots,B\}^N$ を $(NAB+1)^M$ 個の箱に写して鳩の巣原理を使う）に従った．
  この形と概略は標準的なもの．
- A. Baker, *Transcendental Number Theory*（Cambridge University Press, 1975）, Ch. 2, Lemma 1（未確認：番号は未確認）．
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*（Springer, 2000）, §4（Siegel の補題）（未確認）．
  各成分を非負にするためのずらし（`term-siegel` / `shift-siegel`）は自前の工夫．
- agda-unimath, `univalent-combinatorics.pigeonhole-principle`
  （https://unimath.github.io/agda-unimath/univalent-combinatorics.pigeonhole-principle.html）—
  `repetition-of-values-le-count`（ソースを読んで確認）．鳩の巣原理の段で使用．
- agda-unimath, `elementary-number-theory.well-ordering-principle-standard-finite-types` —
  `exists-not-not-for-all-Fin`（ソースを読んで確認）．非零成分の取り出しで使用．
