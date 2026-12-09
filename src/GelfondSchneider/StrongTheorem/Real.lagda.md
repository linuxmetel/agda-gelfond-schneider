# 主定理（段階 B）のための実数の補題

主定理 `gelfond-schneider-strong`（`StrongTheorem`）で使う，実数についての小さな補題．

- 四つの実数をまとめて上から抑える自然数 $\Lambda$（`exists-leq-real-ℕ-pair-ℝ` を二回使い，大きいほうを取る）．
- $0 < x$ なら $1 \le s x$ となる自然数 $s$（$x$ の下の切断に入る正の有理数 $q$ と，有理数のアルキメデス性）．
- $x \ge 0$ かつ $\neg((Q+1)x < 1)$ なら $0 < x$（実数の位置づけ `is-located-le-ℝ` を $(Q+1)x$ と $0 < 1$ に使う）．

```agda
module GelfondSchneider.StrongTheorem.Real where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.conjunction
open import foundation.disjunction
open import foundation.existential-quantification
open import foundation.empty-types
open import foundation.negation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.strict-inequality-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.archimedean-property-rational-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.negative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.multiplication-positive-and-negative-real-numbers

open import GelfondSchneider.Gelfond.Core.Archimedean
  using (exists-leq-real-ℕ-pair-ℝ)
```

</details>

## 四つの実数を上から抑える自然数

```agda
leq-real-ℕ-left-max-ℕ :
  (x : ℝ lzero) (m n : ℕ) →
  leq-ℝ x (real-ℕ m) → leq-ℝ x (real-ℕ (max-ℕ m n))
leq-real-ℕ-left-max-ℕ x m n x≤m =
  transitive-leq-ℝ x (real-ℕ m) (real-ℕ (max-ℕ m n))
    ( preserves-leq-real-ℕ (left-leq-max-ℕ m n))
    ( x≤m)

leq-real-ℕ-right-max-ℕ :
  (x : ℝ lzero) (m n : ℕ) →
  leq-ℝ x (real-ℕ n) → leq-ℝ x (real-ℕ (max-ℕ m n))
leq-real-ℕ-right-max-ℕ x m n x≤n =
  transitive-leq-ℝ x (real-ℕ n) (real-ℕ (max-ℕ m n))
    ( preserves-leq-real-ℕ (right-leq-max-ℕ m n))
    ( x≤n)

exists-leq-real-ℕ-four-ℝ :
  (x y z w : ℝ lzero) →
  exists ℕ
    ( λ n →
      ( leq-prop-ℝ x (real-ℕ n) ∧ leq-prop-ℝ y (real-ℕ n)) ∧
      ( leq-prop-ℝ z (real-ℕ n) ∧ leq-prop-ℝ w (real-ℕ n)))
exists-leq-real-ℕ-four-ℝ x y z w =
  rec-trunc-Prop
    ( ∃ ℕ
      ( λ n →
        ( leq-prop-ℝ x (real-ℕ n) ∧ leq-prop-ℝ y (real-ℕ n)) ∧
        ( leq-prop-ℝ z (real-ℕ n) ∧ leq-prop-ℝ w (real-ℕ n))))
    ( λ (m , x≤m , y≤m) →
      map-trunc-Prop
        ( λ (n , z≤n , w≤n) →
          ( max-ℕ m n ,
            ( leq-real-ℕ-left-max-ℕ x m n x≤m ,
              leq-real-ℕ-left-max-ℕ y m n y≤m) ,
            ( leq-real-ℕ-right-max-ℕ z m n z≤n ,
              leq-real-ℕ-right-max-ℕ w m n w≤n)))
        ( exists-leq-real-ℕ-pair-ℝ z w))
    ( exists-leq-real-ℕ-pair-ℝ x y)
```

## 正の実数の逆数を抑える自然数

$0 < x$ なら，$x$ の下の切断に正の有理数 $q$ がある．アルキメデス性で $1 < s q$ となる $s$ を取ると
$1 \le s q \le s x$．

```agda
exists-leq-one-mul-real-ℕ-is-positive-ℝ :
  (x : ℝ lzero) → is-positive-ℝ x →
  exists ℕ (λ s → leq-prop-ℝ one-ℝ (mul-ℝ (real-ℕ s) x))
exists-leq-one-mul-real-ℕ-is-positive-ℝ x 0<x =
  map-trunc-Prop
    ( λ ((q , is-pos-q) , q<x) →
      let
        (s , 1<sq) = bound-archimedean-property-ℚ q one-ℚ is-pos-q
      in
        ( s ,
          transitive-leq-ℝ
            ( one-ℝ)
            ( real-ℚ (rational-ℤ (int-ℕ s) *ℚ q))
            ( mul-ℝ (real-ℕ s) x)
            ( transitive-leq-ℝ
              ( real-ℚ (rational-ℤ (int-ℕ s) *ℚ q))
              ( mul-ℝ (real-ℕ s) (real-ℚ q))
              ( mul-ℝ (real-ℕ s) x)
              ( preserves-leq-left-mul-ℝ⁰⁺
                ( nonnegative-real-ℕ s)
                ( leq-le-ℝ (le-real-is-in-lower-cut-ℝ x q<x)))
              ( leq-eq-ℝ (inv (mul-real-ℚ (rational-ℤ (int-ℕ s)) q))))
            ( preserves-leq-real-ℚ (leq-le-ℚ 1<sq))))
    ( exists-ℚ⁺-in-lower-cut-is-positive-ℝ x 0<x)
```

## $(Q+1)x < 1$ でない非負の実数は正

$y = (Q+1)x$ に位置づけ `is-located-le-ℝ` を $0 < 1$ で使う．$y < 1$ は仮定に反する．
$0 < y$ なら `same-sign-is-positive-mul-ℝ` で $x < 0$ か $0 < x$．前者は $x \ge 0$ に反する．

```agda
is-positive-not-le-one-mul-real-succ-ℕ-ℝ :
  (Q : ℕ) (x : ℝ lzero) → is-nonnegative-ℝ x →
  ¬ (le-ℝ (mul-ℝ (real-ℕ (succ-ℕ Q)) x) one-ℝ) →
  is-positive-ℝ x
is-positive-not-le-one-mul-real-succ-ℕ-ℝ Q x 0≤x H =
  elim-disjunction
    ( is-positive-prop-ℝ x)
    ( λ 0<y →
      elim-disjunction
        ( is-positive-prop-ℝ x)
        ( λ (_ , x<0) → ex-falso (not-leq-le-ℝ x zero-ℝ x<0 0≤x))
        ( λ (_ , 0<x) → 0<x)
        ( same-sign-is-positive-mul-ℝ (real-ℕ (succ-ℕ Q)) x 0<y))
    ( λ y<1 → ex-falso (H y<1))
    ( is-located-le-ℝ
      ( mul-ℝ (real-ℕ (succ-ℕ Q)) x)
      ( zero-ℚ)
      ( one-ℚ)
      ( le-zero-one-ℚ))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（実数のアルキメデス性と位置づけ（locatedness）の標準的な使い方）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  - `real-numbers/strict-inequality-real-numbers` — `is-located-le-ℝ`，`le-real-is-in-lower-cut-ℝ`，`not-leq-le-ℝ`，`leq-le-ℝ`
    （`is-positive-not-le-one-mul-real-succ-ℕ-ℝ`，`exists-leq-one-mul-real-ℕ-is-positive-ℝ`）．
  - `real-numbers/positive-real-numbers` — `exists-ℚ⁺-in-lower-cut-is-positive-ℝ`（`exists-leq-one-mul-real-ℕ-is-positive-ℝ`）．
  - `real-numbers/multiplication-positive-and-negative-real-numbers` — `same-sign-is-positive-mul-ℝ`（`is-positive-not-le-one-mul-real-succ-ℕ-ℝ`）．
  - `real-numbers/multiplication-nonnegative-real-numbers` — `preserves-leq-left-mul-ℝ⁰⁺`；
    `real-numbers/multiplication-real-numbers` — `mul-real-ℚ`；
    `elementary-number-theory/archimedean-property-rational-numbers` — `bound-archimedean-property-ℚ`
    （いずれも `exists-leq-one-mul-real-ℕ-is-positive-ℝ`）．
- `Gelfond/Core/Archimedean` の `exists-leq-real-ℕ-pair-ℝ`（`exists-leq-real-ℕ-four-ℝ` はその四つ版）．
