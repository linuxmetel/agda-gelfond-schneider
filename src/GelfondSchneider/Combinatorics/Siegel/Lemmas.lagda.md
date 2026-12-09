# Siegel の補題のための補題

`Combinatorics/Siegel.lagda.md` で使う，数え上げと和についての小さな補題．

- 自然数の有限和の上からの評価と，整数への埋め込みとの両立．
- `Fin k → Fin l` の数え上げの要素数が `l ^ k` であること．
- 整数係数の一次式 `a * y` を，非負の項 `term-siegel a y d`（`d + y = B`）と定数のずれ `shift-siegel a B` に分けること．
  これにより，`y ∈ {0, …, B}` のとき `a * y + shift = term ∈ [0, |a| B]` となる．

```agda
module GelfondSchneider.Combinatorics.Siegel.Lemmas where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.transport-along-identifications
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.difference-integers
open import elementary-number-theory.distance-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.counting
open import univalent-combinatorics.dependent-function-types

open import GelfondSchneider.Sums.Homomorphisms
open import GelfondSchneider.Sums.Inequalities
```

</details>

## 自然数の有限和

証明は共通の層（`GelfondSchneider.Sums.Inequalities` の `leq-bound-sum-fin-sequence-ℕ`，
`GelfondSchneider.Sums.Homomorphisms` の `int-sum-fin-sequence-ℕ-ℤ`）に移した．
ここでは，これまでの名前で参照できるようにしておく．

### 各項が `c` 以下なら，和は `n * c` 以下

```agda
leq-sum-fin-sequence-ℕ-bound :
  (n : ℕ) (f : Fin n → ℕ) (c : ℕ) →
  ((j : Fin n) → f j ≤-ℕ c) → sum-fin-sequence-ℕ n f ≤-ℕ n *ℕ c
leq-sum-fin-sequence-ℕ-bound = leq-bound-sum-fin-sequence-ℕ
```

### 自然数の和を整数に埋め込むと，整数の和になる

```agda
int-sum-fin-sequence-ℕ :
  (n : ℕ) (f : Fin n → ℕ) →
  int-ℕ (sum-fin-sequence-ℕ n f) ＝
  sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n (int-ℕ ∘ f)
int-sum-fin-sequence-ℕ = int-sum-fin-sequence-ℕ-ℤ
```

## 函数型 `Fin k → Fin l` の数え上げ

```agda
count-function-Fin : (k l : ℕ) → count (Fin k → Fin l)
count-function-Fin k l = count-Π-Fin k (λ _ → count-Fin l)

number-of-elements-count-function-Fin :
  (k l : ℕ) →
  number-of-elements-count (count-function-Fin k l) ＝ exp-ℕ l k
number-of-elements-count-function-Fin zero-ℕ l = refl
number-of-elements-count-function-Fin (succ-ℕ k) l =
  ap (_*ℕ l) (number-of-elements-count-function-Fin k l)
```

## 一次式の項を非負の項とずれに分ける

`d + y = B` のとき，`term-siegel a y d` は

- `a < 0` なら `|a| d`，
- `a = 0` なら `0`，
- `a > 0` なら `|a| y`

で，`a * y + shift-siegel a B` に等しく，`|a| B` 以下である．

```agda
term-siegel : ℤ → ℕ → ℕ → ℕ
term-siegel (inl n) y d = succ-ℕ n *ℕ d
term-siegel (inr (inl _)) y d = zero-ℕ
term-siegel (inr (inr n)) y d = succ-ℕ n *ℕ y

shift-siegel : ℤ → ℕ → ℕ
shift-siegel (inl n) B = succ-ℕ n *ℕ B
shift-siegel (inr _) B = zero-ℕ

int-term-siegel :
  (a : ℤ) (y d B : ℕ) → d +ℕ y ＝ B →
  int-ℕ (term-siegel a y d) ＝ (a *ℤ int-ℕ y) +ℤ int-ℕ (shift-siegel a B)
int-term-siegel (inl n) y d B e =
  equational-reasoning
    int-ℕ (succ-ℕ n *ℕ d)
    ＝ int-ℕ (succ-ℕ n) *ℤ int-ℕ d
      by inv (mul-int-ℕ (succ-ℕ n) d)
    ＝ neg-ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ y) +ℤ
      ( (int-ℕ (succ-ℕ n) *ℤ int-ℕ y) +ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ d))
      by
        inv
          ( is-retraction-left-add-neg-ℤ
            ( int-ℕ (succ-ℕ n) *ℤ int-ℕ y)
            ( int-ℕ (succ-ℕ n) *ℤ int-ℕ d))
    ＝ neg-ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ y) +ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ B)
      by
        ap
          ( neg-ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ y) +ℤ_)
          ( ( commutative-add-ℤ
              ( int-ℕ (succ-ℕ n) *ℤ int-ℕ y)
              ( int-ℕ (succ-ℕ n) *ℤ int-ℕ d)) ∙
            ( inv
              ( left-distributive-mul-add-ℤ
                ( int-ℕ (succ-ℕ n))
                ( int-ℕ d)
                ( int-ℕ y))) ∙
            ( ap (int-ℕ (succ-ℕ n) *ℤ_) (add-int-ℕ d y ∙ ap int-ℕ e)))
    ＝ (inl n *ℤ int-ℕ y) +ℤ int-ℕ (succ-ℕ n *ℕ B)
      by
        ap-add-ℤ
          ( inv (left-negative-law-mul-ℤ (int-ℕ (succ-ℕ n)) (int-ℕ y)))
          ( mul-int-ℕ (succ-ℕ n) B)
int-term-siegel (inr (inl _)) y d B e = refl
int-term-siegel (inr (inr n)) y d B e =
  ( inv (mul-int-ℕ (succ-ℕ n) y)) ∙
  ( inv (right-unit-law-add-ℤ (int-ℕ (succ-ℕ n) *ℤ int-ℕ y)))

leq-term-siegel :
  (a : ℤ) (y d B : ℕ) → d +ℕ y ＝ B →
  term-siegel a y d ≤-ℕ abs-ℤ a *ℕ B
leq-term-siegel (inl n) y d B e =
  preserves-leq-right-mul-ℕ (succ-ℕ n) d B
    ( concatenate-leq-eq-ℕ d (leq-add-ℕ d y) e)
leq-term-siegel (inr (inl _)) y d B e = star
leq-term-siegel (inr (inr n)) y d B e =
  preserves-leq-right-mul-ℕ (succ-ℕ n) y B
    ( concatenate-leq-eq-ℕ y (leq-add-ℕ' y d) e)
```

## 差の絶対値

`x, y < b` のとき `|x - y| < b`．

```agda
le-abs-diff-int-ℕ :
  (b x y : ℕ) → x <-ℕ b → y <-ℕ b →
  abs-ℤ (int-ℕ x -ℤ int-ℕ y) <-ℕ b
le-abs-diff-int-ℕ b x y H K =
  tr
    ( _<-ℕ b)
    ( inv (dist-int-ℕ x y))
    ( strict-upper-bound-dist-ℕ b x y H K)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．
- 自然数の有限和の二つの補題は `GelfondSchneider.Sums` に移した（出典はそちらを見る）．
