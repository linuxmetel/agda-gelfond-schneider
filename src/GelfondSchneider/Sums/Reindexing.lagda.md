# 和の添字の付け替え

有限和の添字を `Fin` の間で付け替える補題をまとめる．

- **二重の添字（Fubini）：** unimath の同値 `product-Fin m n : Fin m × Fin n ≃ Fin (m *ℕ n)` に沿って，
  $\sum_{k < mn} g(k) = \sum_{i < m} \sum_{j < n} g(\iota(i, j))$
  （`fubini-sum-fin-sequence-type-Commutative-Ring`）．
  二重和の順序の交換 $\sum_i \sum_j = \sum_j \sum_i$（`commute-sum-fin-sequence-type-Commutative-Ring`）．
- **分割：** `Fin (n +ℕ m)` に沿った分割は unimath の `split-sum-fin-sequence-type-Commutative-Ring`
  （`commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings`）をそのまま使う．
- **零での延長：** 後ろの $m$ 項が $0$ なら，和は前の $n$ 項の和に等しい
  （`extend-zero-sum-fin-sequence-type-Commutative-Ring`）．
- **自然数で添字づけた和：** `GelfondSchneider.Sums.NaturalIndexed` の `sum-ℕ-Commutative-Ring` と，
  unimath の和との一致 `eq-sum-fin-sequence-sum-ℕ-Commutative-Ring` を使う．

一般の可換モノイドで一度示し，可換環と実数の場合はその特別な場合として得る．

```agda
module GelfondSchneider.Sums.Reindexing where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.function-types
open import foundation.equivalences
open import foundation.unit-type
open import foundation.coproduct-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers

open import group-theory.commutative-monoids
open import group-theory.abelian-groups
open import group-theory.products-of-finite-sequences-of-elements-commutative-monoids

open import ring-theory.rings
open import ring-theory.semirings

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.large-additive-group-of-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.coproduct-types
open import univalent-combinatorics.cartesian-product-types
```

</details>

## 可換モノイドの場合

### Fubini

```agda
module _
  {l : Level} (M : Commutative-Monoid l)
  where

  abstract
    fubini-product-fin-sequence-type-Commutative-Monoid :
      (m n : ℕ) (g : Fin (m *ℕ n) → type-Commutative-Monoid M) →
      product-fin-sequence-type-Commutative-Monoid M (m *ℕ n) g ＝
      product-fin-sequence-type-Commutative-Monoid M m
        ( λ i →
          product-fin-sequence-type-Commutative-Monoid M n
            ( λ j → g (map-equiv (product-Fin m n) (i , j))))
    fubini-product-fin-sequence-type-Commutative-Monoid zero-ℕ n g = refl
    fubini-product-fin-sequence-type-Commutative-Monoid (succ-ℕ m) n g =
      ( split-product-fin-sequence-type-Commutative-Monoid M (m *ℕ n) n g) ∙
      ( ap-mul-Commutative-Monoid M
        ( fubini-product-fin-sequence-type-Commutative-Monoid m n
          ( g ∘ inl-coproduct-Fin (m *ℕ n) n))
        ( refl))

    fubini-product-fin-sequence-type-Commutative-Monoid' :
      (m n : ℕ) (f : Fin m → Fin n → type-Commutative-Monoid M) →
      product-fin-sequence-type-Commutative-Monoid M (m *ℕ n)
        ( λ k →
          f
            ( pr1 (map-inv-equiv (product-Fin m n) k))
            ( pr2 (map-inv-equiv (product-Fin m n) k))) ＝
      product-fin-sequence-type-Commutative-Monoid M m
        ( λ i → product-fin-sequence-type-Commutative-Monoid M n (f i))
    fubini-product-fin-sequence-type-Commutative-Monoid' m n f =
      ( fubini-product-fin-sequence-type-Commutative-Monoid m n _) ∙
      ( htpy-product-fin-sequence-type-Commutative-Monoid M m
        ( λ i →
          htpy-product-fin-sequence-type-Commutative-Monoid M n
            ( λ j →
              ap
                ( λ p → f (pr1 p) (pr2 p))
                ( is-retraction-map-inv-equiv (product-Fin m n) (i , j)))))
```

### 二重和の順序の交換

```agda
    commute-product-fin-sequence-type-Commutative-Monoid :
      (m n : ℕ) (f : Fin m → Fin n → type-Commutative-Monoid M) →
      product-fin-sequence-type-Commutative-Monoid M m
        ( λ i → product-fin-sequence-type-Commutative-Monoid M n (f i)) ＝
      product-fin-sequence-type-Commutative-Monoid M n
        ( λ j → product-fin-sequence-type-Commutative-Monoid M m (λ i → f i j))
    commute-product-fin-sequence-type-Commutative-Monoid zero-ℕ n f =
      inv (product-unit-fin-sequence-type-Commutative-Monoid M n)
    commute-product-fin-sequence-type-Commutative-Monoid (succ-ℕ m) n f =
      ( ap-mul-Commutative-Monoid M
        ( commute-product-fin-sequence-type-Commutative-Monoid m n
          ( f ∘ inl-Fin m))
        ( refl)) ∙
      ( inv
        ( interchange-product-mul-fin-sequence-type-Commutative-Monoid M n
          ( λ j →
            product-fin-sequence-type-Commutative-Monoid M m
              ( λ i → f (inl-Fin m i) j))
          ( f (inr star))))
```

### 零での延長

```agda
    extend-unit-product-fin-sequence-type-Commutative-Monoid :
      (n m : ℕ) (f : Fin (n +ℕ m) → type-Commutative-Monoid M) →
      ( (j : Fin m) →
        f (inr-coproduct-Fin n m j) ＝ unit-Commutative-Monoid M) →
      product-fin-sequence-type-Commutative-Monoid M (n +ℕ m) f ＝
      product-fin-sequence-type-Commutative-Monoid M n
        ( f ∘ inl-coproduct-Fin n m)
    extend-unit-product-fin-sequence-type-Commutative-Monoid n m f H =
      ( split-product-fin-sequence-type-Commutative-Monoid M n m f) ∙
      ( ap-mul-Commutative-Monoid M
        ( refl)
        ( ( htpy-product-fin-sequence-type-Commutative-Monoid M m H) ∙
          ( product-unit-fin-sequence-type-Commutative-Monoid M m))) ∙
      ( right-unit-law-mul-Commutative-Monoid M _)
```

## 可換環の場合

```agda
additive-commutative-monoid-sum-Commutative-Ring :
  {l : Level} → Commutative-Ring l → Commutative-Monoid l
additive-commutative-monoid-sum-Commutative-Ring R =
  additive-commutative-monoid-Semiring (semiring-Ring (ring-Commutative-Ring R))

module _
  {l : Level} (R : Commutative-Ring l)
  where

  fubini-sum-fin-sequence-type-Commutative-Ring :
    (m n : ℕ) (g : Fin (m *ℕ n) → type-Commutative-Ring R) →
    sum-fin-sequence-type-Commutative-Ring R (m *ℕ n) g ＝
    sum-fin-sequence-type-Commutative-Ring R m
      ( λ i →
        sum-fin-sequence-type-Commutative-Ring R n
          ( λ j → g (map-equiv (product-Fin m n) (i , j))))
  fubini-sum-fin-sequence-type-Commutative-Ring =
    fubini-product-fin-sequence-type-Commutative-Monoid
      ( additive-commutative-monoid-sum-Commutative-Ring R)

  fubini-sum-fin-sequence-type-Commutative-Ring' :
    (m n : ℕ) (f : Fin m → Fin n → type-Commutative-Ring R) →
    sum-fin-sequence-type-Commutative-Ring R (m *ℕ n)
      ( λ k →
        f
          ( pr1 (map-inv-equiv (product-Fin m n) k))
          ( pr2 (map-inv-equiv (product-Fin m n) k))) ＝
    sum-fin-sequence-type-Commutative-Ring R m
      ( λ i → sum-fin-sequence-type-Commutative-Ring R n (f i))
  fubini-sum-fin-sequence-type-Commutative-Ring' =
    fubini-product-fin-sequence-type-Commutative-Monoid'
      ( additive-commutative-monoid-sum-Commutative-Ring R)

  commute-sum-fin-sequence-type-Commutative-Ring :
    (m n : ℕ) (f : Fin m → Fin n → type-Commutative-Ring R) →
    sum-fin-sequence-type-Commutative-Ring R m
      ( λ i → sum-fin-sequence-type-Commutative-Ring R n (f i)) ＝
    sum-fin-sequence-type-Commutative-Ring R n
      ( λ j → sum-fin-sequence-type-Commutative-Ring R m (λ i → f i j))
  commute-sum-fin-sequence-type-Commutative-Ring =
    commute-product-fin-sequence-type-Commutative-Monoid
      ( additive-commutative-monoid-sum-Commutative-Ring R)

  extend-zero-sum-fin-sequence-type-Commutative-Ring :
    (n m : ℕ) (f : Fin (n +ℕ m) → type-Commutative-Ring R) →
    ((j : Fin m) → f (inr-coproduct-Fin n m j) ＝ zero-Commutative-Ring R) →
    sum-fin-sequence-type-Commutative-Ring R (n +ℕ m) f ＝
    sum-fin-sequence-type-Commutative-Ring R n (f ∘ inl-coproduct-Fin n m)
  extend-zero-sum-fin-sequence-type-Commutative-Ring =
    extend-unit-product-fin-sequence-type-Commutative-Monoid
      ( additive-commutative-monoid-sum-Commutative-Ring R)
```

## 実数の場合

```agda
module _
  {l : Level}
  where

  fubini-sum-fin-sequence-ℝ :
    (m n : ℕ) (g : Fin (m *ℕ n) → ℝ l) →
    sum-fin-sequence-ℝ (m *ℕ n) g ＝
    sum-fin-sequence-ℝ m
      ( λ i → sum-fin-sequence-ℝ n (λ j → g (map-equiv (product-Fin m n) (i , j))))
  fubini-sum-fin-sequence-ℝ =
    fubini-product-fin-sequence-type-Commutative-Monoid
      ( commutative-monoid-Ab (ab-add-ℝ l))

  commute-sum-fin-sequence-ℝ :
    (m n : ℕ) (f : Fin m → Fin n → ℝ l) →
    sum-fin-sequence-ℝ m (λ i → sum-fin-sequence-ℝ n (f i)) ＝
    sum-fin-sequence-ℝ n (λ j → sum-fin-sequence-ℝ m (λ i → f i j))
  commute-sum-fin-sequence-ℝ =
    commute-product-fin-sequence-type-Commutative-Monoid
      ( commutative-monoid-Ab (ab-add-ℝ l))
```

## 参考文献

- agda-unimath, *Cartesian products of finite types*,
  https://unimath.github.io/agda-unimath/univalent-combinatorics.cartesian-product-types.html
  （ソース `univalent-combinatorics/cartesian-product-types.lagda.md`）
  — `product-Fin`．`Fin (m+1) × Fin n ≃ (Fin m × Fin n) + Fin n ≃ Fin (mn + n)` という再帰的な構成が，
  Fubini の補題（`fubini-product-fin-sequence-type-Commutative-Monoid`）の帰納段階で定義的に計算されることに使った．
- agda-unimath, *Products of finite sequences of elements in commutative monoids*,
  https://unimath.github.io/agda-unimath/group-theory.products-of-finite-sequences-of-elements-commutative-monoids.html
  — `split-product-fin-sequence-type-Commutative-Monoid`，
  `interchange-product-mul-fin-sequence-type-Commutative-Monoid`，`product-unit-fin-sequence-type-Commutative-Monoid`，
  `htpy-product-fin-sequence-type-Commutative-Monoid`．
- agda-unimath, *Sums of finite sequences of elements in commutative rings* / *… of real numbers*
  — 和が加法の可換モノイドでの積として定義されていること（可換環・実数の場合への帰着）．
- 補題の組み立て（$m$ についての帰納法）は自前の構成で，特定の文献には依っていない．
