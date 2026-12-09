# 自然数で添字づけた有限和

可換環 $R$ の元の列 $g : \mathbb{N} \to R$ について，$\sum_{k < n} g(k)$ を
$n$ についての再帰で定義し（`sum-ℕ-Commutative-Ring`），その基本的な性質をまとめる．

有限和は unimath の `sum-fin-sequence-type-Commutative-Ring` に統一している．
このモジュールの `sum-ℕ-Commutative-Ring` は，級数（部分和）の側で使うための唯一の例外で，
unimath の和との一致を `eq-sum-fin-sequence-sum-ℕ-Commutative-Ring` で示す．

- unimath の和との一致
- 線形性（和，符号，定数倍），環準同型との交換，和の分割と零での延長，差
- 二重和：積の展開（正方形の和）と，反対角線の和を三角形の和に直すこと

主に指数函数の加法公式（`Analysis/Exponential/Addition/CauchyProduct`）で使う．

```agda
module GelfondSchneider.Sums.NaturalIndexed where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.unit-type
open import foundation.empty-types
open import foundation.dependent-pair-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import ring-theory.rings

open import univalent-combinatorics.standard-finite-types
```

</details>

## 切り捨ての引き算

```agda
truncated-diff-ℕ : ℕ → ℕ → ℕ
truncated-diff-ℕ n zero-ℕ = n
truncated-diff-ℕ zero-ℕ (succ-ℕ i) = zero-ℕ
truncated-diff-ℕ (succ-ℕ n) (succ-ℕ i) = truncated-diff-ℕ n i

abstract
  succ-truncated-diff-ℕ :
    (n i : ℕ) → leq-ℕ i n →
    truncated-diff-ℕ (succ-ℕ n) i ＝ succ-ℕ (truncated-diff-ℕ n i)
  succ-truncated-diff-ℕ n zero-ℕ H = refl
  succ-truncated-diff-ℕ zero-ℕ (succ-ℕ i) ()
  succ-truncated-diff-ℕ (succ-ℕ n) (succ-ℕ i) H = succ-truncated-diff-ℕ n i H

  is-zero-truncated-diff-ℕ :
    (n i : ℕ) → leq-ℕ n i → truncated-diff-ℕ n i ＝ zero-ℕ
  is-zero-truncated-diff-ℕ zero-ℕ zero-ℕ H = refl
  is-zero-truncated-diff-ℕ zero-ℕ (succ-ℕ i) H = refl
  is-zero-truncated-diff-ℕ (succ-ℕ n) zero-ℕ ()
  is-zero-truncated-diff-ℕ (succ-ℕ n) (succ-ℕ i) H =
    is-zero-truncated-diff-ℕ n i H

  eq-dist-truncated-diff-ℕ :
    (n i : ℕ) → leq-ℕ i n → truncated-diff-ℕ n i ＝ dist-ℕ i n
  eq-dist-truncated-diff-ℕ n zero-ℕ H = refl
  eq-dist-truncated-diff-ℕ zero-ℕ (succ-ℕ i) ()
  eq-dist-truncated-diff-ℕ (succ-ℕ n) (succ-ℕ i) H =
    eq-dist-truncated-diff-ℕ n i H

  add-truncated-diff-ℕ :
    (n i : ℕ) → leq-ℕ i n → truncated-diff-ℕ n i +ℕ i ＝ n
  add-truncated-diff-ℕ n zero-ℕ H = refl
  add-truncated-diff-ℕ zero-ℕ (succ-ℕ i) ()
  add-truncated-diff-ℕ (succ-ℕ n) (succ-ℕ i) H =
    ap succ-ℕ (add-truncated-diff-ℕ n i H)

  leq-truncated-diff-ℕ :
    (n m i : ℕ) → leq-ℕ n m →
    leq-ℕ (truncated-diff-ℕ n i) (truncated-diff-ℕ m i)
  leq-truncated-diff-ℕ n m zero-ℕ H = H
  leq-truncated-diff-ℕ zero-ℕ m (succ-ℕ i) H = star
  leq-truncated-diff-ℕ (succ-ℕ n) (succ-ℕ m) (succ-ℕ i) H =
    leq-truncated-diff-ℕ n m i H

  truncated-diff-add-ℕ :
    (m n i : ℕ) → leq-ℕ i m →
    truncated-diff-ℕ (m +ℕ n) i ＝ truncated-diff-ℕ m i +ℕ n
  truncated-diff-add-ℕ m zero-ℕ i H = refl
  truncated-diff-add-ℕ m (succ-ℕ n) i H =
    ( succ-truncated-diff-ℕ (m +ℕ n) i
      ( transitive-leq-ℕ i m (m +ℕ n) (leq-add-ℕ m n) H)) ∙
    ( ap succ-ℕ (truncated-diff-add-ℕ m n i H))
```

## 定義

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  where

  sum-ℕ-Commutative-Ring :
    ℕ → (ℕ → type-Commutative-Ring R) → type-Commutative-Ring R
  sum-ℕ-Commutative-Ring zero-ℕ g = zero-Commutative-Ring R
  sum-ℕ-Commutative-Ring (succ-ℕ n) g =
    add-Commutative-Ring R (sum-ℕ-Commutative-Ring n g) (g n)
```

## 性質

### unimath の和との一致と，線形性

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  where

  abstract
    eq-sum-fin-sequence-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g : ℕ → type-Commutative-Ring R) →
      sum-fin-sequence-type-Commutative-Ring R n (λ k → g (nat-Fin n k)) ＝
      sum-ℕ-Commutative-Ring R n g
    eq-sum-fin-sequence-sum-ℕ-Commutative-Ring zero-ℕ g = refl
    eq-sum-fin-sequence-sum-ℕ-Commutative-Ring (succ-ℕ n) g =
      ( cons-sum-fin-sequence-type-Commutative-Ring R n
        ( λ k → g (nat-Fin (succ-ℕ n) k))
        ( refl)) ∙
      ( ap
        ( λ x → add-Commutative-Ring R x (g n))
        ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring n g))

    htpy-bounded-sum-ℕ-Commutative-Ring :
      (n : ℕ) {g h : ℕ → type-Commutative-Ring R} →
      ((k : ℕ) → leq-ℕ (succ-ℕ k) n → g k ＝ h k) →
      sum-ℕ-Commutative-Ring R n g ＝ sum-ℕ-Commutative-Ring R n h
    htpy-bounded-sum-ℕ-Commutative-Ring zero-ℕ H = refl
    htpy-bounded-sum-ℕ-Commutative-Ring (succ-ℕ n) H =
      ap-add-Commutative-Ring R
        ( htpy-bounded-sum-ℕ-Commutative-Ring n
          ( λ k K →
            H k (transitive-leq-ℕ (succ-ℕ k) n (succ-ℕ n) (succ-leq-ℕ n) K)))
        ( H n (refl-leq-ℕ n))

    htpy-sum-ℕ-Commutative-Ring :
      (n : ℕ) {g h : ℕ → type-Commutative-Ring R} →
      ((k : ℕ) → g k ＝ h k) →
      sum-ℕ-Commutative-Ring R n g ＝ sum-ℕ-Commutative-Ring R n h
    htpy-sum-ℕ-Commutative-Ring n H =
      htpy-bounded-sum-ℕ-Commutative-Ring n (λ k _ → H k)

    sum-zero-ℕ-Commutative-Ring :
      (n : ℕ) →
      sum-ℕ-Commutative-Ring R n (λ _ → zero-Commutative-Ring R) ＝
      zero-Commutative-Ring R
    sum-zero-ℕ-Commutative-Ring zero-ℕ = refl
    sum-zero-ℕ-Commutative-Ring (succ-ℕ n) =
      ( right-unit-law-add-Commutative-Ring R _) ∙
      ( sum-zero-ℕ-Commutative-Ring n)

    add-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g h : ℕ → type-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R n (λ k → add-Commutative-Ring R (g k) (h k)) ＝
      add-Commutative-Ring R
        ( sum-ℕ-Commutative-Ring R n g)
        ( sum-ℕ-Commutative-Ring R n h)
    add-sum-ℕ-Commutative-Ring zero-ℕ g h =
      inv (left-unit-law-add-Commutative-Ring R _)
    add-sum-ℕ-Commutative-Ring (succ-ℕ n) g h =
      ( ap
        ( λ x → add-Commutative-Ring R x (add-Commutative-Ring R (g n) (h n)))
        ( add-sum-ℕ-Commutative-Ring n g h)) ∙
      ( interchange-add-add-Commutative-Ring R _ _ _ _)

    neg-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g : ℕ → type-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R n (λ k → neg-Commutative-Ring R (g k)) ＝
      neg-Commutative-Ring R (sum-ℕ-Commutative-Ring R n g)
    neg-sum-ℕ-Commutative-Ring zero-ℕ g =
      inv (neg-zero-Ring (ring-Commutative-Ring R))
    neg-sum-ℕ-Commutative-Ring (succ-ℕ n) g =
      ( ap
        ( λ x → add-Commutative-Ring R x (neg-Commutative-Ring R (g n)))
        ( neg-sum-ℕ-Commutative-Ring n g)) ∙
      ( inv (distributive-neg-add-Commutative-Ring R _ _))

    left-mul-sum-ℕ-Commutative-Ring :
      (n : ℕ) (x : type-Commutative-Ring R) (g : ℕ → type-Commutative-Ring R) →
      mul-Commutative-Ring R x (sum-ℕ-Commutative-Ring R n g) ＝
      sum-ℕ-Commutative-Ring R n (λ k → mul-Commutative-Ring R x (g k))
    left-mul-sum-ℕ-Commutative-Ring zero-ℕ x g =
      right-zero-law-mul-Commutative-Ring R x
    left-mul-sum-ℕ-Commutative-Ring (succ-ℕ n) x g =
      ( left-distributive-mul-add-Commutative-Ring R x _ _) ∙
      ( ap
        ( λ y → add-Commutative-Ring R y (mul-Commutative-Ring R x (g n)))
        ( left-mul-sum-ℕ-Commutative-Ring n x g))

    right-mul-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g : ℕ → type-Commutative-Ring R) (x : type-Commutative-Ring R) →
      mul-Commutative-Ring R (sum-ℕ-Commutative-Ring R n g) x ＝
      sum-ℕ-Commutative-Ring R n (λ k → mul-Commutative-Ring R (g k) x)
    right-mul-sum-ℕ-Commutative-Ring zero-ℕ g x =
      left-zero-law-mul-Commutative-Ring R x
    right-mul-sum-ℕ-Commutative-Ring (succ-ℕ n) g x =
      ( right-distributive-mul-add-Commutative-Ring R _ _ x) ∙
      ( ap
        ( λ y → add-Commutative-Ring R y (mul-Commutative-Ring R (g n) x))
        ( right-mul-sum-ℕ-Commutative-Ring n g x))
```

### 和の分割と，零での延長

```agda
    split-sum-ℕ-Commutative-Ring :
      (a d : ℕ) (g : ℕ → type-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R (a +ℕ d) g ＝
      add-Commutative-Ring R
        ( sum-ℕ-Commutative-Ring R a g)
        ( sum-ℕ-Commutative-Ring R d (λ k → g (a +ℕ k)))
    split-sum-ℕ-Commutative-Ring a zero-ℕ g =
      inv (right-unit-law-add-Commutative-Ring R _)
    split-sum-ℕ-Commutative-Ring a (succ-ℕ d) g =
      ( ap
        ( λ x → add-Commutative-Ring R x (g (a +ℕ d)))
        ( split-sum-ℕ-Commutative-Ring a d g)) ∙
      ( associative-add-Commutative-Ring R _ _ _)

    extend-sum-ℕ-Commutative-Ring :
      (n m : ℕ) (g : ℕ → type-Commutative-Ring R) →
      ((k : ℕ) → leq-ℕ n k → g k ＝ zero-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R (n +ℕ m) g ＝ sum-ℕ-Commutative-Ring R n g
    extend-sum-ℕ-Commutative-Ring n m g H =
      ( split-sum-ℕ-Commutative-Ring n m g) ∙
      ( ap
        ( add-Commutative-Ring R (sum-ℕ-Commutative-Ring R n g))
        ( ( htpy-sum-ℕ-Commutative-Ring m (λ k → H (n +ℕ k) (leq-add-ℕ n k))) ∙
          ( sum-zero-ℕ-Commutative-Ring m))) ∙
      ( right-unit-law-add-Commutative-Ring R _)
```

### 差

```agda
    diff-add-left-Commutative-Ring :
      (x y : type-Commutative-Ring R) →
      add-Commutative-Ring R
        ( add-Commutative-Ring R x y)
        ( neg-Commutative-Ring R x) ＝
      y
    diff-add-left-Commutative-Ring x y =
      ( right-swap-add-Commutative-Ring R x y (neg-Commutative-Ring R x)) ∙
      ( ap
        ( λ t → add-Commutative-Ring R t y)
        ( right-inverse-law-add-Commutative-Ring R x)) ∙
      ( left-unit-law-add-Commutative-Ring R y)

    diff-sum-ℕ-Commutative-Ring :
      (n : ℕ) (g h : ℕ → type-Commutative-Ring R) →
      add-Commutative-Ring R
        ( sum-ℕ-Commutative-Ring R n g)
        ( neg-Commutative-Ring R (sum-ℕ-Commutative-Ring R n h)) ＝
      sum-ℕ-Commutative-Ring R n
        ( λ k → add-Commutative-Ring R (g k) (neg-Commutative-Ring R (h k)))
    diff-sum-ℕ-Commutative-Ring n g h =
      ( ap
        ( add-Commutative-Ring R (sum-ℕ-Commutative-Ring R n g))
        ( inv (neg-sum-ℕ-Commutative-Ring n h))) ∙
      ( inv (add-sum-ℕ-Commutative-Ring n g _))

    diff-truncated-sum-ℕ-Commutative-Ring :
      (n i : ℕ) (h : ℕ → type-Commutative-Ring R) → leq-ℕ i n →
      add-Commutative-Ring R
        ( sum-ℕ-Commutative-Ring R n h)
        ( neg-Commutative-Ring R
          ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) h)) ＝
      sum-ℕ-Commutative-Ring R i (λ k → h (truncated-diff-ℕ n i +ℕ k))
    diff-truncated-sum-ℕ-Commutative-Ring n i h H =
      ( ap
        ( λ m →
          add-Commutative-Ring R
            ( sum-ℕ-Commutative-Ring R m h)
            ( neg-Commutative-Ring R
              ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) h)))
        ( inv (add-truncated-diff-ℕ n i H))) ∙
      ( ap
        ( λ x →
          add-Commutative-Ring R x
            ( neg-Commutative-Ring R
              ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) h)))
        ( split-sum-ℕ-Commutative-Ring (truncated-diff-ℕ n i) i h)) ∙
      ( diff-add-left-Commutative-Ring _ _)
```

### 環準同型は和を保つ

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : hom-Commutative-Ring R S)
  where

  abstract
    preserves-sum-ℕ-hom-Commutative-Ring :
      (n : ℕ) (g : ℕ → type-Commutative-Ring R) →
      map-hom-Commutative-Ring R S f (sum-ℕ-Commutative-Ring R n g) ＝
      sum-ℕ-Commutative-Ring S n (λ k → map-hom-Commutative-Ring R S f (g k))
    preserves-sum-ℕ-hom-Commutative-Ring zero-ℕ g =
      preserves-zero-hom-Commutative-Ring R S f
    preserves-sum-ℕ-hom-Commutative-Ring (succ-ℕ n) g =
      ( preserves-add-hom-Commutative-Ring R S f) ∙
      ( ap
        ( λ x →
          add-Commutative-Ring S x (map-hom-Commutative-Ring R S f (g n)))
        ( preserves-sum-ℕ-hom-Commutative-Ring n g))
```

## 二重和

$f : \mathbb{N} \to \mathbb{N} \to R$ について：

- 反対角線の和 $\mathrm{AD}_k(f) = \sum_{i < k + 1} f(i, |k - i|)$（二項定理の形に合わせる）
- 三角形の和 $\mathrm{T}_N(n, f) = \sum_{i < N} \sum_{j < n ∸ i} f(i, j)$
- 正方形の和 $\mathrm{Sq}_n(f) = \sum_{i < n} \sum_{j < n} f(i, j)$

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  where

  antidiagonal-sum-ℕ-Commutative-Ring :
    ℕ → (ℕ → ℕ → type-Commutative-Ring R) → type-Commutative-Ring R
  antidiagonal-sum-ℕ-Commutative-Ring k f =
    sum-ℕ-Commutative-Ring R (succ-ℕ k) (λ i → f i (dist-ℕ i k))

  triangle-sum-ℕ-Commutative-Ring :
    ℕ → ℕ → (ℕ → ℕ → type-Commutative-Ring R) → type-Commutative-Ring R
  triangle-sum-ℕ-Commutative-Ring N n f =
    sum-ℕ-Commutative-Ring R N
      ( λ i → sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) (f i))

  square-sum-ℕ-Commutative-Ring :
    ℕ → (ℕ → ℕ → type-Commutative-Ring R) → type-Commutative-Ring R
  square-sum-ℕ-Commutative-Ring n f =
    sum-ℕ-Commutative-Ring R n (λ i → sum-ℕ-Commutative-Ring R n (f i))

  abstract
    mul-sum-ℕ-Commutative-Ring :
      (n : ℕ) (a b : ℕ → type-Commutative-Ring R) →
      mul-Commutative-Ring R
        ( sum-ℕ-Commutative-Ring R n a)
        ( sum-ℕ-Commutative-Ring R n b) ＝
      square-sum-ℕ-Commutative-Ring n
        ( λ i j → mul-Commutative-Ring R (a i) (b j))
    mul-sum-ℕ-Commutative-Ring n a b =
      ( right-mul-sum-ℕ-Commutative-Ring R n a _) ∙
      ( htpy-sum-ℕ-Commutative-Ring R n
        ( λ i → left-mul-sum-ℕ-Commutative-Ring R n (a i) b))

    extend-triangle-sum-ℕ-Commutative-Ring :
      (n m : ℕ) (f : ℕ → ℕ → type-Commutative-Ring R) →
      triangle-sum-ℕ-Commutative-Ring (n +ℕ m) n f ＝
      triangle-sum-ℕ-Commutative-Ring n n f
    extend-triangle-sum-ℕ-Commutative-Ring n m f =
      extend-sum-ℕ-Commutative-Ring R n m _
        ( λ k H →
          ap
            ( λ d → sum-ℕ-Commutative-Ring R d (f k))
            ( is-zero-truncated-diff-ℕ n k H))

    triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring :
      (n : ℕ) (f : ℕ → ℕ → type-Commutative-Ring R) →
      sum-ℕ-Commutative-Ring R n
        ( λ k → antidiagonal-sum-ℕ-Commutative-Ring k f) ＝
      triangle-sum-ℕ-Commutative-Ring n n f
    triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring zero-ℕ f = refl
    triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring (succ-ℕ n) f =
      equational-reasoning
        add-Commutative-Ring R
          ( sum-ℕ-Commutative-Ring R n
            ( λ k → antidiagonal-sum-ℕ-Commutative-Ring k f))
          ( antidiagonal-sum-ℕ-Commutative-Ring n f)
        ＝ add-Commutative-Ring R
            ( triangle-sum-ℕ-Commutative-Ring n n f)
            ( antidiagonal-sum-ℕ-Commutative-Ring n f)
          by
            ap
              ( λ x →
                add-Commutative-Ring R x
                  ( antidiagonal-sum-ℕ-Commutative-Ring n f))
              ( triangle-sum-antidiagonal-sum-ℕ-Commutative-Ring n f)
        ＝ add-Commutative-Ring R
            ( add-Commutative-Ring R
              ( triangle-sum-ℕ-Commutative-Ring n n f)
              ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n n) (f n)))
            ( antidiagonal-sum-ℕ-Commutative-Ring n f)
          by
            ap
              ( λ x →
                add-Commutative-Ring R x
                  ( antidiagonal-sum-ℕ-Commutative-Ring n f))
              ( inv
                ( ( ap
                    ( add-Commutative-Ring R
                      ( triangle-sum-ℕ-Commutative-Ring n n f))
                    ( ap
                      ( λ d → sum-ℕ-Commutative-Ring R d (f n))
                      ( is-zero-truncated-diff-ℕ n n (refl-leq-ℕ n)))) ∙
                  ( right-unit-law-add-Commutative-Ring R _)))
        ＝ sum-ℕ-Commutative-Ring R (succ-ℕ n)
            ( λ i →
              add-Commutative-Ring R
                ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) (f i))
                ( f i (dist-ℕ i n)))
          by inv (add-sum-ℕ-Commutative-Ring R (succ-ℕ n) _ _)
        ＝ triangle-sum-ℕ-Commutative-Ring (succ-ℕ n) (succ-ℕ n) f
          by
            htpy-bounded-sum-ℕ-Commutative-Ring R (succ-ℕ n)
              ( λ i H →
                ( ap
                  ( λ d →
                    add-Commutative-Ring R
                      ( sum-ℕ-Commutative-Ring R (truncated-diff-ℕ n i) (f i))
                      ( f i d))
                  ( inv (eq-dist-truncated-diff-ℕ n i H))) ∙
                ( inv
                  ( ap
                    ( λ d → sum-ℕ-Commutative-Ring R d (f i))
                    ( succ-truncated-diff-ℕ n i H))))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（有限和の再帰的定義と，二重和の並べ替え）．
- agda-unimath, *Sums of finite sequences of elements in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings.html
  （ソース `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings.lagda.md`）
  — `cons-sum-fin-sequence-type-Commutative-Ring`．再帰的な和が unimath の和と一致すること
  （`eq-sum-fin-sequence-sum-ℕ-Commutative-Ring`）に使った．
