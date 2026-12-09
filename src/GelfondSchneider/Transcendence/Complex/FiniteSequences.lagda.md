# 有限列を自然数上の列に延ばす

有限列 $c : \mathrm{Fin}\,m \to A$ を，$m$ 以上の添字では既定値 $a_0$ を取る列 $\mathbb{N} \to A$ に延ばす．
素朴な多項式（係数の有限列）から unimath の多項式（係数の列と次数の上界）を作るのに使う．

unimath では $\mathrm{Fin}(m+1) = \mathrm{Fin}\,m + \mathbf{1}$ で，`inr star` の値（`nat-Fin`）は $m$ である．
そこで $n = m$ かどうかを判定し，等しければ `c (inr star)`，そうでなければ `c ∘ inl` の延長の値を取る．

```agda
module GelfondSchneider.Transcendence.Complex.FiniteSequences where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.negation
open import foundation.decidable-types
open import foundation.negated-equality

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.equality-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers

open import univalent-combinatorics.standard-finite-types
```

</details>

## 延長の定義

```agda
module _
  {l : Level} {A : UU l} (a0 : A)
  where

  extend-fin-sequence : (m : ℕ) → (Fin m → A) → ℕ → A

  cases-extend-fin-sequence :
    (m : ℕ) → (Fin (succ-ℕ m) → A) → (n : ℕ) → is-decidable (n ＝ m) → A
  cases-extend-fin-sequence m c n (inl _) = c (inr star)
  cases-extend-fin-sequence m c n (inr _) = extend-fin-sequence m (c ∘ inl) n

  extend-fin-sequence zero-ℕ c n = a0
  extend-fin-sequence (succ-ℕ m) c n =
    cases-extend-fin-sequence m c n (has-decidable-equality-ℕ n m)
```

## 判定の結果によらない計算

```agda
  compute-eq-cases-extend-fin-sequence :
    (m : ℕ) (c : Fin (succ-ℕ m) → A) (n : ℕ) → n ＝ m →
    (d : is-decidable (n ＝ m)) →
    cases-extend-fin-sequence m c n d ＝ c (inr star)
  compute-eq-cases-extend-fin-sequence m c n p (inl _) = refl
  compute-eq-cases-extend-fin-sequence m c n p (inr np) = ex-falso (np p)

  compute-neq-cases-extend-fin-sequence :
    (m : ℕ) (c : Fin (succ-ℕ m) → A) (n : ℕ) → n ≠ m →
    (d : is-decidable (n ＝ m)) →
    cases-extend-fin-sequence m c n d ＝ extend-fin-sequence m (c ∘ inl) n
  compute-neq-cases-extend-fin-sequence m c n np (inl p) = ex-falso (np p)
  compute-neq-cases-extend-fin-sequence m c n np (inr _) = refl
```

## 延長は元の有限列を延ばしている

```agda
  compute-extend-fin-sequence :
    (m : ℕ) (c : Fin m → A) (k : Fin m) →
    extend-fin-sequence m c (nat-Fin m k) ＝ c k
  compute-extend-fin-sequence (succ-ℕ m) c (inl k) =
    ( compute-neq-cases-extend-fin-sequence m c
      ( nat-Fin m k)
      ( neq-le-ℕ (strict-upper-bound-nat-Fin m k))
      ( has-decidable-equality-ℕ (nat-Fin m k) m)) ∙
    ( compute-extend-fin-sequence m (c ∘ inl) k)
  compute-extend-fin-sequence (succ-ℕ m) c (inr star) =
    compute-eq-cases-extend-fin-sequence m c m refl
      ( has-decidable-equality-ℕ m m)
```

## $m$ 以上の添字では既定値

```agda
  extend-fin-sequence-leq-ℕ :
    (m : ℕ) (c : Fin m → A) (n : ℕ) → leq-ℕ m n →
    extend-fin-sequence m c n ＝ a0
  extend-fin-sequence-leq-ℕ zero-ℕ c n H = refl
  extend-fin-sequence-leq-ℕ (succ-ℕ m) c n H =
    ( compute-neq-cases-extend-fin-sequence m c n
      ( λ p → neq-le-ℕ (le-leq-succ-ℕ m n H) (inv p))
      ( has-decidable-equality-ℕ n m)) ∙
    ( extend-fin-sequence-leq-ℕ m (c ∘ inl) n
      ( leq-le-ℕ m n (le-leq-succ-ℕ m n H)))
```

## $n < m$ なら $n$ は `nat-Fin m` の値

```agda
fin-le-ℕ :
  (m n : ℕ) → le-ℕ n m → Σ (Fin m) (λ k → nat-Fin m k ＝ n)
fin-le-ℕ zero-ℕ n H = ex-falso (contradiction-le-zero-ℕ n H)
fin-le-ℕ (succ-ℕ m) n H with has-decidable-equality-ℕ n m
... | inl p = (inr star , inv p)
... | inr np =
  let (k , q) = fin-le-ℕ m n (le-leq-neq-ℕ (leq-le-succ-ℕ n m H) np)
  in (inl k , q)
```

## 参考文献

- agda-unimath, *The standard finite types*,
  https://unimath.github.io/agda-unimath/univalent-combinatorics.standard-finite-types.html
  （ソース `univalent-combinatorics/standard-finite-types.lagda.md`）
  — `nat-Fin`，`strict-upper-bound-nat-Fin`（$\mathrm{Fin}(m+1) = \mathrm{Fin}\,m + \mathbf{1}$ で `inr star` が $m$ に当たること）．
  `compute-extend-fin-sequence`，`fin-le-ℕ` で使用．
- agda-unimath, *Strict inequality of natural numbers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.strict-inequality-natural-numbers.html
  （ソースを読んだ）— `neq-le-ℕ`，`le-leq-succ-ℕ`，`leq-le-succ-ℕ`，`le-leq-neq-ℕ`，`contradiction-le-zero-ℕ`．
- 延長 `extend-fin-sequence` とその性質は自前の構成で，特定の文献には依っていない．
