# 有限個の実数を上から抑える自然数

近似座標系の存在（`exists-approximate-coordinate-system-ℂ`）で，厳密な座標系 $S$ の生成元の上界 $G_S$ を取るのに使う．
有限個の実数 $x_0, \dots, x_{n-1}$ には，すべての $i$ で $x_i \le N$ となる自然数 $N$ がある（∃）．
段階 A の `exists-leq-real-ℕ-ℝ`（`Gelfond/Core/Archimedean`）を $n$ についての帰納法で繰り返し，$\max$ を取る．

```agda
module GelfondSchneider.Gelfond.Approximate.Coordinates.Bound where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.propositional-truncations
open import foundation.functoriality-propositional-truncation
open import foundation.existential-quantification

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.maximum-natural-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Core.Archimedean
  using (exists-leq-real-ℕ-ℝ)
```

</details>

## 有限個の実数

```agda
exists-leq-real-ℕ-fin-sequence-ℝ :
  (n : ℕ) (x : Fin n → ℝ lzero) →
  exists-structure ℕ (λ N → (i : Fin n) → leq-ℝ (x i) (real-ℕ N))
exists-leq-real-ℕ-fin-sequence-ℝ zero-ℕ x = intro-exists zero-ℕ (λ ())
exists-leq-real-ℕ-fin-sequence-ℝ (succ-ℕ n) x =
  rec-trunc-Prop
    ( exists-structure-Prop ℕ
      ( λ N → (i : Fin (succ-ℕ n)) → leq-ℝ (x i) (real-ℕ N)))
    ( λ (m , Hm) →
      map-trunc-Prop
        ( λ (k , Hk) → (max-ℕ m k , bound m Hm k Hk))
        ( exists-leq-real-ℕ-ℝ (x (inr star))))
    ( exists-leq-real-ℕ-fin-sequence-ℝ n (λ i → x (inl i)))
  where
  bound :
    (m : ℕ) → ((i : Fin n) → leq-ℝ (x (inl i)) (real-ℕ m)) →
    (k : ℕ) → leq-ℝ (x (inr star)) (real-ℕ k) →
    (i : Fin (succ-ℕ n)) → leq-ℝ (x i) (real-ℕ (max-ℕ m k))
  bound m Hm k Hk (inl i) =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-real-ℕ (left-leq-max-ℕ m k))
      ( Hm i)
  bound m Hm k Hk (inr star) =
    transitive-leq-ℝ _ _ _
      ( preserves-leq-real-ℕ (right-leq-max-ℕ m k))
      ( Hk)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（段階 A の `exists-leq-real-ℕ-pair-ℝ` を有限個に広げたもの）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `foundation/existential-quantification`（`exists-structure`，`intro-exists`，`exists-structure-Prop`）．
