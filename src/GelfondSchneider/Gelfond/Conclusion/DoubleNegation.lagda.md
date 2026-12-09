# 結論（Vandermonde）：二重否定の補助

有限個の $\neg\neg$ をまとめる補題．

- `double-negation-Π-Fin`：$\prod_{i < n} \neg\neg P(i) \to \neg\neg \prod_{i < n} P(i)$（$n$ についての帰納法）．
- `double-negation-implication`：$(A \to \neg\neg B) \to \neg\neg(A \to B)$．

```agda
module GelfondSchneider.Gelfond.Conclusion.DoubleNegation where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.negation
open import foundation.double-negation

open import elementary-number-theory.natural-numbers

open import univalent-combinatorics.standard-finite-types
```

</details>

```agda
double-negation-implication :
  {l1 l2 : Level} {A : UU l1} {B : UU l2} → (A → ¬¬ B) → ¬¬ (A → B)
double-negation-implication f k =
  k (λ a → ex-falso (f a (λ b → k (λ _ → b))))

double-negation-Π-Fin :
  {l : Level} (n : ℕ) {P : Fin n → UU l} →
  ((i : Fin n) → ¬¬ (P i)) → ¬¬ ((i : Fin n) → P i)
double-negation-Π-Fin zero-ℕ H k = k (λ ())
double-negation-Π-Fin (succ-ℕ n) {P} H k =
  double-negation-Π-Fin n
    ( λ i → H (inl i))
    ( λ f → H (inr star) (λ x → k (extend f x)))
  where
  extend :
    ((i : Fin n) → P (inl i)) → P (inr star) → (i : Fin (succ-ℕ n)) → P i
  extend f x (inl i) = f i
  extend f x (inr star) = x
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（直観主義論理での $\neg\neg$ の標準的な性質）．
- agda-unimath のソース `foundation/double-negation.lagda.md`
  — `¬¬`，`map-double-negation`．
