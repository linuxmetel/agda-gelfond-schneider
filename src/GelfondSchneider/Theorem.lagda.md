# Gelfond–Schneider の定理

> $E$ を複素指数函数とする（`is-exponential-function-ℂ E`）．$\lambda, \beta \in \mathbb{C}$ が次を満たすとする．
> - $\lambda \neq 0$
> - $E(\lambda)$ は代数的数
> - $\beta$ は代数的数で，有理数ではない
>
> このとき $E(\beta\lambda)$ は超越数である．

$\alpha = E(\lambda)$ とおくと $\alpha^\beta = E(\beta\lambda)$ になる．複素対数の分枝は選ばなくてよい．

これは段階 A の形（STRUCTURE.md §1）で，仮定はなるべく弱い否定の形で書き，結論は否定形の超越性（`is-transcendental-ℂ`）にする．
仮定の「$\lambda \neq 0$」「$\beta \notin \mathbb{Q}$」が否定の形で書けるのは，目標が否定形だからである．

証明の本体は，核の定理 `gelfond-core`（`Gelfond/Core`）にまとめた．ここでは核の定理から主定理を出す．

- $f(E(\beta\lambda)) = 0 \Rightarrow f = 0$：$f = 0$ は決定可能（`has-decidable-equality-integer-polynomial`）なので，$f \ne 0$ から $\bot$ を出せばよい．
- 目標が $\bot$ になったので，$E(\lambda)$ と $\beta$ が代数的であることの ∃ を外してよい（`elim-exists`）．
- $\neg(\lambda = 0)$ から $\neg\neg(\lambda \mathrel{\#} 0)$（`is-tight-apartness-relation-ℂ`）．目標が $\bot$ なので $\neg\neg$ も外せる．
- $\beta \notin \mathbb{Q}$ は `is-rational-ℂ` の否定から各 $q$ についての否定に直す．

これで `gelfond-core` の仮定がすべてそろう．

```agda
module GelfondSchneider.Theorem where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.negation
open import foundation.double-negation
open import foundation.coproduct-types
open import foundation.dependent-pair-types
open import foundation.empty-types
open import foundation.existential-quantification

open import elementary-number-theory.rational-numbers

open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.nonzero-complex-numbers

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Polynomials.DecidableEquality
open import GelfondSchneider.Gelfond.Core
```

</details>

## 仮定の形を直す補題

$\neg(z = 0)$ から $\neg\neg(z \mathrel{\#} 0)$：アパートネスが tight であることの対偶．

```agda
double-negation-is-nonzero-ℂ :
  (z : ℂ lzero) → ¬ (z ＝ zero-ℂ) → ¬¬ (is-nonzero-ℂ z)
double-negation-is-nonzero-ℂ z H K =
  H (is-tight-apartness-relation-ℂ lzero z zero-ℂ K)
```

$\neg(\beta \in \mathbb{Q})$ から，各有理数 $q$ について $\beta \ne q$．

```agda
not-eq-rational-not-is-rational-ℂ :
  (β : ℂ lzero) → ¬ (is-rational-ℂ β) →
  (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q))
not-eq-rational-not-is-rational-ℂ β H q e = H (intro-exists q (inv e))
```

## $f \ne 0$ かつ $f(E(\beta\lambda)) = 0$ なら矛盾

`gelfond-core` は `opaque` なので，ここでの型検査でその定義は展開されない．

```agda
empty-root-gelfond-schneider :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  ¬ (λ' ＝ zero-ℂ) →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ¬ (is-rational-ℂ β) →
  (fγ : integer-polynomial 1) →
  is-nonzero-integer-polynomial-one-variable fγ →
  is-root-integer-polynomial-ℂ fγ (E (mul-ℂ β λ')) →
  empty
empty-root-gelfond-schneider
  E H-E λ' β H-λ A-α A-β H-β fγ Hfγ Rγ =
  elim-exists empty-Prop
    ( λ fα (Hfα , Rα) →
      elim-exists empty-Prop
        ( λ fβ (Hfβ , Rβ) →
          double-negation-is-nonzero-ℂ λ' H-λ
            ( λ H-λ# →
              gelfond-core E H-E λ' β H-λ#
                ( not-eq-rational-not-is-rational-ℂ β H-β)
                fα fβ fγ Hfα Rα Hfβ Rβ Hfγ Rγ))
        ( A-β))
    ( A-α)
```

## 主定理

```agda
gelfond-schneider :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  ¬ (λ' ＝ zero-ℂ) →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ¬ (is-rational-ℂ β) →
  is-transcendental-ℂ (E (mul-ℂ β λ'))
gelfond-schneider E H-E λ' β H-λ A-α A-β H-β f R
  with
  has-decidable-equality-integer-polynomial 1 f (zero-integer-polynomial 1)
... | inl e = e
... | inr ne =
  ex-falso
    ( empty-root-gelfond-schneider E H-E λ' β H-λ A-α A-β H-β f ne R)
```

## 参考文献

- 定理の主張：A. Baker, *Transcendental Number Theory*（Cambridge University Press, 1975）, Ch. 2, Theorem 2.1（未確認：番号は未確認）．
- 対数を $\lambda$ で与えて分枝を避ける述べ方は，「$\mathbb{Q}$ 上一次独立な代数的数の対数は $\overline{\mathbb{Q}}$ 上でも一次独立」という形（Baker の定理の $n = 2$ の場合）にならったもの．
  M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*（Springer, 2000）, Ch. 1（未確認）．
- 核の定理からの導出は自前の構成で，特定の文献には依っていない（仮定の形を直して主定理を出すだけの論理的な変形）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  - `complex-numbers/apartness-complex-numbers` — `is-tight-apartness-relation-ℂ`（`double-negation-is-nonzero-ℂ` に使用）．
  - `complex-numbers/nonzero-complex-numbers` — `is-nonzero-ℂ z` が `apart-ℂ z zero-ℂ` であること．
  - `foundation/existential-quantification` — `elim-exists`，`intro-exists`（`empty-root-gelfond-schneider`，`not-eq-rational-not-is-rational-ℂ` に使用）．
