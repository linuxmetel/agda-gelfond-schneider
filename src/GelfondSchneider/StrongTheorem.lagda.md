# Gelfond–Schneider の定理（肯定形）

> $E$ を複素指数函数とする（`is-exponential-function-ℂ E`）．$\lambda, \beta \in \mathbb{C}$ が次を満たすとする．
> - $\lambda$ は $0$ から離れている（$\lambda \mathrel{\#} 0$）
> - $E(\lambda)$ は代数的数
> - $\beta$ は代数的数で，すべての有理数から離れている
>
> このとき，$0$ でない整数係数多項式 $f$ について $f(E(\beta\lambda))$ は $0$ から離れている（`is-strongly-transcendental-ℂ`）．

これは段階 B の形（STRUCTURE.md §1）で，結論を**肯定形**にしたものである．
肯定形の結論を構成的に導くには，仮定も肯定形にしておく必要がある．

- $\lambda \neq 0$ の代わりに，$\lambda$ が $0$ から離れていること（`is-nonzero-ℂ`）．
- $\beta \notin \mathbb{Q}$ の代わりに，$\beta$ がすべての有理数から離れていること．

肯定形の仮定は否定形の仮定を導くので，この定理から段階 A の同じ仮定の下での結論（`gelfond-schneider`）がすぐ出るわけではない．
段階 A のほうが仮定が弱いぶん，結論も弱い．この二つは別々の命題として扱う．

## 方針

核の定理の近似版 `gelfond-core-approximate`（`Gelfond.Approximate.Core`）と実数の位置づけから出す．
目標 $f(\gamma) \mathrel{\#}_{\mathrm{HF}} 0$（`is-strongly-transcendental-ℂ` の展開）は命題なので，仮定の ∃ はすべて外せる．

1. $f$ と $f \ne 0$ を取る．代数的であることから $f_\alpha, f_\beta$（`is-nonzero-integer-polynomial-one-variable`，
   `is-root-integer-polynomial-ℂ` と定義により一致する）．
2. $\Lambda$：`exists-leq-real-ℕ-four-ℝ`（`StrongTheorem/Real`．`exists-leq-real-ℕ-pair-ℝ` を二回使い，大きいほうを取る）
   で $\lvert\lambda\rvert, \lvert\beta\rvert, \lvert E(\lambda)\rvert, \lvert E(\beta\lambda)\rvert \le \Lambda$．
3. $s$：$\lambda \mathrel{\#} 0$ から `is-positive-magnitude-is-nonzero-ℂ`（unimath `complex-numbers.nonzero-complex-numbers`），
   `exists-leq-one-mul-real-ℕ-is-positive-ℝ`（`StrongTheorem/Real`）で $1 \le s\lvert\lambda\rvert$．
4. $\beta \mathrel{\#} q \Rightarrow \neg(\beta = q)$（アパートネスの非反射性 `antireflexive-apart-ℂ`）．
5. `gelfond-core-approximate` で $Q$．`is-positive-not-le-one-mul-real-succ-ℕ-ℝ`（`StrongTheorem/Real`．
   `is-located-le-ℝ` を $(Q+1)\lvert f(\gamma)\rvert$ と $0 < 1$ に使う）で $0 < \lvert f(\gamma)\rvert$．
   `is-nonzero-is-positive-magnitude-ℂ` で `is-nonzero-ℂ`，`apart-heyting-field-iff-apart-ℂ`（`Transcendence.Complex`）で
   Heyting 体のアパートネスに移す．Heyting 体 `heyting-field-ℂ lzero` の $0$ は `zero-ℂ` と定義的には一致しないので，
   `eq-zero-heyting-field-ℂ`（同じく `Transcendence.Complex`）で移す．
   `gelfond-core-approximate` の `ev-integer-polynomial-ℂ f z`（`Gelfond.Approximate.Definitions`）は，目標に出てくる値と定義により一致する．

`gelfond-core-approximate` は `opaque` なので，ここでの型検査でその証明は展開されない（STRUCTURE.md §3）．

```agda
module GelfondSchneider.StrongTheorem where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.dependent-pair-types
open import foundation.propositions
open import foundation.negation
open import foundation.existential-quantification
open import foundation.logical-equivalences

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.rational-numbers

open import commutative-algebra.heyting-fields

open import real-numbers.rational-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.nonzero-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
  using (ev-integer-polynomial-ℂ)
open import GelfondSchneider.Analysis.Exponential.Definitions

open import GelfondSchneider.Transcendence.Complex
  using (apart-heyting-field-iff-apart-ℂ ; eq-zero-heyting-field-ℂ)
open import GelfondSchneider.StrongTheorem.Real
  using
    ( exists-leq-real-ℕ-four-ℝ
    ; exists-leq-one-mul-real-ℕ-is-positive-ℝ
    ; is-positive-not-le-one-mul-real-succ-ℕ-ℝ)
open import GelfondSchneider.Gelfond.Approximate.Core
  using (gelfond-core-approximate)
```

</details>

## 仮定の形を直す補題

$\beta$ がすべての有理数から離れているなら，各有理数 $q$ について $\beta \ne q$（アパートネスの非反射性）．

```agda
not-eq-rational-apart-rational-ℂ :
  (β : ℂ lzero) →
  ((q : ℚ) → type-Prop (apart-prop-ℂ β (complex-ℝ (real-ℚ q)))) →
  (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q))
not-eq-rational-apart-rational-ℂ β H q e =
  antireflexive-apart-ℂ
    ( complex-ℝ (real-ℚ q))
    ( tr (λ z → apart-ℂ z (complex-ℝ (real-ℚ q))) e (H q))
```

## $\lvert f(E(\beta\lambda))\rvert > 0$

```agda
is-positive-magnitude-ev-gelfond-schneider-strong :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  is-nonzero-ℂ λ' →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ((q : ℚ) → type-Prop (apart-prop-ℂ β (complex-ℝ (real-ℚ q)))) →
  (f : integer-polynomial 1) →
  is-nonzero-integer-polynomial-one-variable f →
  is-positive-ℝ (magnitude-ℂ (ev-integer-polynomial-ℂ f (E (mul-ℂ β λ'))))
is-positive-magnitude-ev-gelfond-schneider-strong
  E H-E λ' β H-λ A-α A-β H-β f Hf =
  elim-exists P
    ( λ fα (Hfα , Rα) →
      elim-exists P
        ( λ fβ (Hfβ , Rβ) →
          elim-exists P
            ( λ Λ ((λ≤Λ , β≤Λ) , (α≤Λ , γ≤Λ)) →
              elim-exists P
                ( λ s 1≤sλ →
                  elim-exists P
                    ( λ Q H-Q →
                      is-positive-not-le-one-mul-real-succ-ℕ-ℝ Q
                        ( magnitude-ℂ fγ)
                        ( is-nonnegative-real-ℝ⁰⁺ (nonnegative-magnitude-ℂ fγ))
                        ( H-Q))
                    ( gelfond-core-approximate E H-E λ' β
                      ( not-eq-rational-apart-rational-ℂ β H-β)
                      fα fβ f Hfα Rα Hfβ Rβ Hf Λ s
                      λ≤Λ β≤Λ α≤Λ γ≤Λ 1≤sλ))
                ( exists-leq-one-mul-real-ℕ-is-positive-ℝ
                  ( magnitude-ℂ λ')
                  ( is-positive-magnitude-is-nonzero-ℂ λ' H-λ)))
            ( exists-leq-real-ℕ-four-ℝ
              ( magnitude-ℂ λ')
              ( magnitude-ℂ β)
              ( magnitude-ℂ (E λ'))
              ( magnitude-ℂ (E (mul-ℂ β λ')))))
        ( A-β))
    ( A-α)
  where
  fγ : ℂ lzero
  fγ = ev-integer-polynomial-ℂ f (E (mul-ℂ β λ'))
  P : Prop lzero
  P = is-positive-prop-ℝ (magnitude-ℂ fγ)
```

## 主定理

```agda
gelfond-schneider-strong :
  (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
  (λ' β : ℂ lzero) →
  is-nonzero-ℂ λ' →
  is-algebraic-ℂ (E λ') →
  is-algebraic-ℂ β →
  ((q : ℚ) → type-Prop (apart-prop-ℂ β (complex-ℝ (real-ℚ q)))) →
  is-strongly-transcendental-ℂ (E (mul-ℂ β λ'))
gelfond-schneider-strong E H-E λ' β H-λ A-α A-β H-β f Hf =
  backward-implication
    ( apart-heyting-field-iff-apart-ℂ
      ( ev-integer-polynomial-ℂ f (E (mul-ℂ β λ')))
      ( zero-Heyting-Field (heyting-field-ℂ lzero)))
    ( tr
      ( apart-ℂ (ev-integer-polynomial-ℂ f (E (mul-ℂ β λ'))))
      ( inv eq-zero-heyting-field-ℂ)
      ( is-nonzero-is-positive-magnitude-ℂ
        ( ev-integer-polynomial-ℂ f (E (mul-ℂ β λ')))
        ( is-positive-magnitude-ev-gelfond-schneider-strong
          E H-E λ' β H-λ A-α A-β H-β f Hf)))
```

## 参考文献

- 定理の主張の形は，段階 A の `gelfond-schneider`（`GelfondSchneider.Theorem`）の参考文献を参照．
- 組み立ての順序は自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.1．`gelfond-core-approximate` から，
  仮定の形を直し位置づけで $\lvert f(\gamma)\rvert > 0$ を出すだけの変形）．
  文献（P. L. Cijsouw 1974，M. Waldschmidt 1978）は代数学の基本定理を使う別の経路を取る（未確認）．
- `Transcendence.Complex` — `apart-heyting-field-iff-apart-ℂ`，`eq-zero-heyting-field-ℂ`（`gelfond-schneider-strong`）．
- 補助モジュール `StrongTheorem/Real`（実数の補題 `exists-leq-real-ℕ-four-ℝ`，`exists-leq-one-mul-real-ℕ-is-positive-ℝ`，
  `is-positive-not-le-one-mul-real-succ-ℕ-ℝ`）．その参考文献の節を参照．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  - `complex-numbers/nonzero-complex-numbers` — `is-nonzero-is-positive-magnitude-ℂ`，`is-positive-magnitude-is-nonzero-ℂ`
    （`gelfond-schneider-strong`，`is-positive-magnitude-ev-gelfond-schneider-strong`）．
  - `complex-numbers/apartness-complex-numbers` — `antireflexive-apart-ℂ`（`not-eq-rational-apart-rational-ℂ`）．
  - `complex-numbers/magnitude-complex-numbers` — `magnitude-ℂ z = real-ℝ⁰⁺ (nonnegative-magnitude-ℂ z)`
    （`is-positive-magnitude-ev-gelfond-schneider-strong`）．
  - `foundation/existential-quantification` — `elim-exists`（`is-positive-magnitude-ev-gelfond-schneider-strong`）．
