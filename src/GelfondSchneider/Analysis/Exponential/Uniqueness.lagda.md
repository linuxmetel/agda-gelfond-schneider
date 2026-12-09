# 複素指数函数の一意性

`is-exponential-function-ℂ`（`GelfondSchneider.Analysis.Exponential.Definitions`）を満たす函数は，各点で値が一致する．

方針：同じ列の二つの極限 $w, w'$ について，任意の $\varepsilon$ で $\lvert w - w'\rvert \leq 2\varepsilon$ となるので $w = w'$．
実際には実部と虚部に分けて示す．$\lvert \operatorname{Re} u \rvert \leq \lvert u \rvert$，$\lvert \operatorname{Im} u \rvert \leq \lvert u \rvert$ から，
実部（虚部）どうしは実数の距離空間 `metric-space-ℝ` で任意の $d \in \mathbb{Q}^+$ について $d$-近傍にあり，
距離空間の外延性 `eq-sim-Metric-Space` によって等しい．

```agda
module GelfondSchneider.Analysis.Exponential.Uniqueness where
```

<details><summary>Imports</summary>

```agda
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Magnitude

open import foundation.universe-levels
open import foundation.identity-types
open import foundation.dependent-pair-types
open import foundation.propositions
open import foundation.existential-quantification
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.addition-positive-rational-numbers
open import elementary-number-theory.strict-inequality-positive-rational-numbers

open import metric-spaces.metric-spaces

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.squares-real-numbers
open import real-numbers.square-roots-nonnegative-real-numbers
open import real-numbers.distance-real-numbers
open import real-numbers.metric-space-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.magnitude-complex-numbers
```

</details>

## 実部・虚部の絶対値は絶対値で抑えられる

`leq-abs-re-magnitude-ℂ`，`leq-abs-im-magnitude-ℂ` は `GelfondSchneider.Analysis.Magnitude` にある．

## 差の絶対値が小さければ，実部・虚部は近傍にある

```agda
abstract
  neighborhood-re-leq-magnitude-diff-ℂ :
    {l : Level} (ε : ℚ⁺) (u v : ℂ l) →
    leq-ℝ (magnitude-ℂ (add-ℂ u (neg-ℂ v))) (real-ℚ⁺ ε) →
    neighborhood-ℝ l ε (re-ℂ u) (re-ℂ v)
  neighborhood-re-leq-magnitude-diff-ℂ ε u v H =
    neighborhood-dist-ℝ ε (re-ℂ u) (re-ℂ v)
      ( transitive-leq-ℝ
        ( dist-ℝ (re-ℂ u) (re-ℂ v))
        ( magnitude-ℂ (add-ℂ u (neg-ℂ v)))
        ( real-ℚ⁺ ε)
        ( H)
        ( leq-abs-re-magnitude-ℂ (add-ℂ u (neg-ℂ v))))

  neighborhood-im-leq-magnitude-diff-ℂ :
    {l : Level} (ε : ℚ⁺) (u v : ℂ l) →
    leq-ℝ (magnitude-ℂ (add-ℂ u (neg-ℂ v))) (real-ℚ⁺ ε) →
    neighborhood-ℝ l ε (im-ℂ u) (im-ℂ v)
  neighborhood-im-leq-magnitude-diff-ℂ ε u v H =
    neighborhood-dist-ℝ ε (im-ℂ u) (im-ℂ v)
      ( transitive-leq-ℝ
        ( dist-ℝ (im-ℂ u) (im-ℂ v))
        ( magnitude-ℂ (add-ℂ u (neg-ℂ v)))
        ( real-ℚ⁺ ε)
        ( H)
        ( leq-abs-im-magnitude-ℂ (add-ℂ u (neg-ℂ v))))
```

## 複素数列の極限の一意性

列 $s$ の極限であることを，`is-limit-partial-sum-exp-prop-ℂ` と同じ形で書く．

```agda
is-limit-magnitude-prop-sequence-ℂ :
  {l : Level} → (ℕ → ℂ l) → ℂ l → Prop l
is-limit-magnitude-prop-sequence-ℂ {l} s w =
  Π-Prop ℚ⁺
    ( λ ε →
      ∃ ℕ
        ( λ N →
          Π-Prop ℕ
            ( λ n →
              hom-Prop
                ( leq-ℕ-Prop N n)
                ( leq-prop-ℝ
                  ( magnitude-ℂ (add-ℂ w (neg-ℂ (s n))))
                  ( real-ℚ⁺ ε)))))

is-limit-magnitude-sequence-ℂ :
  {l : Level} → (ℕ → ℂ l) → ℂ l → UU l
is-limit-magnitude-sequence-ℂ s w =
  type-Prop (is-limit-magnitude-prop-sequence-ℂ s w)

module _
  {l : Level} (p : ℂ l → ℝ l)
  ( bound-p :
    (ε : ℚ⁺) (u v : ℂ l) →
    leq-ℝ (magnitude-ℂ (add-ℂ u (neg-ℂ v))) (real-ℚ⁺ ε) →
    neighborhood-ℝ l ε (p u) (p v))
  (s : ℕ → ℂ l) (w w' : ℂ l)
  (H : is-limit-magnitude-sequence-ℂ s w)
  (H' : is-limit-magnitude-sequence-ℂ s w')
  where

  abstract
    eq-component-limit-sequence-ℂ : p w ＝ p w'
    eq-component-limit-sequence-ℂ =
      eq-sim-Metric-Space (metric-space-ℝ l) (p w) (p w') neighborhood-all
      where
      neighborhood-all :
        (d : ℚ⁺) → neighborhood-ℝ l d (p w) (p w')
      neighborhood-all d =
        elim-exists
          ( neighborhood-prop-ℝ l d (p w) (p w'))
          ( λ N K →
            elim-exists
              ( neighborhood-prop-ℝ l d (p w) (p w'))
              ( λ N' K' →
                monotonic-neighborhood-ℝ (p w) (p w') (q +ℚ⁺ q) d q+q<d
                  ( triangular-neighborhood-Metric-Space
                    ( metric-space-ℝ l)
                    ( p w)
                    ( p (s (max-ℕ N N')))
                    ( p w')
                    ( q)
                    ( q)
                    ( symmetric-neighborhood-Metric-Space
                      ( metric-space-ℝ l)
                      ( q)
                      ( p w')
                      ( p (s (max-ℕ N N')))
                      ( bound-p q w' (s (max-ℕ N N'))
                        ( K' (max-ℕ N N') (right-leq-max-ℕ N N'))))
                    ( bound-p q w (s (max-ℕ N N'))
                      ( K (max-ℕ N N') (left-leq-max-ℕ N N')))))
              ( H' q))
          ( H q)
        where
        q : ℚ⁺
        q = pr1 (bound-double-le-ℚ⁺ d)
        q+q<d : le-ℚ⁺ (q +ℚ⁺ q) d
        q+q<d = pr2 (bound-double-le-ℚ⁺ d)

abstract
  eq-limit-sequence-ℂ :
    {l : Level} (s : ℕ → ℂ l) (w w' : ℂ l) →
    is-limit-magnitude-sequence-ℂ s w →
    is-limit-magnitude-sequence-ℂ s w' →
    w ＝ w'
  eq-limit-sequence-ℂ s w w' H H' =
    eq-ℂ
      ( eq-component-limit-sequence-ℂ re-ℂ
        ( neighborhood-re-leq-magnitude-diff-ℂ) s w w' H H')
      ( eq-component-limit-sequence-ℂ im-ℂ
        ( neighborhood-im-leq-magnitude-diff-ℂ) s w w' H H')
```

## 指数函数の一意性

```agda
unique-exponential-function-ℂ :
  (E E' : ℂ lzero → ℂ lzero) →
  is-exponential-function-ℂ E → is-exponential-function-ℂ E' →
  (z : ℂ lzero) → E z ＝ E' z
unique-exponential-function-ℂ E E' H H' z =
  eq-limit-sequence-ℂ (partial-sum-exp-ℂ z) (E z) (E' z) (H z) (H' z)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（距離空間での極限の一意性という標準的な議論を，実部と虚部に分けて ℝ の距離空間で行った）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  - `complex-numbers/magnitude-complex-numbers.lagda.md` — `magnitude-ℂ` の定義（$\sqrt{a^2+b^2}$）．`leq-abs-re-magnitude-ℂ`，`leq-abs-im-magnitude-ℂ` で使用（この二つは `GelfondSchneider.Analysis.Magnitude` に移した）．
  - `real-numbers/absolute-value-real-numbers.lagda.md`「The absolute value of `x` is the square root of `x²`」— `leq-abs-sqrt-square-ℝ`．
  - `real-numbers/square-roots-nonnegative-real-numbers.lagda.md` — `preserves-leq-sqrt-ℝ⁰⁺`．
  - `real-numbers/distance-real-numbers.lagda.md` — `neighborhood-dist-ℝ`（`neighborhood-*-leq-magnitude-diff-ℂ` で使用）．
  - `real-numbers/metric-space-of-real-numbers.lagda.md` — `metric-space-ℝ`，`monotonic-neighborhood-ℝ`．
  - `metric-spaces/metric-spaces.lagda.md` — `triangular-neighborhood-Metric-Space`，`eq-sim-Metric-Space`（`eq-component-limit-sequence-ℂ` で使用）．
  - `elementary-number-theory/addition-positive-rational-numbers.lagda.md` — `bound-double-le-ℚ⁺`（$q + q < d$ となる $q$）．
