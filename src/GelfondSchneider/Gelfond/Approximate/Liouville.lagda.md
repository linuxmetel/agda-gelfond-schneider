# 近似 Liouville

近似座標系 $\mathcal A$（次元 $d$，大きさ $U$，生成元の上界 $G$，誤差 $\eta \ge 0$）には近似 Liouville 定数 $c_0$ がある
（`is-approximate-liouville-constant-coordinate-system-ℂ`）：
$\lVert v\rVert_\infty \le X$，$2\lvert \mathrm{ev}\,v\rvert \ell \le 1$ なら $\lvert \mathrm{ev}\,v\rvert^d \le \ell\eta$（$\ell = (c_0(X+1))^{c_0}$）．
出力が入力の誤差によらず $\eta$ だけで決まるので，外挿の各段で値を「スナップ」でき，誤差が段ごとに増えていかない．

## 方針

$\lVert v\rVert_\infty \le X$，$\xi = \mathrm{ev}(v)$ とする．

1. `siegel-liouville-coordinate-data` で定数 $c$ と，各 $X$，$v$ について $q \ne 0$，$\lvert q_j\rvert \le (c(X+1))^c$，$\sum_j q_jv^j = 0$ を得る．
2. 線形性で $\sum_j q_j\mathrm{ev}(v^j) = \mathrm{ev}(0) = 0$．
3. `error-power-vector-approximate`（$a = dX$．$\lVert v\rVert_1 \le d\lVert v\rVert_\infty$）で $\lvert P(\xi)\rvert \le (d+1)\,(c(X+1))^c\,d\,Y_a^d\,\eta$．
4. `approximate-small-root-integer-polynomial-ℂ` を $m = d$，$B = (c(X+1))^c$，$K = \ell(X)$ に使う：$\lvert\xi\rvert^d \le 2\lvert P(\xi)\rvert$．
5. $Y_a \le U(d+1)(G+1)(X+1)$ なので，$c_1 := 2(d+1)^2U(G+1)$，$c_0 := c + c_1$ とすれば
   $\ell(X) = (c_0(X+1))^{c_0} \ge (c(X+1))^c(c_1(X+1))^{c_1}$ が $(d+1)(c(X+1))^c$ と $2(d+1)(c(X+1))^c dY_a^d$ の両方以上になる．

実装の注意：

- 線形性は補助モジュール `Liouville/Linearity`（生成元の列の上で述べた），
  自然数の不等式は `Liouville/Arithmetic` に置いた．
- $d = 0$ の場合を別に扱う必要はない：誤差の上界 $2(d+1)B_q\,d\,Y^d$ が $0$ になり，そのまま $\ell\eta$ 以下になる．
- $P(\xi) = \sum_j q_j\xi^j$ と $\Delta := \sum_j q_j\bigl(\mathrm{ev}(v^j) - \xi^j\bigr)$ について，線形性から $\Delta = -P(\xi)$．

```agda
module GelfondSchneider.Gelfond.Approximate.Liouville where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.unit-type
open import foundation.cartesian-product-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import group-theory.sums-of-finite-sequences-of-elements-abelian-groups

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Sums.Inequalities
  using
    ( leq-bound-sum-fin-sequence-ℝ
    ; triangle-inequality-sum-fin-sequence-ℂ
    ; leq-bound-sum-fin-sequence-ℕ)
open import GelfondSchneider.Gelfond.Liouville.SmallRoots
  using (leq-magnitude-complex-ℤ)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using (leq-max-Fin-ℕ)
open import GelfondSchneider.Gelfond.Approximate.SmallRoots
  using (approximate-small-root-integer-polynomial-ℂ)
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using (siegel-liouville-coordinate-data)
open import GelfondSchneider.Gelfond.Approximate.Errors
  using (error-power-vector-approximate)
open import GelfondSchneider.Gelfond.Approximate.Liouville.Linearity
open import GelfondSchneider.Gelfond.Approximate.Liouville.Arithmetic
```

</details>

## 実数の小さな補題

```agda
abstract
  mul-real-ℕ-approximate-liouville :
    (a b : ℕ) → real-ℕ a *ℝ real-ℕ b ＝ real-ℕ (a *ℕ b)
  mul-real-ℕ-approximate-liouville a b =
    mul-real-ℚ _ _ ∙ ap real-ℚ (mul-rational-ℕ a b)

  associate-mul-real-ℕ-approximate-liouville :
    (a b : ℕ) (η : ℝ lzero) →
    real-ℕ a *ℝ (real-ℕ b *ℝ η) ＝ real-ℕ (a *ℕ b) *ℝ η
  associate-mul-real-ℕ-approximate-liouville a b η =
    ( inv (associative-mul-ℝ (real-ℕ a) (real-ℕ b) η)) ∙
    ( ap (_*ℝ η) (mul-real-ℕ-approximate-liouville a b))
```

## ℓ¹ ノルムと sup ノルム

```agda
abstract
  leq-l1-norm-sup-norm-vector-coordinate-data :
    {k : ℕ} (𝒟 : coordinate-data k) (v : vector-coordinate-data 𝒟) (X : ℕ) →
    leq-ℕ (sup-norm-vector-coordinate-data 𝒟 v) X →
    leq-ℕ
      ( l1-norm-vector-coordinate-data 𝒟 v)
      ( dim-coordinate-data 𝒟 *ℕ X)
  leq-l1-norm-sup-norm-vector-coordinate-data 𝒟 v X H =
    transitive-leq-ℕ
      ( l1-norm-vector-coordinate-data 𝒟 v)
      ( dim-coordinate-data 𝒟 *ℕ sup-norm-vector-coordinate-data 𝒟 v)
      ( dim-coordinate-data 𝒟 *ℕ X)
      ( preserves-leq-right-mul-ℕ (dim-coordinate-data 𝒟)
        ( sup-norm-vector-coordinate-data 𝒟 v)
        ( X)
        ( H))
      ( leq-bound-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
        ( λ l → abs-ℤ (v l))
        ( sup-norm-vector-coordinate-data 𝒟 v)
        ( leq-max-Fin-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l))))
```

## 定数と評価

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} {η : ℝ lzero}
  (𝒜 : approximate-coordinate-system-ℂ k x η)
  (H0 : leq-ℝ zero-ℝ η)
  where

  private
    𝒟 : coordinate-data k
    𝒟 = data-approximate-coordinate-system-ℂ 𝒜

    d U G c : ℕ
    d = dim-approximate-coordinate-system-ℂ 𝒜
    U = size-approximate-coordinate-system-ℂ 𝒜
    G = generator-bound-approximate-coordinate-system-ℂ 𝒜
    c = pr1 (siegel-liouville-coordinate-data k 𝒟)

    η⁰⁺ : ℝ⁰⁺ lzero
    η⁰⁺ = (η , H0)

    ev : vector-approximate-coordinate-system-ℂ 𝒜 → ℂ lzero
    ev = ev-approximate-coordinate-system-ℂ 𝒜

    leq-one-size : leq-ℕ 1 U
    leq-one-size = star

  constant-approximate-liouville-coordinate-system-ℂ : ℕ
  constant-approximate-liouville-coordinate-system-ℂ =
    constant-approximate-liouville c d U G

  module _
    (X : ℕ) (v : vector-approximate-coordinate-system-ℂ 𝒜)
    (Hv : leq-ℕ (sup-norm-vector-coordinate-data 𝒟 v) X)
    where

    private
      siegel-v :
        Σ ( Fin (succ-ℕ d) → ℤ)
          ( λ q →
            ( Σ (Fin (succ-ℕ d)) (λ j → is-nonzero-ℤ (q j))) ×
            ( ( (j : Fin (succ-ℕ d)) →
                leq-ℕ (abs-ℤ (q j)) (liouville-bound-approximate c X)) ×
              ( (l : Fin d) →
                sum-ℤ
                  ( succ-ℕ d)
                  ( λ j →
                    mul-ℤ
                      ( power-vector-coordinate-data 𝒟 (nat-Fin (succ-ℕ d) j) v l)
                      ( q j)) ＝
                zero-ℤ)))
      siegel-v = pr2 (siegel-liouville-coordinate-data k 𝒟) X v Hv

      q : Fin (succ-ℕ d) → ℤ
      q = pr1 siegel-v

      Bq a Y N : ℕ
      Bq = liouville-bound-approximate c X
      a = d *ℕ X
      Y = power-error-base-approximate U G a
      N = Bq *ℕ (d *ℕ exp-ℕ Y d)

      ξ : ℂ lzero
      ξ = ev v

      n : Fin (succ-ℕ d) → ℕ
      n = nat-Fin (succ-ℕ d)

      ev-power : Fin (succ-ℕ d) → ℂ lzero
      ev-power j = ev (power-vector-coordinate-data 𝒟 (n j) v)

      δ : Fin (succ-ℕ d) → ℂ lzero
      δ j = add-ℂ (ev-power j) (neg-ℂ (power-ℂ₀ (n j) ξ))

      P Δ : ℂ lzero
      P = sum-ℂ₀ (succ-ℕ d) (λ j → mul-ℂ (complex-ℤ (q j)) (power-ℂ₀ (n j) ξ))
      Δ = sum-ℂ₀ (succ-ℕ d) (λ j → mul-ℂ (complex-ℤ (q j)) (δ j))
```

### $\Delta = -P(\xi)$

```agda
    abstract
      eq-neg-error-sum-approximate-liouville : Δ ＝ neg-ℂ P
      eq-neg-error-sum-approximate-liouville =
        ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
          ( succ-ℕ d)
          ( λ j →
            left-distributive-mul-add-Commutative-Ring commutative-ring-ℂ₀
              ( complex-ℤ (q j))
              ( ev-power j)
              ( neg-ℂ (power-ℂ₀ (n j) ξ)))) ∙
        ( inv
          ( interchange-add-sum-fin-sequence-type-Commutative-Ring
            ( commutative-ring-ℂ₀)
            ( succ-ℕ d)
            ( λ j → mul-ℂ (complex-ℤ (q j)) (ev-power j))
            ( λ j → mul-ℂ (complex-ℤ (q j)) (neg-ℂ (power-ℂ₀ (n j) ξ))))) ∙
        ( ap-add-Commutative-Ring commutative-ring-ℂ₀
          ( ev-vanishing-linear-combination-ℂ d
            ( generator-approximate-coordinate-system-ℂ 𝒜)
            ( succ-ℕ d)
            ( q)
            ( λ j → power-vector-coordinate-data 𝒟 (n j) v)
            ( pr2 (pr2 (pr2 siegel-v))))
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ d)
            ( λ j →
              right-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                ( complex-ℤ (q j))
                ( power-ℂ₀ (n j) ξ)))) ∙
        ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _) ∙
        ( inv
          ( distributive-neg-sum-fin-sequence-type-Ab
            ( ab-Commutative-Ring commutative-ring-ℂ₀)
            ( succ-ℕ d)
            ( λ j → mul-ℂ (complex-ℤ (q j)) (power-ℂ₀ (n j) ξ))))
```

### $\lvert P(\xi)\rvert \le (d+1)\,B_q\,d\,Y^d\,\eta$

```agda
    abstract
      leq-magnitude-error-term-approximate-liouville :
        (j : Fin (succ-ℕ d)) →
        leq-ℝ
          ( magnitude-ℂ (mul-ℂ (complex-ℤ (q j)) (δ j)))
          ( real-ℕ N *ℝ η)
      leq-magnitude-error-term-approximate-liouville j =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (associate-mul-real-ℕ-approximate-liouville Bq _ η))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-mul-ℝ⁰⁺
              ( nonnegative-magnitude-ℂ (complex-ℤ (q j)))
              ( nonnegative-real-ℕ Bq)
              ( nonnegative-magnitude-ℂ (δ j))
              ( mul-ℝ⁰⁺ (nonnegative-real-ℕ (d *ℕ exp-ℕ Y d)) η⁰⁺)
              ( leq-magnitude-complex-ℤ (q j) Bq (pr1 (pr2 (pr2 siegel-v)) j))
              ( transitive-leq-ℝ _ _ _
                ( preserves-leq-right-mul-ℝ⁰⁺ η⁰⁺
                  ( preserves-leq-real-ℕ
                    ( leq-mul-power-dimension-ℕ Y (n j) d
                      ( leq-one-power-error-base-approximate U G a leq-one-size)
                      ( upper-bound-nat-Fin d j))))
                ( error-power-vector-approximate k x η 𝒜 H0 v a
                  ( leq-l1-norm-sup-norm-vector-coordinate-data 𝒟 v X Hv)
                  ( n j))))
            ( leq-eq-ℝ
              ( distributive-magnitude-mul-ℂ (complex-ℤ (q j)) (δ j))))

      leq-magnitude-root-approximate-liouville :
        leq-ℝ
          ( magnitude-ℂ P)
          ( real-ℕ (succ-ℕ d *ℕ N) *ℝ η)
      leq-magnitude-root-approximate-liouville =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( associate-mul-real-ℕ-approximate-liouville (succ-ℕ d) N η))
          ( transitive-leq-ℝ _ _ _
            ( leq-bound-sum-fin-sequence-ℝ (succ-ℕ d)
              ( λ j → magnitude-ℂ (mul-ℂ (complex-ℤ (q j)) (δ j)))
              ( real-ℕ N *ℝ η)
              ( leq-magnitude-error-term-approximate-liouville))
            ( transitive-leq-ℝ _ _ _
              ( triangle-inequality-sum-fin-sequence-ℂ (succ-ℕ d)
                ( λ j → mul-ℂ (complex-ℤ (q j)) (δ j)))
              ( leq-eq-ℝ
                ( ( inv (magnitude-neg-ℂ P)) ∙
                  ( ap magnitude-ℂ
                    ( inv eq-neg-error-sum-approximate-liouville))))))
```

### $\lvert\xi\rvert^d \le \ell\eta$

```agda
    abstract
      leq-power-magnitude-approximate-liouville :
        leq-ℝ
          ( real-ℕ 2 *ℝ
            ( magnitude-ℂ ξ *ℝ
              real-ℕ
                ( liouville-bound-approximate
                  ( constant-approximate-liouville-coordinate-system-ℂ)
                  ( X))))
          ( one-ℝ) →
        leq-ℝ
          ( power-ℝ d (magnitude-ℂ ξ))
          ( real-ℕ
              ( liouville-bound-approximate
                ( constant-approximate-liouville-coordinate-system-ℂ)
                ( X)) *ℝ
            η)
      leq-power-magnitude-approximate-liouville S =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-right-mul-ℝ⁰⁺ η⁰⁺
            ( preserves-leq-real-ℕ
              ( leq-error-bound-approximate-liouville d U G leq-one-size c X)))
          ( transitive-leq-ℝ _ _ _
            ( leq-eq-ℝ
              ( associate-mul-real-ℕ-approximate-liouville 2
                ( succ-ℕ d *ℕ N)
                ( η)))
            ( transitive-leq-ℝ _ _ _
              ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ 2)
                ( leq-magnitude-root-approximate-liouville))
              ( approximate-small-root-integer-polynomial-ℂ d Bq
                ( liouville-bound-approximate
                  ( constant-approximate-liouville-coordinate-system-ℂ)
                  ( X))
                ( q)
                ( ξ)
                ( pr1 (pr2 siegel-v))
                ( pr1 (pr2 (pr2 siegel-v)))
                ( leq-one-liouville-bound-approximate-liouville d U G
                  ( leq-one-size)
                  ( c)
                  ( X))
                ( leq-dim-solution-bound-approximate-liouville d U G
                  ( leq-one-size)
                  ( c)
                  ( X))
                ( S))))
```

## 近似 Liouville 定数

```agda
opaque
  approximate-liouville-coordinate-system-ℂ :
    (k : ℕ) (x : Fin k → ℂ lzero) (η : ℝ lzero)
    (𝒜 : approximate-coordinate-system-ℂ k x η) →
    leq-ℝ zero-ℝ η →
    Σ ℕ (is-approximate-liouville-constant-coordinate-system-ℂ 𝒜)
  approximate-liouville-coordinate-system-ℂ k x η 𝒜 H0 =
    ( constant-approximate-liouville-coordinate-system-ℂ 𝒜 H0 ,
      leq-power-magnitude-approximate-liouville 𝒜 H0)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）．
- 段階 A の `Gelfond/Liouville`，`Liouville/Arithmetic` — Siegel による零化多項式と定数（自前の構成）．
  ここでは $\Delta = -P(\xi)$ による誤差の評価と，定数 $c_0 = c + c_1$ の取り方（`Liouville/Arithmetic`）を加えた．
- 対応する文献版：P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*,
  Compositio Math. **28** (1974), 163–178, Theorem 3 の証明 pp. 171–174（近似値と Liouville によるスナップ）（未確認）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-mul-ℝ⁰⁺`，`preserves-leq-left-mul-ℝ⁰⁺`，
  `preserves-leq-right-mul-ℝ⁰⁺`），
  `group-theory/sums-of-finite-sequences-of-elements-abelian-groups`（`distributive-neg-sum-fin-sequence-type-Ab`），
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`（`interchange-add-sum-fin-sequence-type-Commutative-Ring`）．
