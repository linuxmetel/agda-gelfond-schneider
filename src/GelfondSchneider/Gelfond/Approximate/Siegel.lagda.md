# Siegel の補題の適用（段階 B）

座標の上では段階 A と同じ方程式が厳密に解け，値には誤差が残る．
ここでは，係数 $p$ を作る段（`siegel-auxiliary-coordinate-data`，整数のデータだけ）と，
それから最初の段 $(\mathrm{II}')^\Delta_N$ を得る段（`approximately-vanishes-siegel-approximate`）を示す．

## 方針

1. **データの Siegel**（`Siegel/Data`）：段階 A の `Gelfond.Siegel` の整数の部分（未知数 $p(a,b)$，方程式 $(t,h,l)$，
   `siegel-condition-auxiliary`）をデータの上でやり直す．係数の上界は任意の $A$（$A_0 \le A$，$1 \le A$），解の上界は $B := nA$．
   ここでは $A := \mathrm{bound}(U,L,T,H)$ とし，$A_0 \le A$ は `bound-coefficient-auxiliary-coordinate-data`，
   $A \ge 1$ は `leq-one-bound-coefficient-auxiliary`（$U \ge 1$ は `size-coordinate-data` が `succ-ℕ` の形なので `star`）．
   $W(t,h) = 0$ は値を経由せず，整数の和の等式（Fubini）で直接示す．
2. **基底の場合**（補助は `Siegel/Base`）：`error-vector-auxiliary-approximate` を $(T, H)$ で使い，$W = 0$ から $\mathrm{ev}(W) = 0$，
   $D_{t,h} \ge 1$ で $\Delta\lvert F_t(h)\rvert \le \Delta D_{t,h}\lvert F_t(h)\rvert \le \Delta nB\,\mathrm{Err}\,\eta \le 1$．

```agda
module GelfondSchneider.Gelfond.Approximate.Siegel where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.transport-along-identifications
open import foundation.function-extensionality
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using (eq-mul-real-ℕ ; magnitude-mul-complex-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Siegel.Data
  using (siegel-auxiliary-bound-coordinate-data)
open import GelfondSchneider.Gelfond.Approximate.Siegel.Base
open import GelfondSchneider.Gelfond.Approximate.Precision.Monotonicity
  using (leq-one-bound-coefficient-auxiliary)
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using (bound-coefficient-auxiliary-coordinate-data)
open import GelfondSchneider.Gelfond.Approximate.Errors
  using (error-vector-auxiliary-approximate)
```

</details>

## データの Siegel

段階 A の `siegel-auxiliary-ℂ` の整数の部分．$1 \le T$，$1 \le H$，$2dTH \le (L+1)^2$ なら，$p \ne 0$，
$\lvert p\rvert \le n\cdot\mathrm{bound}(U,L,T,H)$ で，$t<T$，$h<H$ のすべてで $W(t,h) = 0$（ベクトルとして）となるものがある．

上界を $nA_0$ ではなく $n\cdot\mathrm{bound}(U,L,T,H)$ にしてある．
近似座標系では $\mathrm{ev}(w(0,0,0,0)) = 1$ が言えず（$\mathrm{ev}(u\cdot u)$ は $1$ に誤差つきでしか等しくない），
$A_0 \ge 1$ が出ない．$A := \mathrm{bound} \ge \max(A_0, 1)$（$U \ge 1$）を Siegel の係数の上界に，$B := nA$ を解の上界に使えば，
段階 A と同じ算術で条件 $(nAB+1)^{dTH} < (B+1)^n$ が出る．
これは `parameters-gelfond` の $B$ と同じ式なので，核の定理 `gelfond-core-approximate` で $A_0$ の上界を経由しなくて済む．
データだけの命題なので，近似座標系も $\mathrm{ev}$ も出てこない．

```agda
opaque
  siegel-auxiliary-coordinate-data :
    (𝒟 : coordinate-data 3) (L T H : ℕ) → leq-ℕ 1 T → leq-ℕ 1 H →
    leq-ℕ
      ( 2 *ℕ (dim-coordinate-data 𝒟 *ℕ (T *ℕ H)))
      ( number-of-unknowns-auxiliary L) →
    Σ ( coefficient-auxiliary L)
      ( λ p →
        ( Σ ( Fin (succ-ℕ L))
            ( λ a → Σ (Fin (succ-ℕ L)) (λ b → is-nonzero-ℤ (p a b)))) ×
        ( ( (a b : Fin (succ-ℕ L)) →
            leq-ℕ
              ( abs-ℤ (p a b))
              ( number-of-unknowns-auxiliary L *ℕ
                bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H)) ×
          ( (t h : ℕ) → le-ℕ t T → le-ℕ h H →
            (l : Fin (dim-coordinate-data 𝒟)) →
            vector-auxiliary-coordinate-data 𝒟 L p t h l ＝ zero-ℤ)))
  siegel-auxiliary-coordinate-data 𝒟 L T H _ _ Hm =
    siegel-auxiliary-bound-coordinate-data 𝒟 L T H
      ( bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H)
      ( leq-one-bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H star)
      ( bound-coefficient-auxiliary-coordinate-data 𝒟 L T H)
      ( Hm)
```

## 基底の場合 $(\mathrm{II}')^{\Delta}$

$t<T$，$h<H$ で $W(t,h) = 0$，$\lvert p\rvert \le B$，$\Delta\,nB\,\mathrm{Err}(T,H)\,\eta \le 1$ なら $(\mathrm{II}')^{\Delta}$（範囲 $T, H$）．

証明：$W(t,h) = 0$ なので $\mathrm{ev}(W) = 0$．`error-vector-auxiliary-approximate` から
$D_{t,h}\lvert F_t(h)\rvert = \lvert 0 - D_{t,h}F_t(h)\rvert \le N\eta$（$N = nB\,\mathrm{Err}(T,H)$）．
$D_{t,h} \ge 1$ なので $\Delta\lvert F_t(h)\rvert \le \Delta D_{t,h}\lvert F_t(h)\rvert \le \Delta N\eta \le 1$．

```agda
opaque
  approximately-vanishes-siegel-approximate :
    (α β γ : ℂ lzero) (η : ℝ lzero)
    (𝒜 : approximate-coordinate-system-ℂ 3 (triple-ℂ α β γ) η) →
    leq-ℝ zero-ℝ η →
    (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (T H : ℕ) →
    ( (t h : ℕ) → le-ℕ t T → le-ℕ h H →
      (l : Fin (dim-approximate-coordinate-system-ℂ 𝒜)) →
      vector-auxiliary-coordinate-data
        ( data-approximate-coordinate-system-ℂ 𝒜) L p t h l ＝
      zero-ℤ) →
    (Δ : ℕ) →
    leq-ℝ
      ( mul-ℝ
        ( real-ℕ
          ( Δ *ℕ
            ( ( number-of-unknowns-auxiliary L *ℕ B) *ℕ
              error-term-approximate
                ( size-approximate-coordinate-system-ℂ 𝒜)
                ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
                ( L)
                ( T)
                ( H))))
        ( η))
      ( one-ℝ) →
    approximately-vanishes-range-auxiliary-ℂ L p α β γ Δ T H
  approximately-vanishes-siegel-approximate
    α β γ η 𝒜 Hη L p B Hp T H HW Δ HΔ t h Ht Hh =
    transitive-leq-ℝ
      ( real-ℕ Δ *ℝ magnitude-ℂ F)
      ( real-ℕ (Δ *ℕ N) *ℝ η)
      ( one-ℝ)
      ( HΔ)
      ( transitive-leq-ℝ
        ( real-ℕ Δ *ℝ magnitude-ℂ F)
        ( real-ℕ Δ *ℝ (real-ℕ D *ℝ magnitude-ℂ F))
        ( real-ℕ (Δ *ℕ N) *ℝ η)
        ( tr
          ( leq-ℝ (real-ℕ Δ *ℝ (real-ℕ D *ℝ magnitude-ℂ F)))
          ( ( inv (associative-mul-ℝ (real-ℕ Δ) (real-ℕ N) η)) ∙
            ( ap (_*ℝ η) (eq-mul-real-ℕ Δ N)))
          ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ Δ) K))
        ( preserves-leq-left-mul-ℝ⁰⁺
          ( nonnegative-real-ℕ Δ)
          ( leq-mul-magnitude-leq-one-ℕ D
            ( leq-one-denominator-auxiliary-coordinate-data 𝒟 L t h)
            ( F))))
    where
    𝒟 : coordinate-data 3
    𝒟 = data-approximate-coordinate-system-ℂ 𝒜
    D N : ℕ
    D = denominator-auxiliary-coordinate-data 𝒟 L t h
    N =
      ( number-of-unknowns-auxiliary L *ℕ B) *ℕ
      error-term-approximate
        ( size-approximate-coordinate-system-ℂ 𝒜)
        ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
        ( L)
        ( T)
        ( H)
    F : ℂ lzero
    F = auxiliary-value-ℂ L p α β γ t h
    W : vector-approximate-coordinate-system-ℂ 𝒜
    W = vector-auxiliary-coordinate-data 𝒟 L p t h
    ev-W : ev-approximate-coordinate-system-ℂ 𝒜 W ＝ zero-ℂ
    ev-W =
      ( ap (ev-approximate-coordinate-system-ℂ 𝒜) (eq-htpy (HW t h Ht Hh))) ∙
      ( linear-combination-zero-ℂ
        ( dim-approximate-coordinate-system-ℂ 𝒜)
        ( generator-approximate-coordinate-system-ℂ 𝒜))
    eq-magnitude :
      magnitude-ℂ
        ( add-ℂ
          ( ev-approximate-coordinate-system-ℂ 𝒜 W)
          ( neg-ℂ (mul-ℂ (complex-ℕ D) F))) ＝
      real-ℕ D *ℝ magnitude-ℂ F
    eq-magnitude =
      ( ap
        ( λ z → magnitude-ℂ (add-ℂ z (neg-ℂ (mul-ℂ (complex-ℕ D) F))))
        ( ev-W)) ∙
      ( ap magnitude-ℂ (left-unit-law-add-ℂ (neg-ℂ (mul-ℂ (complex-ℕ D) F)))) ∙
      ( magnitude-neg-ℂ (mul-ℂ (complex-ℕ D) F)) ∙
      ( magnitude-mul-complex-ℕ D F)
    K : leq-ℝ (real-ℕ D *ℝ magnitude-ℂ F) (real-ℕ N *ℝ η)
    K =
      tr
        ( λ y → leq-ℝ y (real-ℕ N *ℝ η))
        ( eq-magnitude)
        ( error-vector-auxiliary-approximate α β γ η 𝒜 Hη L p B Hp T H t h
          ( leq-le-ℕ t T Ht)
          ( leq-le-ℕ h H Hh))
```

## 参考文献

- 段階 A の `Gelfond.Siegel` — Siegel の条件の算術と添字の同値（`Siegel/Data` に移した）．
  そのファイルの記述によれば Waldschmidt, *Transcendence Methods*, Lemma 1.2.1 pp. 1.6–1.7 に対応する（未確認）．
- P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*, Compositio Math. **28** (1974), 163–178,
  http://www.numdam.org/item?id=CM_1974__28_2_163_0 — Theorem 3 の証明 pp. 171–174（Siegel の適用と近似零点の構造に対応）（未確認）．
- 係数の上界を $A = \mathrm{bound}$ に取り替えて $A \ge 1$ を $U \ge 1$ から得ること，基底の場合の組み立ては自前の構成で，
  特定の文献には依っていない．
