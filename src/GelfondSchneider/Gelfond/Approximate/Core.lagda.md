# 核の定理（段階 B）

$E$ は指数函数，$\beta$ は有理数でなく，$E(\lambda)$，$\beta$ を根にもつ $0$ でない整数係数多項式が具体的に与えられ，
$f \ne 0$，$\lvert\lambda\rvert, \lvert\beta\rvert, \lvert E(\lambda)\rvert, \lvert E(\beta\lambda)\rvert \le \Lambda$，$s\lvert\lambda\rvert \ge 1$ なら，
$Q$ が存在して $(Q+1)\lvert f(E(\beta\lambda))\rvert < 1$ は矛盾する（`gelfond-core-approximate`）．

$Q$ は $\lvert f(\gamma)\rvert$ より**先に**決まる（∃ は含意の外）．これが段階 B の本質である（STRUCTURE.md §5.1）．
$f(\gamma) = 0$ のときは段階 A の核の定理 `gelfond-core` の結論を含む．
結論を ∃ にしてあるのは，`exists-approximate-coordinate-system-ℂ` の結論が ∃ だからである．
$\lambda \mathrel{\#} 0$ は $s$ の仮定に含まれるので仮定にしていない．

## 方針

段階 A の `Gelfond.Core` と同じ組み立て方をする．

1. `exists-approximate-coordinate-system-ℂ` で $C$ と近似座標系 $\mathcal A$（誤差 $\eta = C\lvert f(\gamma)\rvert$）．
   ∃ は，結論も ∃（命題）なので `elim-exists` で外せる．`approximate-liouville-coordinate-system-ℂ` で $c_0$．
2. 段階 A の `parameters-gelfond` を $(d, c, c_0+3, \Lambda, U)$ に使い $N_0$，$N = N_0 + 1$，$L = N^4$，$B = n\cdot\mathrm{bound}(U,L,N^6,N)$．
3. `vanishes-zero-approximate`（$L, B, T = n$）で $\Delta_0$．`precision-gelfond` で $\Delta$，$\mathcal E$．$Q := \mathcal E\cdot C$．
   ここまでで $Q$ が決まり，そのあとで仮定 $(Q+1)\lvert f(\gamma)\rvert < 1$ を受け取る．
4. その仮定から，$K \le \mathcal E$ なら $K\eta \le 1$（`leq-one-mul-error-core`．$\eta = C\lvert f(\gamma)\rvert$，`real-ℕ` の積）．$\eta \ge 0$．
5. `siegel-auxiliary-coordinate-data`（$T = N^6$，$H = N$）で $p \ne 0$，$\lvert p\rvert \le B$，$W(t,h) = 0$．
   `approximately-vanishes-siegel-approximate`（`precision-gelfond` の 5）で $(\mathrm{II}')^\Delta_N$．
6. $M$ の帰納法 `approximately-vanishes-iterate-core`：$N \le M \le N^2$ なら $(\mathrm{II}')^\Delta_M$（段階 A の `vanishes-iterate-core` と同じ形）．
   一段は `approximate-extrapolation-step`（$A = \mathrm{bound}(U,L,(M+1)^6,M+1)$．
   仮定は `bound-coefficient-auxiliary-coordinate-data`，`parameters-gelfond`，`precision-gelfond` の 2・3・4）．
7. $t < n \le N^{12} = (N^2)^6$，$h = 0 < N^2$ で `vanishes-zero-approximate`（`precision-gelfond` の 1 で $\Delta_0 \le \Delta$），
   $F_t(0) = 0$．`conclusion-vandermonde` で $p = 0$，矛盾．

段階 A の Core と同じく，$C$・$\mathcal A$・$c_0$・$N_0$・$p$ はモジュールの引数として受け取る（大きな数の式が型検査で展開されないように）．
使う補題はすべて `opaque` なので，ここでの型検査でそれらの定義は展開されない（STRUCTURE.md §3）．

```agda
module GelfondSchneider.Gelfond.Approximate.Core where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.negation
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.existential-quantification

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.rational-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions

open import GelfondSchneider.Gelfond.Core
  using (parameters-conclusion-core)
open import GelfondSchneider.Gelfond.Parameters
  using (parameters-gelfond)
open import GelfondSchneider.Gelfond.Conclusion
  using (conclusion-vandermonde)
open import GelfondSchneider.Gelfond.Approximate.Coordinates
  using (exists-approximate-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Liouville
  using (approximate-liouville-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Siegel
  using
    ( siegel-auxiliary-coordinate-data
    ; approximately-vanishes-siegel-approximate)
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using (bound-coefficient-auxiliary-coordinate-data)
open import GelfondSchneider.Gelfond.Approximate.Extrapolation
  using (approximate-extrapolation-step)
open import GelfondSchneider.Gelfond.Approximate.VanishingAtZero
  using (vanishes-zero-approximate)
open import GelfondSchneider.Gelfond.Approximate.Precision
  using (precision-gelfond)
open import GelfondSchneider.Gelfond.Approximate.Core.Arithmetic
```

</details>

## 仮定 $(Q+1)\lvert f(\gamma)\rvert < 1$ の形

```agda
small-value-core : (Q : ℕ) (z : ℂ lzero) → UU lzero
small-value-core Q z =
  le-ℝ (mul-ℝ (real-ℕ (succ-ℕ Q)) (magnitude-ℂ z)) one-ℝ
```

## 近似座標系・Liouville 定数・$N_0$ を固定したあとの議論

`exists-approximate-coordinate-system-ℂ` の $C$・$\mathcal A$，`approximate-liouville-coordinate-system-ℂ` の $c_0$，
`parameters-gelfond` の $N_0$ はモジュールの引数として受け取る．

```agda
module _
  (E : ℂ lzero → ℂ lzero) (H-E : is-exponential-function-ℂ E)
  (λ' β : ℂ lzero)
  (H-β : (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q)))
  (fα fβ f : integer-polynomial 1)
  (Hfα : is-nonzero-integer-polynomial-one-variable fα)
  (Rα : is-root-integer-polynomial-ℂ fα (E λ'))
  (Hfβ : is-nonzero-integer-polynomial-one-variable fβ)
  (Rβ : is-root-integer-polynomial-ℂ fβ β)
  (Λ s : ℕ)
  (H-λΛ : leq-ℝ (magnitude-ℂ λ') (real-ℕ Λ))
  (H-βΛ : leq-ℝ (magnitude-ℂ β) (real-ℕ Λ))
  (H-s : leq-ℝ one-ℝ (mul-ℝ (real-ℕ s) (magnitude-ℂ λ')))
  (C : ℕ)
  (𝒜 :
    approximate-coordinate-system-ℂ 3
      ( triple-ℂ (E λ') β (E (mul-ℂ β λ')))
      ( mul-ℝ
        ( real-ℕ C)
        ( magnitude-ℂ (ev-integer-polynomial-ℂ f (E (mul-ℂ β λ'))))))
  (c₀ : ℕ) (H-c₀ : is-approximate-liouville-constant-coordinate-system-ℂ 𝒜 c₀)
  (N₀ : ℕ)
  (H-N₀ :
    (N : ℕ) → leq-ℕ N₀ N →
    parameters-conclusion-core
      ( dim-approximate-coordinate-system-ℂ 𝒜)
      ( max-denominator-approximate-coordinate-system-ℂ 𝒜)
      ( c₀ +ℕ 3)
      ( Λ)
      ( size-approximate-coordinate-system-ℂ 𝒜)
      ( N))
  where

  α-core : ℂ lzero
  α-core = E λ'

  γ-core : ℂ lzero
  γ-core = E (mul-ℂ β λ')

  value-core : ℂ lzero
  value-core = ev-integer-polynomial-ℂ f γ-core

  η-core : ℝ lzero
  η-core = mul-ℝ (real-ℕ C) (magnitude-ℂ value-core)

  is-nonnegative-η-core : leq-ℝ zero-ℝ η-core
  is-nonnegative-η-core = is-nonnegative-error-core C value-core

  𝒟-core : coordinate-data 3
  𝒟-core = data-approximate-coordinate-system-ℂ 𝒜

  d-core : ℕ
  d-core = dim-approximate-coordinate-system-ℂ 𝒜

  U-core : ℕ
  U-core = size-approximate-coordinate-system-ℂ 𝒜

  G-core : ℕ
  G-core = generator-bound-approximate-coordinate-system-ℂ 𝒜
```

### パラメータ

```agda
  N-core : ℕ
  N-core = succ-ℕ N₀

  L-core : ℕ
  L-core = exp-ℕ N-core 4

  n-core : ℕ
  n-core = number-of-unknowns-auxiliary L-core

  B-core : ℕ
  B-core = coefficient-bound-gelfond-approximate U-core N-core

  parameters-core :
    parameters-conclusion-core d-core
      ( max-denominator-approximate-coordinate-system-ℂ 𝒜)
      ( c₀ +ℕ 3)
      ( Λ)
      ( U-core)
      ( N-core)
  parameters-core = H-N₀ N-core (succ-leq-ℕ N₀)

  leq-one-exp-six-core : leq-ℕ 1 (exp-ℕ N-core 6)
  leq-one-exp-six-core =
    leq-one-is-nonzero-ℕ
      ( exp-ℕ N-core 6)
      ( is-nonzero-exp-ℕ N-core 6 (is-nonzero-succ-ℕ N₀))

  zero-core :
    Σ ℕ
      ( λ Δ₀ →
        (Δ : ℕ) → leq-ℕ Δ₀ Δ →
        (p : coefficient-auxiliary L-core) →
        ((a b : Fin (succ-ℕ L-core)) → leq-ℕ (abs-ℤ (p a b)) B-core) →
        ( (t : ℕ) → le-ℕ t n-core →
          leq-ℝ
            ( mul-ℝ
              ( real-ℕ Δ)
              ( magnitude-ℂ (auxiliary-value-ℂ L-core p α-core β γ-core t 0)))
            ( one-ℝ)) →
        (t : ℕ) → le-ℕ t n-core →
        auxiliary-value-ℂ L-core p α-core β γ-core t 0 ＝ zero-ℂ)
  zero-core =
    vanishes-zero-approximate α-core β γ-core fα fβ Hfα Rα Hfβ Rβ
      ( L-core)
      ( B-core)
      ( n-core)

  Δ₀-core : ℕ
  Δ₀-core = pr1 zero-core

  Δ-core : ℕ
  Δ-core = precision-gelfond-approximate Δ₀-core N-core s

  𝓔-core : ℕ
  𝓔-core = error-budget-gelfond-approximate U-core G-core d-core c₀ N-core Δ-core

  precision-core :
    ( leq-ℕ Δ₀-core Δ-core) ×
    ( ( leq-ℕ 1 B-core) ×
      ( ( (M : ℕ) → leq-ℕ N-core M → le-ℕ M (exp-ℕ N-core 2) →
          leq-ℕ (interpolation-condition-extrapolation M s) Δ-core) ×
        ( ( (M : ℕ) → leq-ℕ N-core M → le-ℕ M (exp-ℕ N-core 2) →
            leq-ℕ
              ( error-budget-extrapolation-approximate U-core G-core d-core c₀
                ( L-core)
                ( M)
                ( B-core)
                ( bound-coefficient-auxiliary U-core L-core
                  ( exp-ℕ (succ-ℕ M) 6)
                  ( succ-ℕ M))
                ( Δ-core))
              ( 𝓔-core)) ×
          ( leq-ℕ
            ( Δ-core *ℕ
              ( ( n-core *ℕ B-core) *ℕ
                error-term-approximate U-core G-core L-core
                  ( exp-ℕ N-core 6)
                  ( N-core)))
            ( 𝓔-core)))))
  precision-core =
    precision-gelfond d-core c₀ U-core G-core s N-core Δ₀-core star star
```

### $Q$

```agda
  Q-core : ℕ
  Q-core = 𝓔-core *ℕ C
```

### 仮定 $(Q+1)\lvert f(\gamma)\rvert < 1$ のもとで

```agda
  module _
    (H-small : small-value-core Q-core value-core)
    where

    leq-one-budget-core :
      (K : ℕ) → leq-ℕ K 𝓔-core → leq-ℝ (mul-ℝ (real-ℕ K) η-core) one-ℝ
    leq-one-budget-core K K≤𝓔 =
      leq-one-mul-error-core K 𝓔-core C
        ( nonnegative-magnitude-ℂ value-core)
        ( K≤𝓔)
        ( H-small)
```

#### 補助函数の係数

`siegel-auxiliary-coordinate-data` の出力 $(p, (a, b, p(a,b) \ne 0), \lvert p\rvert \le B, W = 0)$ も引数として受け取る．

```agda
    module _
      (p-core : coefficient-auxiliary L-core)
      (nonzero-core :
        Σ ( Fin (succ-ℕ L-core))
          ( λ a →
            Σ (Fin (succ-ℕ L-core)) (λ b → is-nonzero-ℤ (p-core a b))))
      (leq-p-core :
        (a b : Fin (succ-ℕ L-core)) → leq-ℕ (abs-ℤ (p-core a b)) B-core)
      (vanishes-W-core :
        (t h : ℕ) → le-ℕ t (exp-ℕ N-core 6) → le-ℕ h N-core →
        (l : Fin (dim-coordinate-data 𝒟-core)) →
        vector-auxiliary-coordinate-data 𝒟-core L-core p-core t h l ＝ zero-ℤ)
      where
```

#### 基底の場合 $(\mathrm{II}')^\Delta_N$

```agda
      approximately-vanishes-N-core :
        approximately-vanishes-auxiliary-ℂ L-core p-core α-core β γ-core
          ( Δ-core)
          ( N-core)
      approximately-vanishes-N-core =
        approximately-vanishes-siegel-approximate α-core β γ-core η-core 𝒜
          ( is-nonnegative-η-core)
          ( L-core)
          ( p-core)
          ( B-core)
          ( leq-p-core)
          ( exp-ℕ N-core 6)
          ( N-core)
          ( vanishes-W-core)
          ( Δ-core)
          ( leq-one-budget-core
            ( Δ-core *ℕ
              ( ( n-core *ℕ B-core) *ℕ
                error-term-approximate U-core G-core L-core
                  ( exp-ℕ N-core 6)
                  ( N-core)))
            ( pr2 (pr2 (pr2 (pr2 precision-core)))))
```

#### 外挿の繰り返し

$N \le M \le N^2$ なら $(\mathrm{II}')^\Delta_M$．

```agda
      approximately-vanishes-iterate-core :
        (M : ℕ) → leq-ℕ N-core M → leq-ℕ M (exp-ℕ N-core 2) →
        approximately-vanishes-auxiliary-ℂ L-core p-core α-core β γ-core
          ( Δ-core)
          ( M)
      approximately-vanishes-iterate-core zero-ℕ N≤M M≤N² = ex-falso N≤M
      approximately-vanishes-iterate-core (succ-ℕ M) N≤M+1 M+1≤N² =
        rec-coproduct
          ( λ N≤M →
            approximate-extrapolation-step E H-E λ' β s H-s η-core 𝒜
              ( is-nonnegative-η-core)
              ( c₀)
              ( H-c₀)
              ( Λ)
              ( H-λΛ)
              ( H-βΛ)
              ( L-core)
              ( p-core)
              ( B-core)
              ( pr1 (pr2 precision-core))
              ( leq-p-core)
              ( M)
              ( bound-coefficient-auxiliary U-core L-core
                ( exp-ℕ (succ-ℕ M) 6)
                ( succ-ℕ M))
              ( bound-coefficient-auxiliary-coordinate-data 𝒟-core L-core
                ( exp-ℕ (succ-ℕ M) 6)
                ( succ-ℕ M))
              ( pr1 (pr2 parameters-core) M N≤M (M<N² N≤M))
              ( Δ-core)
              ( pr1 (pr2 (pr2 precision-core)) M N≤M (M<N² N≤M))
              ( leq-one-budget-core
                ( error-budget-extrapolation-approximate U-core G-core d-core c₀
                  ( L-core)
                  ( M)
                  ( B-core)
                  ( bound-coefficient-auxiliary U-core L-core
                    ( exp-ℕ (succ-ℕ M) 6)
                    ( succ-ℕ M))
                  ( Δ-core))
                ( pr1 (pr2 (pr2 (pr2 precision-core))) M N≤M (M<N² N≤M)))
              ( approximately-vanishes-iterate-core M N≤M
                ( transitive-leq-ℕ M (succ-ℕ M) (exp-ℕ N-core 2)
                  ( M+1≤N²)
                  ( succ-leq-ℕ M))))
          ( λ N=M+1 →
            tr
              ( approximately-vanishes-auxiliary-ℂ L-core p-core α-core β γ-core
                ( Δ-core))
              ( N=M+1)
              ( approximately-vanishes-N-core))
          ( decide-leq-succ-ℕ N-core M N≤M+1)
        where
        M<N² : leq-ℕ N-core M → le-ℕ M (exp-ℕ N-core 2)
        M<N² _ = le-leq-succ-ℕ M (exp-ℕ N-core 2) M+1≤N²
```

#### 結論

```agda
      leq-N-square-core : leq-ℕ N-core (exp-ℕ N-core 2)
      leq-N-square-core =
        transitive-leq-ℕ
          ( N-core)
          ( exp-ℕ N-core 1)
          ( exp-ℕ N-core 2)
          ( leq-mul-ℕ N₀ (exp-ℕ N-core 1))
          ( leq-eq-ℕ N-core (exp-ℕ N-core 1) (inv (left-unit-law-mul-ℕ N-core)))

      approximately-vanishes-zero-core :
        (t : ℕ) → le-ℕ t n-core →
        leq-ℝ
          ( mul-ℝ
            ( real-ℕ Δ-core)
            ( magnitude-ℂ (auxiliary-value-ℂ L-core p-core α-core β γ-core t 0)))
          ( one-ℝ)
      approximately-vanishes-zero-core t t<n =
        approximately-vanishes-iterate-core
          ( exp-ℕ N-core 2)
          ( leq-N-square-core)
          ( refl-leq-ℕ (exp-ℕ N-core 2))
          ( t)
          ( 0)
          ( concatenate-le-leq-ℕ
            { t}
            { n-core}
            { exp-ℕ (exp-ℕ N-core 2) 6}
            ( t<n)
            ( tr
              ( leq-ℕ n-core)
              ( exp-mul-ℕ N-core 2 6)
              ( pr2 (pr2 parameters-core))))
          ( le-is-nonzero-ℕ
            ( exp-ℕ N-core 2)
            ( is-nonzero-exp-ℕ N-core 2 (is-nonzero-succ-ℕ N₀)))

      vanishes-zero-core :
        (t : ℕ) → le-ℕ t n-core →
        auxiliary-value-ℂ L-core p-core α-core β γ-core t 0 ＝ zero-ℂ
      vanishes-zero-core =
        pr2 zero-core Δ-core (pr1 precision-core) p-core leq-p-core
          ( approximately-vanishes-zero-core)

      empty-core : empty
      empty-core =
        pr2 (pr2 nonzero-core)
          ( conclusion-vandermonde L-core p-core α-core β γ-core H-β
            ( vanishes-zero-core)
            ( pr1 nonzero-core)
            ( pr1 (pr2 nonzero-core)))
```

#### Siegel の補題を適用する

```agda
    empty-siegel-core : empty
    empty-siegel-core =
      rec-Σ
        ( λ p (nonzero-p , leq-p , vanishes-p) →
          empty-core p nonzero-p leq-p vanishes-p)
        ( siegel-auxiliary-coordinate-data 𝒟-core L-core (exp-ℕ N-core 6) N-core
          ( leq-one-exp-six-core)
          ( star)
          ( pr1 parameters-core))
```

## 核の定理（段階 B）

`exists-approximate-coordinate-system-ℂ` の ∃ は，目標 `exists-structure ℕ …` が命題なので `elim-exists` で外す．
$Q$ は $C$，$\mathcal A$，$c_0$，$N_0$ から決まり，仮定 $(Q+1)\lvert f(\gamma)\rvert < 1$ はそのあとで受け取る．

```agda
opaque
  gelfond-core-approximate :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (λ' β : ℂ lzero) →
    ((q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q))) →
    (fα fβ f : integer-polynomial 1) →
    is-nonzero-integer-polynomial-one-variable fα →
    is-root-integer-polynomial-ℂ fα (E λ') →
    is-nonzero-integer-polynomial-one-variable fβ →
    is-root-integer-polynomial-ℂ fβ β →
    is-nonzero-integer-polynomial-one-variable f →
    (Λ s : ℕ) →
    leq-ℝ (magnitude-ℂ λ') (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ β) (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ (E λ')) (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ (E (mul-ℂ β λ'))) (real-ℕ Λ) →
    leq-ℝ one-ℝ (mul-ℝ (real-ℕ s) (magnitude-ℂ λ')) →
    exists-structure ℕ
      ( λ Q →
        ¬ ( le-ℝ
            ( mul-ℝ
              ( real-ℕ (succ-ℕ Q))
              ( magnitude-ℂ (ev-integer-polynomial-ℂ f (E (mul-ℂ β λ')))))
            ( one-ℝ)))
  gelfond-core-approximate
    E H-E λ' β H-β fα fβ f Hfα Rα Hfβ Rβ Hf Λ s H-λΛ H-βΛ H-αΛ H-γΛ H-s =
    elim-exists
      ( exists-structure-Prop ℕ (λ Q → ¬ (small-value-core Q value)))
      ( λ C 𝒜 →
        rec-Σ
          ( λ c₀ H-c₀ →
            rec-Σ
              ( λ N₀ H-N₀ →
                intro-exists
                  ( Q-core E H-E λ' β H-β fα fβ f Hfα Rα Hfβ Rβ
                    Λ s H-λΛ H-βΛ H-s C 𝒜 c₀ H-c₀ N₀ H-N₀)
                  ( empty-siegel-core E H-E λ' β H-β fα fβ f Hfα Rα
                    Hfβ Rβ Λ s H-λΛ H-βΛ H-s C 𝒜 c₀ H-c₀ N₀ H-N₀))
              ( parameters-gelfond
                ( dim-approximate-coordinate-system-ℂ 𝒜)
                ( max-denominator-approximate-coordinate-system-ℂ 𝒜)
                ( c₀ +ℕ 3)
                ( Λ)
                ( size-approximate-coordinate-system-ℂ 𝒜)))
          ( approximate-liouville-coordinate-system-ℂ 3 x
            ( mul-ℝ (real-ℕ C) (magnitude-ℂ value))
            ( 𝒜)
            ( is-nonnegative-error-core C value)))
      ( exists-approximate-coordinate-system-ℂ (E λ') β γ fα fβ f Hfα Rα Hfβ Rβ
        ( Hf)
        ( Λ)
        ( H-αΛ)
        ( H-βΛ)
        ( H-γΛ))
    where
    γ : ℂ lzero
    γ = E (mul-ℂ β λ')

    x : Fin 3 → ℂ lzero
    x = triple-ℂ (E λ') β γ

    value : ℂ lzero
    value = ev-integer-polynomial-ℂ f γ
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）— 組み立ての順序．
- 段階 A の `Gelfond.Core`（`vanishes-iterate-core`，`leq-N-square-core`）—
  組み立て方と，$M$ の帰納法・$(L+1)^2 \le N^{12} = (N^2)^6$ の扱い（自前の構成）．
- 補助モジュール `Core/Arithmetic`（実数の小さな補題）．その参考文献の節を参照．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `foundation/existential-quantification`（`exists-structure-Prop`，`elim-exists`，`intro-exists`）．
