# 外挿の一段（段階 B）

$s\lvert\lambda\rvert \ge 1$，$\mathcal A$ は $(E(\lambda), \beta, E(\beta\lambda))$ の誤差 $\eta \ge 0$ の近似座標系，
$c_0$ はその近似 Liouville 定数，$\lvert\lambda\rvert, \lvert\beta\rvert \le \Lambda$，$1 \le B$，$\lvert p\rvert \le B$，
$A_0(L,(M+1)^6,M+1) \le A$，`extrapolation-inequality c (c₀+3) Λ L M B A`（段階 A の `parameters-gelfond` の形．Liouville 定数を $c_0+3$ に水増し），
(c1) $\Delta \ge 2J(M,M^6,s)(2M^3+1)^{2M^7}$，$\mathrm{budget}_M\cdot\eta \le 1$ なら，
$(\mathrm{II}')^{\Delta}_M \Rightarrow (\mathrm{II}')^{\Delta}_{M+1}$（`approximate-extrapolation-step`）．

$1 \le B$ は $X \ge 1$ と予算の因子 $\ge 1$ に使う（核の定理での $B = n\cdot\mathrm{bound}$ は $1$ 以上）．
$\lambda \mathrel{\#} 0$ は $s$ の仮定に含まれるので仮定にしていない．

| モジュール | 内容 |
|---|---|
| `Extrapolation/Arithmetic` | 自然数の補題（$27\ell' \le \ell^\ast$，予算から（c2）・（c3）・（c5），補間の項，データの分母，外挿の不等式の左辺） |
| `Extrapolation/Real` | 実数の手順 3–6 を数を抽象して示す（`leq-approximate-extrapolation-ℝ`） |
| `Extrapolation/Step` | 精度 $\Delta \ge 1$ の場合の証明 `approximate-extrapolation-step-positive-precision`（$d \ge 1$，点の間隔，Schwarz–Cauchy の適用） |

## 方針

$t_1 < T_1 = (M+1)^6$，$h_1 \le M$，$\nu = M^7$，$\ell' = (c_0(nBA+1))^{c_0}$．

1. 段階 A の `auxiliary-series-ℂ`（$K = L(1+\Lambda)$）で $F$，$\lVert F\rVert_{M^3} \le X := nB\,3^{KM^3}$．
2. `approximate-schwarz-cauchy-series-ℂ` を $m = M$，$T = M^6$，$\zeta_h = h\lambda$（$h<M$．間隔は $\lvert\lambda\rvert \ge 1/s$），
   $\rho = M\Lambda$，$r = M\Lambda+1$，$R = M^3$，$w = h_1\lambda$ に使う．（c1）と $X \ge 1$ から補間の項は $\Delta X(2M\Lambda+1)^\nu$ 以下で，
   $\lvert F_{t_1}(h_1)\rvert(M^3 - M\Lambda)^\nu \le 2T_1!X(2M\Lambda+1)^\nu$．
3. $((c_0+3)(nBA+1))^{c_0+3} \ge 27\ell'$ と外挿の不等式から $2D_{\max}\lvert F_{t_1}(h_1)\rvert\ell' < 4/27$．
4. $W = W(t_1,h_1)$，$\lVert W\rVert_\infty \le nBA$（`leq-sup-norm-vector-auxiliary-coordinate-data`）．
   `error-vector-auxiliary-approximate` と（c3）$8nB\,\mathrm{Err}\,\ell'\eta \le 1$ から $2\lvert\mathrm{ev}\,W\rvert\ell' < 4/27 + 1/4 < 1$．
5. 近似 Liouville：$\lvert\mathrm{ev}\,W\rvert^d \le \ell'\eta$．（c2）$\ell'(2\Delta)^d\eta \le 1$ と $d \ge 1$ から $\lvert\mathrm{ev}\,W\rvert \le 1/(2\Delta)$．
6. `error-vector-auxiliary-approximate` と（c5）$2\Delta nB\,\mathrm{Err}\,\eta \le 1$ から
   $\Delta\lvert F_{t_1}(h_1)\rvert \le \Delta D_{t_1,h_1}\lvert F\rvert \le 1/2 + 1/2$．

（c2）・（c3）・（c5）は $\mathrm{budget}_M\eta \le 1$ から出る（`error-budget-extrapolation-approximate` の説明）．
$d \ge 1$ は $\mathrm{ev}(u) = 1$ から（$d = 0$ なら空の和が $1$ になる）．$\Delta = 0$ なら結論は自明．

骨組みは段階 A の `Gelfond.Extrapolation.Step` と同じ．違いは次のとおり．

- 零点の代わりに $(\mathrm{II}')^{\Delta}_M$．段階 A の Schwarz の補題の代わりに `approximate-schwarz-cauchy-series-ℂ`．
  その値の仮定は，`auxiliary-series-ℂ` が与える値 $F_k(h)$ で満たす．
- 段階 A の Liouville（$\mathrm{ev}(W) = 0$）の代わりに近似 Liouville と値の誤差（$\lvert\mathrm{ev}\,W\rvert \le 1/(2\Delta)$，$\Delta\lvert F\rvert \le 1$）．
- 外挿の不等式は $c_0 + 3$ で仮定されている．$((c_0+3)Y)^{c_0+3} \ge 27(c_0Y)^{c_0}$（$Y \ge 1$）を補題にする．
- 予算の仮定 $\mathrm{budget}_M\eta \le 1$ から（c2）・（c3）・（c5）を出す補題を先に書く
  （$d \ge 1$，$\Delta \ge 1$，$B \ge 1$，$\mathrm{Err} \ge 1$，$\ell' \ge 1$ を使う）．

```agda
module GelfondSchneider.Gelfond.Approximate.Extrapolation where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.similarity-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Approximate.Extrapolation.Step
  using (approximate-extrapolation-step-positive-precision)
```

</details>

## 外挿の一段

```agda
opaque
  approximate-extrapolation-step :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (λ' β : ℂ lzero) (s : ℕ) →
    leq-ℝ one-ℝ (mul-ℝ (real-ℕ s) (magnitude-ℂ λ')) →
    (η : ℝ lzero)
    (𝒜 :
      approximate-coordinate-system-ℂ 3
        ( triple-ℂ (E λ') β (E (mul-ℂ β λ'))) η) →
    leq-ℝ zero-ℝ η →
    (c₀ : ℕ) → is-approximate-liouville-constant-coordinate-system-ℂ 𝒜 c₀ →
    (Λ : ℕ) →
    leq-ℝ (magnitude-ℂ λ') (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ β) (real-ℕ Λ) →
    (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) → leq-ℕ 1 B →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (M A : ℕ) →
    leq-ℕ
      ( max-coefficient-auxiliary-coordinate-data
        ( data-approximate-coordinate-system-ℂ 𝒜)
        ( L)
        ( exp-ℕ (succ-ℕ M) 6)
        ( succ-ℕ M))
      ( A) →
    extrapolation-inequality
      ( max-denominator-approximate-coordinate-system-ℂ 𝒜) (c₀ +ℕ 3) Λ L M B A →
    (Δ : ℕ) →
    leq-ℕ (interpolation-condition-extrapolation M s) Δ →
    leq-ℝ
      ( mul-ℝ
        ( real-ℕ
          ( error-budget-extrapolation-approximate
            ( size-approximate-coordinate-system-ℂ 𝒜)
            ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
            ( dim-approximate-coordinate-system-ℂ 𝒜)
            ( c₀) L M B A Δ))
        ( η))
      ( one-ℝ) →
    approximately-vanishes-auxiliary-ℂ L p (E λ') β (E (mul-ℂ β λ')) Δ M →
    approximately-vanishes-auxiliary-ℂ L p (E λ') β (E (mul-ℂ β λ')) Δ
      ( succ-ℕ M)
  approximate-extrapolation-step
    E HE λ' β s Hs η 𝒜 Hη c₀ Hc₀ Λ Hλ Hβ L p B HB Hp M A HA Hineq
    zero-ℕ HΔc1 Hbudget HM t₁ h₁ Ht₁ Hh₁ =
    transitive-leq-ℝ
      ( real-ℕ 0 *ℝ magnitude-ℂ (auxiliary-value-ℂ L p _ β _ t₁ h₁))
      ( zero-ℝ)
      ( one-ℝ)
      ( leq-zero-one-ℝ)
      ( leq-sim-ℝ
        ( left-zero-law-mul-ℝ (magnitude-ℂ (auxiliary-value-ℂ L p _ β _ t₁ h₁))))
  approximate-extrapolation-step
    E HE λ' β s Hs η 𝒜 Hη c₀ Hc₀ Λ Hλ Hβ L p B HB Hp M A HA Hineq
    (succ-ℕ Δ) =
    approximate-extrapolation-step-positive-precision
      E HE λ' β s Hs η 𝒜 Hη c₀ Hc₀ Λ Hλ Hβ L p B HB Hp M A HA Hineq
      ( succ-ℕ Δ)
      ( star)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）— 外挿の一段と「スナップ」を省けない理由．
  構造は P. L. Cijsouw (1974), Theorem 3 の証明 pp. 171–174 の式（32）–（33）に対応する（未確認）．
- 段階 A の `Gelfond.Extrapolation`（`Step`，`Arithmetic`，`LowerBound`）— 骨組み（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-real-numbers`（`left-zero-law-mul-ℝ`），
  `real-numbers/inequality-real-numbers`（`leq-zero-one-ℝ`）．
- 補助モジュールの出典はそれぞれのファイルの `## 参考文献` に書いた．
