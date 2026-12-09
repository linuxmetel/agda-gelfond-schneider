# 冪級数の評価（Schwarz の補題と Cauchy の不等式）

## 方針

自前の構成である．$\lVert g\rVert_R = \sum\lvert g_k\rvert R^k$．

- **基礎：** 指数型なら整函数型（各 $R$ で $\lvert g_k\rvert R^k$ が有界）で，各点で値が存在する
  （`Schwarz/Basics`，`Schwarz/Limits`）．
- **割り算：** $g(\zeta) = 0$ なら $q_j = \sum_{i \ge 0}\zeta^i g_{j+1+i}$ で $g = (z-\zeta)q$（係数ごと），
  $(R - \lvert\zeta\rvert)\lVert q\rVert_R \le \lVert g\rVert_R$．形式的 Leibniz
  $D^{t+1}((z-\zeta)q) = (z-\zeta)D^{t+1} q + (t+1) D^t q$ から，$\zeta$ での位数は $T+1 \to T$，
  $\zeta' \mathrel{\#} \zeta$ での位数は保たれる（$\zeta' - \zeta$ が可逆）．（`Schwarz/Division`）
- **Schwarz：** 割り算を $mT$ 回繰り返し，$\lVert (z - \zeta)q\rVert_r \le (r + \lvert\zeta\rvert)\lVert q\rVert_r$ から
  $(R-\rho)^{mT}\lVert g\rVert_r \le \lVert g\rVert_R (r+\rho)^{mT}$．（`Schwarz/Iteration`）
- **Cauchy：** $\lvert D^t g(w)\rvert \le t!\lVert g\rVert_r$（$\lvert w\rvert + 1 \le r$）．
  上昇階乗 $k^{(t)} x^k \le t!(1+x)^{k+t}$ による．（`Schwarz/Cauchy`）
- 上界はすべて $c \ge 0$ 倍した形（$c\lVert g\rVert \le X$）で扱い，実数の割り算を避ける．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.negation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.factorials

open import real-numbers.rational-real-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.apartness-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Cauchy
open import GelfondSchneider.Gelfond.Schwarz.Iteration
```

</details>

## 冪級数の評価

指数型の係数列 $g$ が，互いに離れた点 $\zeta_1, \dots, \zeta_m$ のそれぞれで位数 $T$ 以上の零点をもち，
$\lvert\zeta_i\rvert \le \rho < R$，$\lVert g\rVert_R \le X$，$\lvert w\rvert + 1 \le r \le R$ なら，
$D^t g$ の $w$ での値 $y$ について

$$
\lvert y\rvert \cdot (R - \rho)^{mT} \le t!\, X\, (r + \rho)^{mT}.
$$

割り算，ℓ¹ 形の Schwarz の補題 $\lVert g\rVert_r \le \lVert g\rVert_R\prod_i((r+\lvert\zeta_i\rvert)/(R-\lvert\zeta_i\rvert))^{T}$，
ℓ¹ 形の Cauchy の不等式 $\lvert g^{(t)}(w)\rvert \le t!\lVert g\rVert_{\lvert w\rvert+1}$ をまとめたものである．

積 $\prod_i ((r+\lvert\zeta_i\rvert)/(R-\lvert\zeta_i\rvert))^T$ は，
共通の上界 $\rho \ge \lvert\zeta_i\rvert$ を使った $((r+\rho)/(R-\rho))^{mT}$ に置き換え，分母を払ってある．
$(r+\lvert\zeta\rvert)/(R-\lvert\zeta\rvert) \le (r+\rho)/(R-\rho)$ なので元の形より弱いが，外挿（`Gelfond.Extrapolation`）で使うのはこの形だけで，
実数の積・割り算を避けられる．

```agda
opaque
  schwarz-cauchy-series-ℂ :
    (g : ℕ → ℂ lzero) (C K : ℕ) → is-exponential-type-sequence-ℂ g C K →
    (m T : ℕ) (ζ : Fin m → ℂ lzero) →
    ((i j : Fin m) → ¬ (i ＝ j) → apart-ℂ (ζ i) (ζ j)) →
    ((i : Fin m) → vanishes-to-order-series-ℂ g (ζ i) T) →
    (ρ r R X : ℝ lzero) →
    ((i : Fin m) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) →
    le-ℝ ρ R →
    leq-norm-series-ℂ g R X →
    (w : ℂ lzero) →
    leq-ℝ (add-ℝ (magnitude-ℂ w) one-ℝ) r →
    leq-ℝ r R →
    (t : ℕ) (y : ℂ lzero) →
    is-value-series-ℂ (iterated-derivative-series-ℂ t g) w y →
    leq-ℝ
      ( mul-ℝ (magnitude-ℂ y) (power-ℝ (m *ℕ T) (diff-ℝ R ρ)))
      ( mul-ℝ
        ( real-ℕ (factorial-ℕ t))
        ( mul-ℝ X (power-ℝ (m *ℕ T) (add-ℝ r ρ))))
  schwarz-cauchy-series-ℂ
    g C K HK m T ζ A V ρ r R X Bζ ρ<R HX w w+1≤r r≤R t y Hy =
    transitive-leq-ℝ _ _ _
      ( cauchy-estimate-series-ℂ g t w r w+1≤r y Hy c Y bound)
      ( leq-eq-ℝ (commutative-mul-ℝ _ _))
    where
    ρ≤R : leq-ℝ ρ R
    ρ≤R = leq-le-ℝ ρ<R

    r⁰⁺ : ℝ⁰⁺ lzero
    r⁰⁺ = nonnegative-radius-cauchy-estimate-series-ℂ g t w r w+1≤r

    c : ℝ⁰⁺ lzero
    c = power-ℝ⁰⁺ (m *ℕ T) (nonnegative-diff-leq-ℝ ρ≤R)

    Y : ℝ lzero
    Y = X *ℝ power-ℝ (m *ℕ T) (r +ℝ ρ)

    bound :
      (n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g r n) Y
    bound n =
      transitive-leq-ℝ _ _ _
        ( schwarz-iteration-series-ℂ ρ R ρ≤R r⁰⁺ r≤R m T g
          ( is-entire-is-exponential-type-sequence-ℂ g C K HK)
          ( ζ)
          ( A)
          ( Bζ)
          ( V)
          ( one-ℝ⁰⁺)
          ( X)
          ( λ k →
            transitive-leq-ℝ _ _ _
              ( HX k)
              ( leq-eq-ℝ (left-unit-law-mul-ℝ _)))
          ( n))
        ( leq-eq-ℝ (ap-mul-ℝ (inv (left-unit-law-mul-ℝ _)) refl))
```

## 参考文献

- 方針全体（重み付き ℓ¹ ノルム，$(z-\zeta)$ での割り算の反復，Cauchy の評価）は，このプロジェクトでの構成（STRUCTURE.md §4）で，
  特定の文献には依っていない．各補助モジュール（`Schwarz/Basics`，`Schwarz/Limits`，
  `Schwarz/Division`，`Schwarz/Iteration`，`Schwarz/Cauchy`）の参考文献節も参照．
  比較対象：Waldschmidt, *Transcendence Methods*, Lemma 1.3.1 pp. 1.10–1.11（未確認）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`power-ℝ⁰⁺`），`real-numbers/nonnegative-real-numbers`（`one-ℝ⁰⁺`）．
