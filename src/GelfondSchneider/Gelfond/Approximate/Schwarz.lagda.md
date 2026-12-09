# 近似零点の Schwarz–Cauchy

段階 A の `schwarz-cauchy-series-ℂ` の「位数 $T$ の零点」を「$k < T$ で $\Delta\lvert D^kg(\zeta_i)\rvert \le 1$」に弱め，
点の間隔 $s\lvert\zeta_i - \zeta_j\rvert \ge 1$ を加えたもの（`approximate-schwarz-cauchy-series-ℂ`）．$J = J(m,T,s)$（`interpolation-bound`）として

$$
\Delta\,\lvert y\rvert\,(R-\rho)^{mT} \le t!\Bigl[\Delta X(r+\rho)^{mT} + J(R+\rho+1)^{mT}\bigl((r+\rho)^{mT} + (R-\rho)^{mT}\bigr)\Bigr].
$$

零点の値は，段階 A の `vanishes-to-order-series-ℂ` と違って**値の組を Σ で受け取る**
（外挿の一段 `approximate-extrapolation-step` では `auxiliary-series-ℂ` が値 $F_k(h)$ を具体的に与えるので，そこで値の一意性を示さなくて済む）．

## 方針

Newton 分解 $g = P + G$（$P$ は多項式，$G$ は各 $\zeta_i$ で厳密に位数 $T$）に分けて $G$ に段階 A の Schwarz の補題を使う代わりに，
段階 A の割り算の反復を**誤差つき**に直接書き直した（$P$ と $G$ の零点の位数を示す手間が省ける）．

1. **一回の割り算**（`Schwarz/Newton`）：段階 A の商 $q$ は，$g(a) = 0$ を仮定せずに
   $g = c + (z - a)q$（係数ごと，$c = g_0 + a q_0 = g(a)$）を満たす．値は
   $g(b) = c + (b-a)q(b)$，$D^{t+1}g(b) = (b-a)D^{t+1}q(b) + (t+1)D^tq(b)$，ノルムは
   $\lVert g\rVert_r \le \lvert c\rvert + (r + \lvert a\rvert)\lVert q\rVert_r$．
2. **既知の値の上界**（`Schwarz/Values`）：「$k < n$ 階の値が $\Delta\lvert\cdot\rvert \le \mu$」は，割った点では
   階数が一つ減ってそのまま，ほかの点（$s\lvert b-a\rvert \ge 1$）では $\kappa\mu$（$\kappa = (2T(s+1))^T$）に移る．
3. **誤差つきの反復**（`Schwarz/Iteration`）：$\zeta$ の各点で $T$ 回，合計 $N = mT$ 回割ると，
   $\Delta(R-\rho)^N\lVert g\rVert_r \le \Delta X(r+\rho)^N + (R-\rho)^N N L^N$（$\mu = 1$，$L = (R+\rho+1)\kappa$）．
4. **結論**：段階 A の Cauchy の評価（`Gelfond.Schwarz.Cauchy`）を $c = \Delta(R-\rho)^N$ で使い，
   $N L^N = J (R+\rho+1)^N$（$J$ = `interpolation-bound m T s`）と
   $(R+\rho+1)^N(r+\rho)^N \ge 0$（$m = 0$ なら $N = 0$，$m > 0$ なら $\rho \ge 0$）で目標の形にする．

値は関係なので，仮定の値の組（Σ）は値の一意性（`eq-value-series-ℂ`）で「すべての値」についての上界に直す．
$\Delta = 0$ の場合も同じ証明で通る（上界をすべて $\Delta$ 倍の形で持つ）．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Approximate.Schwarz where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.negation
open import foundation.unit-type
open import foundation.transport-along-identifications

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.factorials

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Cauchy
open import GelfondSchneider.Gelfond.Approximate.Schwarz.Values
open import GelfondSchneider.Gelfond.Approximate.Schwarz.Iteration
```

</details>

## 補題

```agda
abstract
  eq-exponent-interpolation-ℕ :
    (m T : ℕ) → T *ℕ (m *ℕ T) ＝ m *ℕ (T *ℕ T)
  eq-exponent-interpolation-ℕ m T =
    ( inv (associative-mul-ℕ T m T)) ∙
    ( ap (_*ℕ T) (commutative-mul-ℕ T m)) ∙
    ( associative-mul-ℕ m T T)

  eq-power-growth-interpolation-ℕ :
    (m T s : ℕ) →
    power-ℝ (m *ℕ T) (real-ℕ (growth-interpolation-ℕ T s)) ＝
    real-ℕ (exp-ℕ (base-interpolation-ℕ T s) (m *ℕ (T *ℕ T)))
  eq-power-growth-interpolation-ℕ m T s =
    ( ap (power-ℝ (m *ℕ T)) (inv (power-real-ℕ T (base-interpolation-ℕ T s)))) ∙
    ( inv (power-mul-ℝ T (m *ℕ T))) ∙
    ( ap
      ( λ k → power-ℝ k (real-ℕ (base-interpolation-ℕ T s)))
      ( eq-exponent-interpolation-ℕ m T)) ∙
    ( power-real-ℕ _ _)

  eq-error-interpolation-ℝ :
    (m T s : ℕ) (B : ℝ lzero) →
    real-ℕ (m *ℕ T) *ℝ
    power-ℝ (m *ℕ T) (B *ℝ real-ℕ (growth-interpolation-ℕ T s)) ＝
    real-ℕ (interpolation-bound m T s) *ℝ power-ℝ (m *ℕ T) B
  eq-error-interpolation-ℝ m T s B =
    ( ap-mul-ℝ
      ( refl)
      ( ( distributive-power-mul-ℝ (m *ℕ T)) ∙
        ( ap-mul-ℝ refl (eq-power-growth-interpolation-ℕ m T s)) ∙
        ( commutative-mul-ℝ _ _))) ∙
    ( inv (associative-mul-ℝ _ _ _)) ∙
    ( ap-mul-ℝ (mul-real-ℕ _ _) refl)

  is-nonnegative-power-radius-interpolation-ℝ :
    (m T : ℕ) (ζ : Fin m → ℂ lzero) (ρ R r : ℝ lzero) →
    ((i : Fin m) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) → leq-ℝ ρ R →
    is-nonnegative-ℝ r →
    is-nonnegative-ℝ
      ( power-ℝ (m *ℕ T) ((R +ℝ ρ) +ℝ one-ℝ) *ℝ power-ℝ (m *ℕ T) (r +ℝ ρ))
  is-nonnegative-power-radius-interpolation-ℝ
    zero-ℕ T ζ ρ R r Bζ ρ≤R 0≤r =
    tr
      ( is-nonnegative-ℝ)
      ( inv (ap-mul-ℝ (power-zero-ℝ _) (power-zero-ℝ _)))
      ( is-nonnegative-real-ℝ⁰⁺ (one-ℝ⁰⁺ *ℝ⁰⁺ one-ℝ⁰⁺))
  is-nonnegative-power-radius-interpolation-ℝ
    (succ-ℕ m) T ζ ρ R r Bζ ρ≤R 0≤r =
    is-nonnegative-real-ℝ⁰⁺
      ( power-ℝ⁰⁺ (succ-ℕ m *ℕ T) ((R⁰⁺ +ℝ⁰⁺ ρ⁰⁺) +ℝ⁰⁺ one-ℝ⁰⁺) *ℝ⁰⁺
        power-ℝ⁰⁺ (succ-ℕ m *ℕ T) ((r , 0≤r) +ℝ⁰⁺ ρ⁰⁺))
    where
    ρ⁰⁺ : ℝ⁰⁺ lzero
    ρ⁰⁺ =
      ( ρ ,
        transitive-leq-ℝ _ _ _ (Bζ (inr star))
          ( is-nonnegative-magnitude-ℂ (ζ (inr star))))
    R⁰⁺ : ℝ⁰⁺ lzero
    R⁰⁺ = (R , transitive-leq-ℝ _ _ _ ρ≤R (is-nonnegative-real-ℝ⁰⁺ ρ⁰⁺))
```

## 近似零点の Schwarz–Cauchy

```agda
opaque
  approximate-schwarz-cauchy-series-ℂ :
    (g : ℕ → ℂ lzero) (C K : ℕ) → is-exponential-type-sequence-ℂ g C K →
    (m T s : ℕ) (ζ : Fin m → ℂ lzero) →
    ( (i j : Fin m) → ¬ (i ＝ j) →
      leq-ℝ
        ( one-ℝ)
        ( mul-ℝ (real-ℕ s) (magnitude-ℂ (add-ℂ (ζ i) (neg-ℂ (ζ j)))))) →
    (Δ : ℕ) →
    ( (i : Fin m) (k : ℕ) → le-ℕ k T →
      Σ ( ℂ lzero)
        ( λ y →
          is-value-series-ℂ (iterated-derivative-series-ℂ k g) (ζ i) y ×
          leq-ℝ (mul-ℝ (real-ℕ Δ) (magnitude-ℂ y)) one-ℝ)) →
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
      ( mul-ℝ
        ( real-ℕ Δ)
        ( mul-ℝ (magnitude-ℂ y) (power-ℝ (m *ℕ T) (diff-ℝ R ρ))))
      ( mul-ℝ
        ( real-ℕ (factorial-ℕ t))
        ( add-ℝ
          ( mul-ℝ (real-ℕ Δ) (mul-ℝ X (power-ℝ (m *ℕ T) (add-ℝ r ρ))))
          ( mul-ℝ
            ( real-ℕ (interpolation-bound m T s))
            ( mul-ℝ
              ( power-ℝ (m *ℕ T) (add-ℝ (add-ℝ R ρ) one-ℝ))
              ( add-ℝ
                ( power-ℝ (m *ℕ T) (add-ℝ r ρ))
                ( power-ℝ (m *ℕ T) (diff-ℝ R ρ)))))))
  approximate-schwarz-cauchy-series-ℂ
    g C K HK m T s ζ A Δ V ρ r R X Bζ ρ<R HX w w+1≤r r≤R t y Hy =
    chain-of-inequalities
      Δr *ℝ (magnitude-ℂ y *ℝ PN)
      ≤ (Δr *ℝ PN) *ℝ magnitude-ℂ y
        by
          leq-eq-ℝ
            ( ( ap-mul-ℝ refl (commutative-mul-ℝ _ _)) ∙
              ( inv (associative-mul-ℝ _ _ _)))
      ≤ real-ℕ (factorial-ℕ t) *ℝ Y
        by
          cauchy-estimate-series-ℂ g t w r w+1≤r y Hy
            ( Δ⁰⁺ *ℝ⁰⁺ power-ℝ⁰⁺ N P⁰⁺)
            ( Y)
            ( bound)
      ≤ real-ℕ (factorial-ℕ t) *ℝ
        ( Δr *ℝ (X *ℝ SN) +ℝ
          real-ℕ (interpolation-bound m T s) *ℝ (BN *ℝ (SN +ℝ PN)))
        by
          preserves-leq-left-mul-ℝ⁰⁺
            ( nonnegative-real-ℕ (factorial-ℕ t))
            ( preserves-leq-left-add-ℝ _ _ _ error-ineq)
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset

    N : ℕ
    N = m *ℕ T

    Δr : ℝ lzero
    Δr = real-ℕ Δ

    Δ⁰⁺ : ℝ⁰⁺ lzero
    Δ⁰⁺ = nonnegative-real-ℕ Δ

    ρ≤R : leq-ℝ ρ R
    ρ≤R = leq-le-ℝ ρ<R

    P⁰⁺ : ℝ⁰⁺ lzero
    P⁰⁺ = nonnegative-diff-leq-ℝ ρ≤R

    r⁰⁺ : ℝ⁰⁺ lzero
    r⁰⁺ = nonnegative-radius-cauchy-estimate-series-ℂ g t w r w+1≤r

    PN SN BN J : ℝ lzero
    PN = power-ℝ N (R -ℝ ρ)
    SN = power-ℝ N (r +ℝ ρ)
    BN = power-ℝ N ((R +ℝ ρ) +ℝ one-ℝ)
    J = real-ℕ (interpolation-bound m T s)

    Hg : is-entire-series-ℂ g
    Hg = is-entire-is-exponential-type-sequence-ℂ g C K HK

    known :
      (i : Fin m) → bounded-values-series-ℂ Δ⁰⁺ g (ζ i) T one-ℝ
    known i k k<T y' Hy' =
      tr
        ( λ z → leq-ℝ (Δr *ℝ magnitude-ℂ z) one-ℝ)
        ( eq-value-series-ℂ _ (ζ i)
          ( pr1 (V i k k<T))
          ( y')
          ( pr1 (pr2 (V i k k<T)))
          ( Hy'))
        ( pr2 (pr2 (V i k k<T)))

    E : ℝ lzero
    E =
      (one-ℝ *ℝ PN) *ℝ
      ( real-ℕ N *ℝ
        ( power-ℝ N
          ( ((R +ℝ ρ) +ℝ one-ℝ) *ℝ real-ℕ (growth-interpolation-ℕ T s)) *ℝ
          one-ℝ))

    Y : ℝ lzero
    Y = Δr *ℝ (X *ℝ SN) +ℝ E

    bound : (n : ℕ) →
      leq-ℝ ((Δr *ℝ PN) *ℝ partial-norm-series-ℂ g r n) Y
    bound n =
      transitive-leq-ℝ _ _ _
        ( approximate-schwarz-iteration-series-ℂ Δ⁰⁺ ρ R ρ≤R r⁰⁺ r≤R T s m g Hg
          ( ζ)
          ( A)
          ( Bζ)
          ( one-ℝ⁰⁺)
          ( known)
          ( one-ℝ⁰⁺)
          ( X)
          ( λ k →
            transitive-leq-ℝ _ _ _
              ( HX k)
              ( leq-eq-ℝ (left-unit-law-mul-ℝ _)))
          ( n))
        ( leq-eq-ℝ
          ( ( ap-mul-ℝ (commutative-mul-ℝ _ _) refl) ∙
            ( associative-mul-ℝ _ _ _) ∙
            ( ap-mul-ℝ (inv (left-unit-law-mul-ℝ _)) refl)))

    error-ineq : leq-ℝ E (J *ℝ (BN *ℝ (SN +ℝ PN)))
    error-ineq =
      chain-of-inequalities
        E
        ≤ J *ℝ (BN *ℝ PN)
          by
            leq-eq-ℝ
              ( ( ap-mul-ℝ
                  ( left-unit-law-mul-ℝ _)
                  ( ( ap-mul-ℝ refl (right-unit-law-mul-ℝ _)) ∙
                    ( eq-error-interpolation-ℝ m T s _))) ∙
                ( left-swap-mul-ℝ PN J BN) ∙
                ( ap-mul-ℝ refl (commutative-mul-ℝ PN BN)))
        ≤ J *ℝ (BN *ℝ SN +ℝ BN *ℝ PN)
          by
            preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ (interpolation-bound m T s))
              ( leq-right-add-real-ℝ⁰⁺ _
                ( BN *ℝ SN ,
                  is-nonnegative-power-radius-interpolation-ℝ m T ζ ρ R r Bζ ρ≤R
                    ( is-nonnegative-real-ℝ⁰⁺ r⁰⁺)))
        ≤ J *ℝ (BN *ℝ (SN +ℝ PN))
          by
            leq-eq-ℝ (ap-mul-ℝ refl (inv (left-distributive-mul-add-ℝ _ _ _)))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）．Newton 分解と $c_j$ の上界の考え方を，
  $P$ と $G$ に分けず，割り算の反復に誤差項を持ち回す形に組み替えた（`Schwarz/Newton`・`Schwarz/Values`・`Schwarz/Iteration`）．
  同じ役割の文献版は P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*,
  Compositio Math. **28** (1974), Lemma 7 pp. 168–169（周回積分による）（未確認）．
- 段階 A の `Gelfond/Schwarz`（G1）の組み立て方と `Schwarz/Division`・`Schwarz/Cauchy`・`Schwarz/Iteration`
  （自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`power-mul-ℝ`，`distributive-power-mul-ℝ`），
  `elementary-number-theory/multiplication-natural-numbers`（`associative-mul-ℕ`，`commutative-mul-ℕ`）．
