# 近似零点の Schwarz–Cauchy の補助：誤差つきの Schwarz の反復

`approximate-schwarz-cauchy-series-ℂ`（`GelfondSchneider.Gelfond.Approximate.Schwarz`）の補助モジュール．

段階 A の `Schwarz/Iteration` の，近似零点版．$\Delta \ge 0$，$0 \le r \le R$，$\rho \le R$，
$P = R - \rho$，$S = r + \rho$，$\kappa = (2T(s+1))^T$（`growth-interpolation-ℕ T s`），
$L = (R + \rho + 1)\kappa$ とおく．係数列 $g$，$N$，$\mu$ について次の性質を
`approximate-schwarz-bound-series-ℂ g N μ` と書く：

> すべての $c \ge 0$ と $X$ について，すべての $n$ で $c\lVert g\rVert_{R,n} \le X$ なら，すべての $n$ で
> $cP^N\cdot\Delta\lVert g\rVert_{r,n} \le \Delta X S^N + cP^N\cdot N L^N \mu$．

- $N = 0$ は半径についての単調性から（`approximate-schwarz-bound-zero-series-ℂ`）．
- 点 $a$（$\lvert a\rvert \le \rho$）での値 $c_1$ が $\Delta\lvert c_1\rvert \le \mu$ を満たし，商 $q$ が
  `approximate-schwarz-bound q N (κμ)` を満たすなら，`approximate-schwarz-bound g (N+1) μ`
  （`approximate-schwarz-bound-step-series-ℂ`）．$\lVert g\rVert_r \le \lvert c_1\rvert + S\lVert q\rVert_r$（`Schwarz/Newton`），
  $c(R-\rho)\lVert q\rVert_R \le X$（段階 A の `leq-norm-quotient-series-ℂ`）と
  $\mu + S N L^N\kappa\mu \le (N+1)L^{N+1}\mu$（$S\kappa \le L$，$1 \le L$）による．
- 互いに $1/s$ 以上離れた $m$ 個の点で $k < T$ 階の値が $\Delta\lvert\cdot\rvert \le \mu$ なら
  `approximate-schwarz-bound g (m T) μ`（`approximate-schwarz-iteration-series-ℂ`）．
  段階 A と同じく $m$ の帰納法で，最後の点で $T$ 回割る．既知の値の上界は `Schwarz/Values` で移す．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Approximate.Schwarz.Iteration where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.negation
open import foundation.transport-along-identifications

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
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

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Division
open import GelfondSchneider.Gelfond.Schwarz.Iteration
  using (leq-partial-norm-radius-series-ℂ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (leq-one-exp-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Schwarz.Newton
open import GelfondSchneider.Gelfond.Approximate.Schwarz.Values
```

</details>

## 補題

```agda
abstract
  leq-one-growth-interpolation-ℕ :
    (T s : ℕ) → leq-ℕ 1 (growth-interpolation-ℕ T s)
  leq-one-growth-interpolation-ℕ zero-ℕ s = refl-leq-ℕ 1
  leq-one-growth-interpolation-ℕ (succ-ℕ T) s =
    leq-one-exp-ℕ (base-interpolation-ℕ (succ-ℕ T) s) (succ-ℕ T)
      ( leq-one-base-interpolation-ℕ (succ-ℕ T) s (leq-zero-ℕ T))

  leq-one-power-ℝ :
    (L : ℝ lzero) → leq-ℝ one-ℝ L → (k : ℕ) → leq-ℝ one-ℝ (power-ℝ k L)
  leq-one-power-ℝ L H zero-ℕ = leq-eq-ℝ (inv (power-zero-ℝ L))
  leq-one-power-ℝ L H (succ-ℕ k) =
    transitive-leq-ℝ _ _ _
      ( transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (inv (power-succ-ℝ k L)))
        ( preserves-leq-right-mul-ℝ⁰⁺ L⁰⁺' (leq-one-power-ℝ L H k)))
      ( transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ L)))
        ( H))
    where
    L⁰⁺' : ℝ⁰⁺ lzero
    L⁰⁺' =
      ( L ,
        transitive-leq-ℝ _ _ _ H (is-nonnegative-real-ℝ⁰⁺ one-ℝ⁰⁺))

  eq-succ-mul-real-ℕ :
    (N : ℕ) (Z : ℝ lzero) →
    Z +ℝ real-ℕ N *ℝ Z ＝ real-ℕ (succ-ℕ N) *ℝ Z
  eq-succ-mul-real-ℕ N Z =
    ( commutative-add-ℝ _ _) ∙
    ( ap-add-ℝ
      ( refl)
      ( ( inv (left-unit-law-mul-ℝ Z)) ∙
        ( ap-mul-ℝ (inv eq-one-real-ℕ) refl))) ∙
    ( inv (right-distributive-mul-add-ℝ _ _ _)) ∙
    ( ap-mul-ℝ (add-real-ℕ N 1) refl)
```

## 誤差つきの Schwarz の上界

```agda
module _
  (Δ : ℝ⁰⁺ lzero) (ρ R : ℝ lzero) (ρ≤R : leq-ℝ ρ R)
  (r : ℝ⁰⁺ lzero) (r≤R : leq-ℝ (real-ℝ⁰⁺ r) R)
  (T s : ℕ)
  where

  private
    Δr P S L : ℝ lzero
    Δr = real-ℝ⁰⁺ Δ
    P = R -ℝ ρ
    S = real-ℝ⁰⁺ r +ℝ ρ
    L = ((R +ℝ ρ) +ℝ one-ℝ) *ℝ real-ℕ (growth-interpolation-ℕ T s)

    κ : ℕ
    κ = growth-interpolation-ℕ T s

    P⁰⁺ : ℝ⁰⁺ lzero
    P⁰⁺ = nonnegative-diff-leq-ℝ ρ≤R

    R⁰⁺ : ℝ⁰⁺ lzero
    R⁰⁺ = (R , transitive-leq-ℝ _ _ _ r≤R (is-nonnegative-real-ℝ⁰⁺ r))

  approximate-schwarz-bound-series-ℂ :
    (ℕ → ℂ lzero) → ℕ → ℝ lzero → UU (lsuc lzero)
  approximate-schwarz-bound-series-ℂ g N μ =
    (c : ℝ⁰⁺ lzero) (X : ℝ lzero) →
    ((n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g R n) X) →
    (n : ℕ) →
    leq-ℝ
      ( (real-ℝ⁰⁺ c *ℝ power-ℝ N P) *ℝ
        ( Δr *ℝ partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n))
      ( Δr *ℝ (X *ℝ power-ℝ N S) +ℝ
        (real-ℝ⁰⁺ c *ℝ power-ℝ N P) *ℝ
        (real-ℕ N *ℝ (power-ℝ N L *ℝ μ)))

  abstract
    approximate-schwarz-bound-zero-series-ℂ :
      (g : ℕ → ℂ lzero) (μ : ℝ⁰⁺ lzero) →
      approximate-schwarz-bound-series-ℂ g 0 (real-ℝ⁰⁺ μ)
    approximate-schwarz-bound-zero-series-ℂ g μ c X K n =
      chain-of-inequalities
        (real-ℝ⁰⁺ c *ℝ power-ℝ 0 P) *ℝ
        ( Δr *ℝ partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)
        ≤ Δr *ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)
          by
            leq-eq-ℝ
              ( ( ap-mul-ℝ
                  ( ( ap-mul-ℝ refl (power-zero-ℝ P)) ∙
                    ( right-unit-law-mul-ℝ _))
                  ( refl)) ∙
                ( left-swap-mul-ℝ _ Δr _))
        ≤ Δr *ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g R n)
          by
            preserves-leq-left-mul-ℝ⁰⁺ Δ
              ( preserves-leq-left-mul-ℝ⁰⁺ c
                ( leq-partial-norm-radius-series-ℂ g r R⁰⁺ r≤R n))
        ≤ Δr *ℝ (X *ℝ power-ℝ 0 S)
          by
            preserves-leq-left-mul-ℝ⁰⁺ Δ
              ( transitive-leq-ℝ _ _ _
                ( leq-eq-ℝ
                  ( inv
                    ( ( ap-mul-ℝ refl (power-zero-ℝ S)) ∙
                      ( right-unit-law-mul-ℝ X))))
                ( K n))
        ≤ Δr *ℝ (X *ℝ power-ℝ 0 S) +ℝ E
          by leq-left-add-real-ℝ⁰⁺ _ (E , is-nonnegative-E)
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      E : ℝ lzero
      E =
        (real-ℝ⁰⁺ c *ℝ power-ℝ 0 P) *ℝ
        (real-ℕ 0 *ℝ (power-ℝ 0 L *ℝ real-ℝ⁰⁺ μ))
      is-nonnegative-E : is-nonnegative-ℝ E
      is-nonnegative-E =
        tr
          ( λ x → is-nonnegative-ℝ ((real-ℝ⁰⁺ c *ℝ power-ℝ 0 P) *ℝ x))
          ( ap-mul-ℝ
            ( refl)
            ( ( inv (left-unit-law-mul-ℝ _)) ∙
              ( ap-mul-ℝ (inv (power-zero-ℝ L)) refl)))
          ( is-nonnegative-real-ℝ⁰⁺
            ( ( c *ℝ⁰⁺ power-ℝ⁰⁺ 0 P⁰⁺) *ℝ⁰⁺
              ( nonnegative-real-ℕ 0 *ℝ⁰⁺ μ)))
```

### 一段

```agda
  abstract
    approximate-schwarz-bound-step-series-ℂ :
      (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (a : ℂ lzero) →
      leq-ℝ (magnitude-ℂ a) ρ → (μ : ℝ⁰⁺ lzero) →
      leq-ℝ
        ( Δr *ℝ magnitude-ℂ (remainder-quotient-series-ℂ g Hg a))
        ( real-ℝ⁰⁺ μ) →
      (N : ℕ) →
      approximate-schwarz-bound-series-ℂ
        ( quotient-series-ℂ g Hg a)
        ( N)
        ( real-ℕ κ *ℝ real-ℝ⁰⁺ μ) →
      approximate-schwarz-bound-series-ℂ g (succ-ℕ N) (real-ℝ⁰⁺ μ)
    approximate-schwarz-bound-step-series-ℂ g Hg a |a|≤ρ μ Hc N B c X K n =
      chain-of-inequalities
        cP' *ℝ (Δr *ℝ partial-norm-series-ℂ g r' n)
        ≤ cP' *ℝ (Δr *ℝ (C1 +ℝ S *ℝ Q))
          by
            preserves-leq-left-mul-ℝ⁰⁺ cP'⁰⁺
              ( preserves-leq-left-mul-ℝ⁰⁺ Δ
                ( transitive-leq-ℝ _ _ _
                  ( preserves-leq-left-add-ℝ C1 _ _
                    ( preserves-leq-right-mul-ℝ⁰⁺
                      ( Q , is-nonnegative-partial-norm-series-ℂ q r n)
                      ( preserves-leq-left-add-ℝ r' _ _ |a|≤ρ)))
                  ( leq-partial-norm-newton-quotient-series-ℂ g Hg a r n)))
        ≤ cP' *ℝ (Δr *ℝ C1) +ℝ S *ℝ (cP *ℝ (Δr *ℝ Q))
          by
            leq-eq-ℝ
              ( ( ap-mul-ℝ refl (left-distributive-mul-add-ℝ _ _ _)) ∙
                ( left-distributive-mul-add-ℝ _ _ _) ∙
                ( ap-add-ℝ
                  ( refl)
                  ( ( ap-mul-ℝ eq-cP' (left-swap-mul-ℝ Δr S Q)) ∙
                    ( left-swap-mul-ℝ cP S _))))
        ≤ cP' *ℝ real-ℝ⁰⁺ μ +ℝ S *ℝ (Δr *ℝ (X *ℝ power-ℝ N S) +ℝ cP *ℝ Eq)
          by
            preserves-leq-add-ℝ
              ( preserves-leq-left-mul-ℝ⁰⁺ cP'⁰⁺ Hc)
              ( preserves-leq-left-mul-ℝ⁰⁺ S⁰⁺
                ( B (c *ℝ⁰⁺ P⁰⁺) X
                  ( leq-norm-quotient-series-ℂ g Hg a ρ R |a|≤ρ ρ≤R c X K)
                  ( n)))
        ≤ Δr *ℝ (X *ℝ power-ℝ (succ-ℕ N) S) +ℝ
          cP' *ℝ (real-ℝ⁰⁺ μ +ℝ S *ℝ Eq)
          by
            leq-eq-ℝ
              ( ( ap-add-ℝ refl (left-distributive-mul-add-ℝ _ _ _)) ∙
                ( left-swap-add-ℝ _ _ _) ∙
                ( ap-add-ℝ
                  ( ( left-swap-mul-ℝ S Δr _) ∙
                    ( ap-mul-ℝ
                      ( refl)
                      ( ( left-swap-mul-ℝ S X _) ∙
                        ( ap-mul-ℝ refl (inv (power-succ-ℝ' N S))))))
                  ( ( ap-add-ℝ
                      ( refl)
                      ( ( left-swap-mul-ℝ S cP Eq) ∙
                        ( ap-mul-ℝ (inv eq-cP') refl))) ∙
                    ( inv (left-distributive-mul-add-ℝ _ _ _)))))
        ≤ Δr *ℝ (X *ℝ power-ℝ (succ-ℕ N) S) +ℝ
          cP' *ℝ (real-ℕ (succ-ℕ N) *ℝ (power-ℝ (succ-ℕ N) L *ℝ real-ℝ⁰⁺ μ))
          by
            preserves-leq-left-add-ℝ _ _ _
              ( preserves-leq-left-mul-ℝ⁰⁺ cP'⁰⁺ error-ineq)
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      q : ℕ → ℂ lzero
      q = quotient-series-ℂ g Hg a
      r' : ℝ lzero
      r' = real-ℝ⁰⁺ r
      μr : ℝ lzero
      μr = real-ℝ⁰⁺ μ
      C1 Q : ℝ lzero
      C1 = magnitude-ℂ (remainder-quotient-series-ℂ g Hg a)
      Q = partial-norm-series-ℂ q r' n
      cP' cP Eq : ℝ lzero
      cP' = real-ℝ⁰⁺ c *ℝ power-ℝ (succ-ℕ N) P
      cP = (real-ℝ⁰⁺ c *ℝ P) *ℝ power-ℝ N P
      Eq = real-ℕ N *ℝ (power-ℝ N L *ℝ (real-ℕ κ *ℝ μr))
      cP'⁰⁺ : ℝ⁰⁺ lzero
      cP'⁰⁺ = c *ℝ⁰⁺ power-ℝ⁰⁺ (succ-ℕ N) P⁰⁺
      eq-cP' : cP' ＝ cP
      eq-cP' =
        ( ap-mul-ℝ refl (power-succ-ℝ' N P)) ∙
        ( inv (associative-mul-ℝ _ _ _))
      ρ⁰⁺ : ℝ⁰⁺ lzero
      ρ⁰⁺ = (ρ , transitive-leq-ℝ _ _ _ |a|≤ρ (is-nonnegative-magnitude-ℂ a))
      S⁰⁺ : ℝ⁰⁺ lzero
      S⁰⁺ = r +ℝ⁰⁺ ρ⁰⁺
      B⁰⁺ : ℝ⁰⁺ lzero
      B⁰⁺ = (R⁰⁺ +ℝ⁰⁺ ρ⁰⁺) +ℝ⁰⁺ one-ℝ⁰⁺
      leq-one-B : leq-ℝ one-ℝ (real-ℝ⁰⁺ B⁰⁺)
      leq-one-B = leq-right-add-real-ℝ⁰⁺ one-ℝ (R⁰⁺ +ℝ⁰⁺ ρ⁰⁺)
      leq-one-L : leq-ℝ one-ℝ L
      leq-one-L =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺ B⁰⁺
            ( preserves-leq-real-ℕ {1} {κ}
              ( leq-one-growth-interpolation-ℕ T s)))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-right-mul-ℝ⁰⁺ one-ℝ⁰⁺ leq-one-B)
            ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ one-ℝ))))
      L⁰⁺ : ℝ⁰⁺ lzero
      L⁰⁺ =
        ( L ,
          transitive-leq-ℝ _ _ _ leq-one-L
            ( is-nonnegative-real-ℝ⁰⁺ one-ℝ⁰⁺))
      leq-Sκ-L : leq-ℝ (S *ℝ real-ℕ κ) L
      leq-Sκ-L =
        preserves-leq-right-mul-ℝ⁰⁺
          ( nonnegative-real-ℕ κ)
          ( transitive-leq-ℝ _ _ _
            ( leq-left-add-real-ℝ⁰⁺ _ one-ℝ⁰⁺)
            ( preserves-leq-right-add-ℝ ρ _ _ r≤R))
      error-ineq :
        leq-ℝ
          ( μr +ℝ S *ℝ Eq)
          ( real-ℕ (succ-ℕ N) *ℝ (power-ℝ (succ-ℕ N) L *ℝ μr))
      error-ineq =
        chain-of-inequalities
          μr +ℝ S *ℝ Eq
          ≤ μr +ℝ real-ℕ N *ℝ (power-ℝ N L *ℝ ((S *ℝ real-ℕ κ) *ℝ μr))
            by
              leq-eq-ℝ
                ( ap-add-ℝ
                  ( refl)
                  ( ( left-swap-mul-ℝ S _ _) ∙
                    ( ap-mul-ℝ
                      ( refl)
                      ( ( left-swap-mul-ℝ S _ _) ∙
                        ( ap-mul-ℝ
                          ( refl)
                          ( inv (associative-mul-ℝ S _ μr)))))))
          ≤ μr +ℝ real-ℕ N *ℝ (power-ℝ N L *ℝ (L *ℝ μr))
            by
              preserves-leq-left-add-ℝ μr _ _
                ( preserves-leq-left-mul-ℝ⁰⁺
                  ( nonnegative-real-ℕ N)
                  ( preserves-leq-left-mul-ℝ⁰⁺
                    ( power-ℝ⁰⁺ N L⁰⁺)
                    ( preserves-leq-right-mul-ℝ⁰⁺ μ leq-Sκ-L)))
          ≤ power-ℝ (succ-ℕ N) L *ℝ μr +ℝ
            real-ℕ N *ℝ (power-ℝ (succ-ℕ N) L *ℝ μr)
            by
              preserves-leq-add-ℝ
                ( transitive-leq-ℝ _ _ _
                  ( preserves-leq-right-mul-ℝ⁰⁺ μ
                    ( leq-one-power-ℝ L leq-one-L (succ-ℕ N)))
                  ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ μr))))
                ( leq-eq-ℝ
                  ( ap-mul-ℝ
                    ( refl)
                    ( ( inv (associative-mul-ℝ _ _ _)) ∙
                      ( ap-mul-ℝ (inv (power-succ-ℝ N L)) refl))))
          ≤ real-ℕ (succ-ℕ N) *ℝ (power-ℝ (succ-ℕ N) L *ℝ μr)
            by leq-eq-ℝ (eq-succ-mul-real-ℕ N _)
```

### 反復

```agda
  approximate-schwarz-iteration-series-ℂ :
    (m : ℕ) (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    (ζ : Fin m → ℂ lzero) →
    ( (i j : Fin m) → ¬ (i ＝ j) →
      leq-ℝ one-ℝ (real-ℕ s *ℝ magnitude-ℂ (add-ℂ (ζ i) (neg-ℂ (ζ j))))) →
    ((i : Fin m) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) →
    (μ : ℝ⁰⁺ lzero) →
    ((i : Fin m) → bounded-values-series-ℂ Δ g (ζ i) T (real-ℝ⁰⁺ μ)) →
    approximate-schwarz-bound-series-ℂ g (m *ℕ T) (real-ℝ⁰⁺ μ)

  approximate-schwarz-inner-series-ℂ :
    (m T' : ℕ) (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    (ζ : Fin (succ-ℕ m) → ℂ lzero) →
    ( (i j : Fin (succ-ℕ m)) → ¬ (i ＝ j) →
      leq-ℝ one-ℝ (real-ℕ s *ℝ magnitude-ℂ (add-ℂ (ζ i) (neg-ℂ (ζ j))))) →
    ((i : Fin (succ-ℕ m)) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) →
    (μ : ℝ⁰⁺ lzero) →
    ((i : Fin m) → bounded-values-series-ℂ Δ g (ζ (inl i)) T (real-ℝ⁰⁺ μ)) →
    bounded-values-series-ℂ Δ g (ζ (inr star)) T' (real-ℝ⁰⁺ μ) →
    approximate-schwarz-bound-series-ℂ g (m *ℕ T +ℕ T') (real-ℝ⁰⁺ μ)

  approximate-schwarz-iteration-series-ℂ zero-ℕ g Hg ζ A B μ V =
    approximate-schwarz-bound-zero-series-ℂ g μ
  approximate-schwarz-iteration-series-ℂ (succ-ℕ m) g Hg ζ A B μ V =
    approximate-schwarz-inner-series-ℂ m T g Hg ζ A B μ
      ( λ i → V (inl i))
      ( V (inr star))

  approximate-schwarz-inner-series-ℂ m zero-ℕ g Hg ζ A B μ V V' =
    approximate-schwarz-iteration-series-ℂ m g Hg
      ( λ i → ζ (inl i))
      ( λ i j n → A (inl i) (inl j) (λ p → n (is-injective-inl p)))
      ( λ i → B (inl i))
      ( μ)
      ( V)
  approximate-schwarz-inner-series-ℂ m (succ-ℕ T') g Hg ζ A B μ V V' =
    approximate-schwarz-bound-step-series-ℂ g Hg a (B (inr star)) μ Hc
      ( m *ℕ T +ℕ T')
      ( approximate-schwarz-inner-series-ℂ m T'
        ( quotient-series-ℂ g Hg a)
        ( is-entire-quotient-series-ℂ g Hg a)
        ( ζ)
        ( A)
        ( B)
        ( nonnegative-real-ℕ (growth-interpolation-ℕ T s) *ℝ⁰⁺ μ)
        ( λ i →
          bounded-values-quotient-apart-series-ℂ Δ T s g Hg a (ζ (inl i)) T μ
            ( refl-leq-ℕ T)
            ( A (inl i) (inr star) neq-inl-inr)
            ( Hc)
            ( V i))
        ( weaken-bounded-values-series-ℂ Δ _ a T' _ _
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-right-mul-ℝ⁰⁺ μ
              ( preserves-leq-real-ℕ {1} {growth-interpolation-ℕ T s}
                ( leq-one-growth-interpolation-ℕ T s)))
            ( leq-eq-ℝ
              ( ( inv (left-unit-law-mul-ℝ _)) ∙
                ( ap-mul-ℝ (inv eq-one-real-ℕ) refl))))
          ( bounded-values-quotient-center-series-ℂ Δ g Hg a T' _ V')))
    where
    a : ℂ lzero
    a = ζ (inr star)
    Hc :
      leq-ℝ
        ( real-ℝ⁰⁺ Δ *ℝ magnitude-ℂ (remainder-quotient-series-ℂ g Hg a))
        ( real-ℝ⁰⁺ μ)
    Hc = V' 0 star _ (is-value-remainder-quotient-series-ℂ g Hg a)
```

## 参考文献

- STRUCTURE.md §5（`approximate-schwarz-cauchy-series-ℂ`）— Newton 分解で $\zeta_0$ を $T$ 回，$\zeta_1$ を $T$ 回，… と割り，
  値の上界が一段ごとに $(2Ts')^T$ 倍になること（自前の構成）．ここでは $P$ と $G$ に分けず，
  割り算の反復の中で $\lVert g\rVert_r \le \lvert c_1\rvert + (r+\rho)\lVert q\rVert_r$ の誤差項を直接持ち回した（自前の構成）．
- 段階 A の `Gelfond/Schwarz/Iteration`（`schwarz-bound-step-series-ℂ`，`schwarz-iteration-series-ℂ`）
  — 帰納法の形（$m$ と最後の点での回数の二重帰納法，$c$ 倍の形）をそのまま使った（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`power-succ-ℝ`，`power-succ-ℝ'`），
  `real-numbers/addition-nonnegative-real-numbers`（`leq-left-add-real-ℝ⁰⁺`，`leq-right-add-real-ℝ⁰⁺`）．
