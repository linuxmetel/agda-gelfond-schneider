# 冪級数の評価の補助：Schwarz の補題の反復

`GelfondSchneider.Gelfond.Schwarz` の補助モジュール．

$0 \le r \le R$，$\rho \le R$ を固定し，$P = R - \rho$，$S = r + \rho$ とおく．
係数列 $g$ と $N$ について，次の性質を `schwarz-bound-series-ℂ g N` と書く：

> すべての $c \ge 0$ と $X$ について，すべての $n$ で $c\lVert g\rVert_{R,n} \le X$ なら，
> すべての $n$ で $c P^N \lVert g\rVert_{r,n} \le X S^N$．

（割り算を避けるため，上界を $c$ 倍した形で持ち回す．）

- $N = 0$ はノルムの半径についての単調性から（`schwarz-bound-zero-series-ℂ`）．
- $g(\zeta) = 0$，$\lvert\zeta\rvert \le \rho$ のとき，商 $q$ について `schwarz-bound q N` なら
  `schwarz-bound g (N+1)`（`schwarz-bound-step-series-ℂ`）．
  $c(R-\rho)\lVert q\rVert_R \le X$（`leq-norm-quotient-series-ℂ`）と
  $\lVert g\rVert_r = \lVert(z-\zeta)q\rVert_r \le (r+\rho)\lVert q\rVert_r$ による．
- 互いに離れた $m$ 個の点 $\zeta_i$（$\lvert\zeta_i\rvert \le \rho$）で位数 $T$ 以上の零点をもつ整函数型の $g$ は
  `schwarz-bound g (m T)` を満たす（`schwarz-iteration-series-ℂ`）．
  $m$ についての帰納法で，最後の点で $T$ 回割る（`schwarz-inner-series-ℂ`）．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz.Iteration where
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

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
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
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.apartness-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
open import GelfondSchneider.Gelfond.Schwarz.Basics
open import GelfondSchneider.Gelfond.Schwarz.Division
```

</details>

## ノルムについての補題

```agda
abstract
  eq-partial-norm-htpy-series-ℂ :
    (g h : ℕ → ℂ lzero) → ((k : ℕ) → g k ＝ h k) → (R : ℝ lzero) (n : ℕ) →
    partial-norm-series-ℂ g R n ＝ partial-norm-series-ℂ h R n
  eq-partial-norm-htpy-series-ℂ g h K R n =
    ( eq-partial-norm-series-ℂ g R n) ∙
    ( htpy-sum-ℕ-Commutative-Ring ℝ₀ n
      ( λ k → ap (λ x → magnitude-ℂ x *ℝ power-ℝ k R) (K k))) ∙
    ( inv (eq-partial-norm-series-ℂ h R n))

  leq-partial-norm-radius-series-ℂ :
    (g : ℕ → ℂ lzero) (r R : ℝ⁰⁺ lzero) →
    leq-ℝ (real-ℝ⁰⁺ r) (real-ℝ⁰⁺ R) → (n : ℕ) →
    leq-ℝ
      ( partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)
      ( partial-norm-series-ℂ g (real-ℝ⁰⁺ R) n)
  leq-partial-norm-radius-series-ℂ g r R r≤R n =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (inv (eq-partial-norm-series-ℂ g (real-ℝ⁰⁺ R) n)))
      ( transitive-leq-ℝ _ _ _
        ( preserves-leq-sum-ℕ-ℝ n _ _
          ( λ k _ →
            preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-magnitude-ℂ (g k))
              ( preserves-leq-power-real-ℝ⁰⁺ k r R r≤R)))
        ( leq-eq-ℝ (eq-partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)))
```

## 反復

```agda
is-apart-points-ℂ : (m : ℕ) → (Fin m → ℂ lzero) → UU lzero
is-apart-points-ℂ m ζ = (i j : Fin m) → ¬ (i ＝ j) → apart-ℂ (ζ i) (ζ j)

is-apart-inl-points-ℂ :
  (m : ℕ) (ζ : Fin (succ-ℕ m) → ℂ lzero) → is-apart-points-ℂ (succ-ℕ m) ζ →
  is-apart-points-ℂ m (λ i → ζ (inl i))
is-apart-inl-points-ℂ m ζ A i j n =
  A (inl i) (inl j) (λ p → n (is-injective-inl p))

module _
  (ρ R : ℝ lzero) (ρ≤R : leq-ℝ ρ R)
  (r : ℝ⁰⁺ lzero) (r≤R : leq-ℝ (real-ℝ⁰⁺ r) R)
  where

  private
    P S : ℝ lzero
    P = R -ℝ ρ
    S = real-ℝ⁰⁺ r +ℝ ρ

    P⁰⁺ : ℝ⁰⁺ lzero
    P⁰⁺ = nonnegative-diff-leq-ℝ ρ≤R

    R⁰⁺ : ℝ⁰⁺ lzero
    R⁰⁺ = (R , transitive-leq-ℝ _ _ _ r≤R (is-nonnegative-real-ℝ⁰⁺ r))

  schwarz-bound-series-ℂ : (ℕ → ℂ lzero) → ℕ → UU (lsuc lzero)
  schwarz-bound-series-ℂ g N =
    (c : ℝ⁰⁺ lzero) (X : ℝ lzero) →
    ((n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g R n) X) →
    (n : ℕ) →
    leq-ℝ
      ( (real-ℝ⁰⁺ c *ℝ power-ℝ N P) *ℝ
        partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n)
      ( X *ℝ power-ℝ N S)

  abstract
    schwarz-bound-zero-series-ℂ :
      (g : ℕ → ℂ lzero) → schwarz-bound-series-ℂ g 0
    schwarz-bound-zero-series-ℂ g c X K n =
      chain-of-inequalities
        (real-ℝ⁰⁺ c *ℝ power-ℝ 0 P) *ℝ partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n
        ≤ real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g (real-ℝ⁰⁺ r) n
          by
            leq-eq-ℝ
              ( ap-mul-ℝ
                ( ( ap-mul-ℝ refl (power-zero-ℝ P)) ∙
                  ( right-unit-law-mul-ℝ _))
                ( refl))
        ≤ real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g R n
          by
            preserves-leq-left-mul-ℝ⁰⁺ c
              ( leq-partial-norm-radius-series-ℂ g r R⁰⁺ r≤R n)
        ≤ X
          by K n
        ≤ X *ℝ power-ℝ 0 S
          by
            leq-eq-ℝ
              ( inv
                ( ( ap-mul-ℝ refl (power-zero-ℝ S)) ∙
                  ( right-unit-law-mul-ℝ X)))
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset

    schwarz-bound-step-series-ℂ :
      (g : ℕ → ℂ lzero) (Hg : is-entire-series-ℂ g) (ζ : ℂ lzero) →
      leq-ℝ (magnitude-ℂ ζ) ρ → is-value-series-ℂ g ζ zero-ℂ → (N : ℕ) →
      schwarz-bound-series-ℂ (quotient-series-ℂ g Hg ζ) N →
      schwarz-bound-series-ℂ g (succ-ℕ N)
    schwarz-bound-step-series-ℂ g Hg ζ |ζ|≤ρ H0 N B c X K n =
      chain-of-inequalities
        (real-ℝ⁰⁺ c *ℝ power-ℝ (succ-ℕ N) P) *ℝ partial-norm-series-ℂ g r' n
        ≤ (real-ℝ⁰⁺ c *ℝ power-ℝ (succ-ℕ N) P) *ℝ
          (S *ℝ partial-norm-series-ℂ q r' n)
          by
            preserves-leq-left-mul-ℝ⁰⁺
              ( c *ℝ⁰⁺ power-ℝ⁰⁺ (succ-ℕ N) P⁰⁺)
              ( norm-ineq)
        ≤ S *ℝ
          ( ((real-ℝ⁰⁺ c *ℝ P) *ℝ power-ℝ N P) *ℝ
            partial-norm-series-ℂ q r' n)
          by
            leq-eq-ℝ
              ( ( ap-mul-ℝ
                  ( ( ap-mul-ℝ refl (power-succ-ℝ' N P)) ∙
                    ( inv (associative-mul-ℝ _ P _)))
                  ( refl)) ∙
                ( left-swap-mul-ℝ _ S _))
        ≤ S *ℝ (X *ℝ power-ℝ N S)
          by
            preserves-leq-left-mul-ℝ⁰⁺ S⁰⁺
              ( B (c *ℝ⁰⁺ P⁰⁺) X
                ( leq-norm-quotient-series-ℂ g Hg ζ ρ R |ζ|≤ρ ρ≤R c X K)
                ( n))
        ≤ X *ℝ power-ℝ (succ-ℕ N) S
          by
            leq-eq-ℝ
              ( ( left-swap-mul-ℝ S X _) ∙
                ( ap-mul-ℝ refl (inv (power-succ-ℝ' N S))))
      where
      open inequality-reasoning-Large-Poset ℝ-Large-Poset
      q : ℕ → ℂ lzero
      q = quotient-series-ℂ g Hg ζ
      r' : ℝ lzero
      r' = real-ℝ⁰⁺ r
      ρ⁰⁺ : ℝ⁰⁺ lzero
      ρ⁰⁺ = (ρ , transitive-leq-ℝ _ _ _ |ζ|≤ρ (is-nonnegative-magnitude-ℂ ζ))
      S⁰⁺ : ℝ⁰⁺ lzero
      S⁰⁺ = r +ℝ⁰⁺ ρ⁰⁺
      norm-ineq :
        leq-ℝ
          ( partial-norm-series-ℂ g r' n)
          ( S *ℝ partial-norm-series-ℂ q r' n)
      norm-ineq =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-right-mul-ℝ⁰⁺
            ( partial-norm-series-ℂ q r' n ,
              is-nonnegative-partial-norm-series-ℂ q r n)
            ( preserves-leq-left-add-ℝ r' _ _ |ζ|≤ρ))
          ( transitive-leq-ℝ _ _ _
            ( leq-norm-mul-linear-series-ℂ ζ q r n)
            ( leq-eq-ℝ
              ( eq-partial-norm-htpy-series-ℂ g _
                ( eq-mul-linear-quotient-series-ℂ g Hg ζ H0)
                ( r')
                ( n))))

  schwarz-iteration-series-ℂ :
    (m T : ℕ) (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    (ζ : Fin m → ℂ lzero) → is-apart-points-ℂ m ζ →
    ((i : Fin m) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) →
    ((i : Fin m) → vanishes-to-order-series-ℂ g (ζ i) T) →
    schwarz-bound-series-ℂ g (m *ℕ T)

  schwarz-inner-series-ℂ :
    (m T T' : ℕ) (g : ℕ → ℂ lzero) → is-entire-series-ℂ g →
    (ζ : Fin (succ-ℕ m) → ℂ lzero) → is-apart-points-ℂ (succ-ℕ m) ζ →
    ((i : Fin (succ-ℕ m)) → leq-ℝ (magnitude-ℂ (ζ i)) ρ) →
    ((i : Fin m) → vanishes-to-order-series-ℂ g (ζ (inl i)) T) →
    vanishes-to-order-series-ℂ g (ζ (inr star)) T' →
    schwarz-bound-series-ℂ g (m *ℕ T +ℕ T')

  schwarz-iteration-series-ℂ zero-ℕ T g Hg ζ A B V =
    schwarz-bound-zero-series-ℂ g
  schwarz-iteration-series-ℂ (succ-ℕ m) T g Hg ζ A B V =
    schwarz-inner-series-ℂ m T T g Hg ζ A B (λ i → V (inl i)) (V (inr star))

  schwarz-inner-series-ℂ m T zero-ℕ g Hg ζ A B V V' =
    schwarz-iteration-series-ℂ m T g Hg
      ( λ i → ζ (inl i))
      ( is-apart-inl-points-ℂ m ζ A)
      ( λ i → B (inl i))
      ( V)
  schwarz-inner-series-ℂ m T (succ-ℕ T') g Hg ζ A B V V' =
    schwarz-bound-step-series-ℂ g Hg (ζ (inr star)) (B (inr star)) H0
      ( m *ℕ T +ℕ T')
      ( schwarz-inner-series-ℂ m T T'
        ( quotient-series-ℂ g Hg (ζ (inr star)))
        ( is-entire-quotient-series-ℂ g Hg (ζ (inr star)))
        ( ζ)
        ( A)
        ( B)
        ( λ i →
          vanishes-quotient-apart-series-ℂ g Hg (ζ (inr star)) H0
            ( ζ (inl i))
            ( A (inl i) (inr star) neq-inl-inr)
            ( T)
            ( V i))
        ( vanishes-quotient-center-series-ℂ g Hg (ζ (inr star)) H0 T' V'))
    where
    H0 : is-value-series-ℂ g (ζ (inr star)) zero-ℂ
    H0 = V' 0 star
```

## 参考文献

- ℓ¹ 形の Schwarz の補題（STRUCTURE.md §4.2）— Schwarz の補題を，$(z-\zeta)$ での割り算を
  $mT$ 回繰り返して $\lVert g\rVert_r \le \lVert g\rVert_R((r+\rho)/(R-\rho))^{mT}$ を出す方針
  （自前の構成．特定の文献には依っていない）．
- agda-unimath の `real-numbers.powers-real-numbers`（`power-succ-ℝ'`，`preserves-leq-power-real-ℝ⁰⁺`），
  `univalent-combinatorics.standard-finite-types`（`Fin (succ-ℕ m) = Fin m + unit`），
  `foundation.coproduct-types`（`is-injective-inl`，`neq-inl-inr`）．ソースで型を確かめて使った．
