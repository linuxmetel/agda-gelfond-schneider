# 外挿の一段（段階 B）：精度が正の場合

`Gelfond.Approximate.Extrapolation` の `approximate-extrapolation-step` を，精度 $\Delta \ge 1$ の場合に示す
（`approximate-extrapolation-step-positive-precision`）．

近似 Liouville 定数の存在（`approximate-liouville-coordinate-system-ℂ`）は使わない．主張は定数 $c_0$ とその性質を仮定として受け取る．

$t_1 < T_1 = (M+1)^6$，$h_1 < M+1$ を固定し，$n = (L+1)^2$，$\nu = M^7$，$K = L(1+\Lambda)$，
$Q = M^3 - M\Lambda$，$P = 2M\Lambda + 1$，$S = M^3 + M\Lambda + 1$，$V = 2M^3 + 1$，$X = nB\,3^{KM^3}$ とおく．

1. `auxiliary-series-ℂ` で $F$．`approximate-schwarz-cauchy-series-ℂ` を $\zeta_i = i\lambda$（$i < M$），位数 $M^6$，
   $\rho = M\Lambda$，$r = M\Lambda+1$，$R = M^3$ に使う．
   値の仮定は `auxiliary-series-ℂ` の値 $F_k(i)$ と $(\mathrm{II}')^\Delta_M$ で満たす．
   補間の項は（c1）で $\Delta XP^\nu$ 以下になり，$\Delta$ で約して $\lvert F_{t_1}(h_1)\rvert Q^\nu \le 2\,t_1!\,XP^\nu$．
2. 外挿の不等式（$c_0 + 3$）と $D \le D_{\max}$ から $D\ell^\ast\lvert F\rvert \le 2$．
3. `error-vector-auxiliary-approximate`，`leq-sup-norm-vector-auxiliary-coordinate-data`，近似 Liouville，予算から，
   `Extrapolation/Real` の `leq-approximate-extrapolation-ℝ` で $\Delta\lvert F\rvert \le 1$．

```agda
module GelfondSchneider.Gelfond.Approximate.Extrapolation.Step where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation
open import foundation.unit-type
open import foundation.transport-along-identifications
open import foundation.binary-transport

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import group-theory.abelian-groups

open import commutative-algebra.commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Analysis.Magnitude
  using (is-nonnegative-magnitude-ℂ)
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (eq-zero-commutative-ring-ℂ₀)
open import GelfondSchneider.Analysis.Exponential.Addition
  using (dist-ℂ ; symmetric-dist-ℂ ; leq-magnitude-dist-ℂ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using
    ( eq-mul-real-ℕ
    ; eq-power-real-ℕ
    ; eq-diff-real-ℕ
    ; le-real-ℕ
    ; magnitude-mul-complex-ℕ
    ; leq-magnitude-mul-complex-ℕ
    ; complex-ℕ-add-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Step
  using (leq-magnitude-node-auxiliary-ℂ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (leq-one-exp-ℕ)
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using (auxiliary-series-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Schwarz
  using (approximate-schwarz-cauchy-series-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Errors
  using (error-vector-auxiliary-approximate)
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using (leq-sup-norm-vector-auxiliary-coordinate-data)
open import GelfondSchneider.Gelfond.Approximate.Extrapolation.Arithmetic
open import GelfondSchneider.Gelfond.Approximate.Extrapolation.Real
```

</details>

## 次元 $d \ge 1$

$d = 0$ なら $\mathrm{ev}(u)$ は空の和で $0$ になり，$\mathrm{ev}(u) = 1$ に反する．

```agda
abstract
  leq-one-dim-linear-combination-ℂ :
    (d : ℕ) (e : Fin d → ℂ lzero) (u : Fin d → ℤ) →
    linear-combination-ℂ d e u ＝ one-ℂ → leq-ℕ 1 d
  leq-one-dim-linear-combination-ℂ zero-ℕ e u q =
    ex-falso (neq-zero-one-ℂ (inv eq-zero-commutative-ring-ℂ₀ ∙ q))
  leq-one-dim-linear-combination-ℂ (succ-ℕ d) e u q = star
```

## 点 $i\lambda$ の間隔

$a < b$ なら $b\lambda - a\lambda = (b-a)\lambda$ で，$\lvert b\lambda - a\lambda\rvert \ge \lvert\lambda\rvert$．
よって $s\lvert\lambda\rvert \ge 1$ から $s\lvert i\lambda - j\lambda\rvert \ge 1$（$i \ne j$）．

```agda
abstract
  eq-diff-mul-complex-ℕ :
    (z : ℂ lzero) (a b : ℕ) → leq-ℕ a b →
    add-ℂ (mul-ℂ (complex-ℕ b) z) (neg-ℂ (mul-ℂ (complex-ℕ a) z)) ＝
    mul-ℂ (complex-ℕ (dist-ℕ a b)) z
  eq-diff-mul-complex-ℕ z a b H =
    ( ap
      ( λ u → add-ℂ (mul-ℂ u z) (neg-ℂ (mul-ℂ (complex-ℕ a) z)))
      ( ap complex-ℕ (inv eq-b) ∙ complex-ℕ-add-ℕ k a)) ∙
    ( ap
      ( λ u → add-ℂ u (neg-ℂ (mul-ℂ (complex-ℕ a) z)))
      ( right-distributive-mul-add-ℂ (complex-ℕ k) (complex-ℕ a) z)) ∙
    ( is-retraction-right-subtraction-Ab
      ( ab-Commutative-Ring commutative-ring-ℂ₀)
      ( mul-ℂ (complex-ℕ a) z)
      ( mul-ℂ (complex-ℕ k) z))
    where
    k : ℕ
    k = dist-ℕ a b
    eq-b : k +ℕ a ＝ b
    eq-b = commutative-add-ℕ k a ∙ is-additive-right-inverse-dist-ℕ a b H

  leq-one-dist-le-ℕ : (a b : ℕ) → le-ℕ a b → leq-ℕ 1 (dist-ℕ a b)
  leq-one-dist-le-ℕ a b K =
    leq-one-is-nonzero-ℕ (dist-ℕ a b)
      ( λ p →
        neq-le-ℕ K
          ( inv (right-unit-law-add-ℕ a) ∙
            ( ap (a +ℕ_) (inv p)) ∙
            ( is-additive-right-inverse-dist-ℕ a b (leq-le-ℕ a b K))))

  leq-magnitude-dist-mul-complex-ℕ :
    (z : ℂ lzero) (a b : ℕ) → le-ℕ a b →
    leq-ℝ
      ( magnitude-ℂ z)
      ( dist-ℂ (mul-ℂ (complex-ℕ b) z) (mul-ℂ (complex-ℕ a) z))
  leq-magnitude-dist-mul-complex-ℕ z a b K =
    transitive-leq-ℝ
      ( magnitude-ℂ z)
      ( real-ℕ (dist-ℕ a b) *ℝ magnitude-ℂ z)
      ( dist-ℂ (mul-ℂ (complex-ℕ b) z) (mul-ℂ (complex-ℕ a) z))
      ( leq-eq-ℝ
        ( inv
          ( ( ap magnitude-ℂ (eq-diff-mul-complex-ℕ z a b (leq-le-ℕ a b K))) ∙
            ( magnitude-mul-complex-ℕ (dist-ℕ a b) z))))
      ( transitive-leq-ℝ
        ( magnitude-ℂ z)
        ( real-ℕ 1 *ℝ magnitude-ℂ z)
        ( real-ℕ (dist-ℕ a b) *ℝ magnitude-ℂ z)
        ( preserves-leq-coefficient-real-ℕ 1 (dist-ℕ a b) (magnitude-ℂ z)
          ( is-nonnegative-magnitude-ℂ z)
          ( leq-one-dist-le-ℕ a b K))
        ( leq-eq-ℝ (inv (left-unit-law-mul-ℝ (magnitude-ℂ z)))))

  leq-one-spacing-extrapolation :
    (λ' : ℂ lzero) (s : ℕ) → leq-ℝ one-ℝ (real-ℕ s *ℝ magnitude-ℂ λ') →
    (M : ℕ) (i j : Fin M) → ¬ (i ＝ j) →
    leq-ℝ
      ( one-ℝ)
      ( real-ℕ s *ℝ
        magnitude-ℂ
          ( add-ℂ
            ( mul-ℂ (complex-ℕ (nat-Fin M i)) λ')
            ( neg-ℂ (mul-ℂ (complex-ℕ (nat-Fin M j)) λ'))))
  leq-one-spacing-extrapolation λ' s Hs M i j n =
    transitive-leq-ℝ
      ( one-ℝ)
      ( real-ℕ s *ℝ magnitude-ℂ λ')
      ( real-ℕ s *ℝ dist-ℂ (ζ i) (ζ j))
      ( preserves-leq-left-mul-real-ℕ s leq-dist)
      ( Hs)
    where
    ζ : Fin M → ℂ lzero
    ζ k = mul-ℂ (complex-ℕ (nat-Fin M k)) λ'
    leq-dist : leq-ℝ (magnitude-ℂ λ') (dist-ℂ (ζ i) (ζ j))
    leq-dist =
      rec-coproduct
        ( λ K →
          transitive-leq-ℝ
            ( magnitude-ℂ λ')
            ( dist-ℂ (ζ j) (ζ i))
            ( dist-ℂ (ζ i) (ζ j))
            ( leq-eq-ℝ (symmetric-dist-ℂ (ζ j) (ζ i)))
            ( leq-magnitude-dist-mul-complex-ℕ λ' (nat-Fin M i) (nat-Fin M j) K))
        ( rec-coproduct
          ( λ e → ex-falso (n (is-injective-nat-Fin M e)))
          ( leq-magnitude-dist-mul-complex-ℕ λ' (nat-Fin M j) (nat-Fin M i)))
        ( linear-le-ℕ (nat-Fin M i) (nat-Fin M j))
```

## 実数への書き換え

```agda
abstract
  eq-real-upper-bound-schwarz-extrapolation :
    (t Δ X a J b c : ℕ) →
    real-ℕ t *ℝ
      ( real-ℕ Δ *ℝ (real-ℕ X *ℝ real-ℕ a) +ℝ
        real-ℕ J *ℝ (real-ℕ b *ℝ (real-ℕ a +ℝ real-ℕ c))) ＝
    real-ℕ (t *ℕ (Δ *ℕ (X *ℕ a) +ℕ J *ℕ (b *ℕ (a +ℕ c))))
  eq-real-upper-bound-schwarz-extrapolation t Δ X a J b c =
    ( ap
      ( real-ℕ t *ℝ_)
      ( ( ap-add-ℝ
          ( ap (real-ℕ Δ *ℝ_) (eq-mul-real-ℕ X a) ∙ eq-mul-real-ℕ Δ (X *ℕ a))
          ( ( ap
              ( real-ℕ J *ℝ_)
              ( ( ap (real-ℕ b *ℝ_) (add-real-ℕ a c)) ∙
                ( eq-mul-real-ℕ b (a +ℕ c)))) ∙
            ( eq-mul-real-ℕ J (b *ℕ (a +ℕ c))))) ∙
        ( add-real-ℕ (Δ *ℕ (X *ℕ a)) (J *ℕ (b *ℕ (a +ℕ c)))))) ∙
    ( eq-mul-real-ℕ t _)
```

## 主な証明

```agda
module _
  (E : ℂ lzero → ℂ lzero) (HE : is-exponential-function-ℂ E)
  where

  approximate-extrapolation-step-positive-precision :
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
    (Δ : ℕ) → leq-ℕ 1 Δ →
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
  approximate-extrapolation-step-positive-precision
    λ' β s Hs η 𝒜 Hη c₀ Hc₀ Λ Hλ Hβ L p B HB Hp M A HA (H< , Hineq)
    Δ HΔ HΔc1 Hbudget HM t₁ h₁ Ht₁ Hh₁ =
    leq-approximate-extrapolation-ℝ
      ( magnitude-ℂ y)
      ( magnitude-ℂ ev-W)
      ( η)
      ( is-nonnegative-magnitude-ℂ y)
      ( is-nonnegative-magnitude-ℂ ev-W)
      ( Hη)
      ( D) (ℓ) (ℓ*) (Eₙ) (Δ) (d)
      ( leq-one-denominator-auxiliary-coordinate-data 𝒟 L t₁ h₁)
      ( Hd)
      ( leq-twenty-seven-liouville-bound-approximate c₀ (nB *ℕ A))
      ( leq-two)
      ( leq-ev-W)
      ( leq-D-y)
      ( Hc₀ (nB *ℕ A) W sup-W)
      ( leq-coefficient-real-ℕ _ budget η Hη
        ( leq-budget-c2-extrapolation nB Err ℓ Δ d HnB HErr)
        ( Hbudget))
      ( leq-coefficient-real-ℕ _ budget η Hη
        ( leq-budget-c3-extrapolation nB Err ℓ Δ d HΔ)
        ( Hbudget))
      ( leq-coefficient-real-ℕ _ budget η Hη
        ( leq-budget-c5-extrapolation nB Err ℓ Δ d
          ( leq-one-liouville-bound-approximate c₀ (nB *ℕ A))
          ( HΔ)
          ( Hd))
        ( Hbudget))
    where
    α γ : ℂ lzero
    α = E λ'
    γ = E (mul-ℂ β λ')

    𝒟 : coordinate-data 3
    𝒟 = data-approximate-coordinate-system-ℂ 𝒜

    n nB K T₁ ν mT MΛ M³ Q P S V X J : ℕ
    n = number-of-unknowns-auxiliary L
    nB = n *ℕ B
    K = L *ℕ succ-ℕ Λ
    T₁ = exp-ℕ (succ-ℕ M) 6
    ν = exp-ℕ M 7
    mT = M *ℕ exp-ℕ M 6
    MΛ = M *ℕ Λ
    M³ = exp-ℕ M 3
    Q = dist-ℕ M³ MΛ
    P = succ-ℕ (2 *ℕ MΛ)
    S = succ-ℕ (M³ +ℕ MΛ)
    V = succ-ℕ (2 *ℕ M³)
    X = nB *ℕ exp-ℕ 3 (K *ℕ M³)
    J = interpolation-bound M (exp-ℕ M 6) s

    d Err ℓ ℓ* Eₙ D budget : ℕ
    d = dim-approximate-coordinate-system-ℂ 𝒜
    Err =
      error-term-approximate
        ( size-approximate-coordinate-system-ℂ 𝒜)
        ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
        ( L)
        ( T₁)
        ( succ-ℕ M)
    ℓ = liouville-bound-approximate c₀ (nB *ℕ A)
    ℓ* = liouville-bound-approximate (c₀ +ℕ 3) (nB *ℕ A)
    Eₙ = nB *ℕ Err
    D = denominator-auxiliary-coordinate-data 𝒟 L t₁ h₁
    budget = budget-extrapolation nB Err ℓ Δ d

    y : ℂ lzero
    y = auxiliary-value-ℂ L p α β γ t₁ h₁

    leq-MΛ-M³ : MΛ ≤-ℕ M³
    leq-MΛ-M³ = leq-le-ℕ MΛ M³ H<

    Ht₁' : t₁ ≤-ℕ T₁
    Ht₁' = leq-le-ℕ t₁ T₁ Ht₁

    Hh₁' : h₁ ≤-ℕ M
    Hh₁' = leq-le-succ-ℕ h₁ M Hh₁

    HnB : 1 ≤-ℕ nB
    HnB = leq-one-mul-ℕ n B (leq-one-exp-ℕ (succ-ℕ L) 2 star) HB

    HErr : 1 ≤-ℕ Err
    HErr =
      leq-one-error-term-approximate
        ( size-approximate-coordinate-system-ℂ 𝒜)
        ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
        ( L)
        ( T₁)
        ( succ-ℕ M)
        ( star)

    Hd : 1 ≤-ℕ d
    Hd =
      leq-one-dim-linear-combination-ℂ d
        ( generator-approximate-coordinate-system-ℂ 𝒜)
        ( unit-coordinate-data 𝒟)
        ( eq-unit-approximate-coordinate-system-ℂ 𝒜)

    -- 1. 上界（approximate-schwarz-cauchy-series-ℂ）
    series :
      Σ ( ℕ → ℂ lzero)
        ( λ F →
          ( is-exponential-type-sequence-ℂ F nB K) ×
          ( ( (t h : ℕ) →
              is-value-series-ℂ
                ( iterated-derivative-series-ℂ t F)
                ( mul-ℂ (complex-ℕ h) λ')
                ( auxiliary-value-ℂ L p α β γ t h)) ×
            ( (R : ℕ) →
              leq-norm-series-ℂ F
                ( real-ℕ R)
                ( real-ℕ (nB *ℕ exp-ℕ 3 (K *ℕ R))))))
    series =
      auxiliary-series-ℂ E HE λ' β L p B Hp K
        ( leq-magnitude-node-auxiliary-ℂ L Λ β Hβ)

    F : ℕ → ℂ lzero
    F = pr1 series

    ζ : Fin M → ℂ lzero
    ζ i = mul-ℂ (complex-ℕ (nat-Fin M i)) λ'

    eq-ν : mT ＝ ν
    eq-ν = commutative-mul-ℕ M (exp-ℕ M 6)

    eq-diff : diff-ℝ (real-ℕ M³) (real-ℕ MΛ) ＝ real-ℕ Q
    eq-diff =
      ( ap
        ( λ x → diff-ℝ (real-ℕ x) (real-ℕ MΛ))
        ( inv (is-additive-right-inverse-dist-ℕ MΛ M³ leq-MΛ-M³))) ∙
      ( eq-diff-real-ℕ MΛ (dist-ℕ MΛ M³)) ∙
      ( ap real-ℕ (commutative-dist-ℕ MΛ M³))

    eq-add : add-ℝ (real-ℕ (succ-ℕ MΛ)) (real-ℕ MΛ) ＝ real-ℕ P
    eq-add =
      ( add-real-ℕ (succ-ℕ MΛ) MΛ) ∙
      ( ap real-ℕ
        ( ( left-successor-law-add-ℕ MΛ MΛ) ∙
          ( ap succ-ℕ (inv (left-two-law-mul-ℕ MΛ)))))

    eq-S : add-ℝ (add-ℝ (real-ℕ M³) (real-ℕ MΛ)) one-ℝ ＝ real-ℕ S
    eq-S =
      ( ap (_+ℝ one-ℝ) (add-real-ℕ M³ MΛ)) ∙
      ( add-real-ℕ (M³ +ℕ MΛ) 1)

    eq-pow : (k : ℕ) → power-ℝ mT (real-ℕ k) ＝ real-ℕ (exp-ℕ k ν)
    eq-pow k =
      ( eq-power-real-ℕ mT k) ∙
      ( ap (λ e → real-ℕ (exp-ℕ k e)) eq-ν)

    leq-w :
      leq-ℝ
        ( add-ℝ (magnitude-ℂ (mul-ℂ (complex-ℕ h₁) λ')) one-ℝ)
        ( real-ℕ (succ-ℕ MΛ))
    leq-w =
      tr
        ( leq-ℝ (add-ℝ (magnitude-ℂ (mul-ℂ (complex-ℕ h₁) λ')) one-ℝ))
        ( add-real-ℕ MΛ 1)
        ( preserves-leq-right-add-ℝ one-ℝ _ _
          ( leq-magnitude-mul-complex-ℕ h₁ M Λ λ' Hh₁' Hλ))

    schwarz :
      leq-ℝ
        ( real-ℕ Δ *ℝ
          ( magnitude-ℂ y *ℝ power-ℝ mT (diff-ℝ (real-ℕ M³) (real-ℕ MΛ))))
        ( real-ℕ (factorial-ℕ t₁) *ℝ
          ( real-ℕ Δ *ℝ
            ( real-ℕ X *ℝ
              power-ℝ mT (add-ℝ (real-ℕ (succ-ℕ MΛ)) (real-ℕ MΛ))) +ℝ
            real-ℕ J *ℝ
            ( power-ℝ mT (add-ℝ (add-ℝ (real-ℕ M³) (real-ℕ MΛ)) one-ℝ) *ℝ
              ( power-ℝ mT (add-ℝ (real-ℕ (succ-ℕ MΛ)) (real-ℕ MΛ)) +ℝ
                power-ℝ mT (diff-ℝ (real-ℕ M³) (real-ℕ MΛ))))))
    schwarz =
      approximate-schwarz-cauchy-series-ℂ F nB K (pr1 (pr2 series))
        M (exp-ℕ M 6) s ζ
        ( leq-one-spacing-extrapolation λ' s Hs M)
        ( Δ)
        ( λ i k Hk →
          ( auxiliary-value-ℂ L p α β γ k (nat-Fin M i) ,
            pr1 (pr2 (pr2 series)) k (nat-Fin M i) ,
            HM k (nat-Fin M i) Hk (strict-upper-bound-nat-Fin M i)))
        ( real-ℕ MΛ)
        ( real-ℕ (succ-ℕ MΛ))
        ( real-ℕ M³)
        ( real-ℕ X)
        ( λ i →
          leq-magnitude-mul-complex-ℕ (nat-Fin M i) M Λ λ'
            ( leq-le-ℕ (nat-Fin M i) M (strict-upper-bound-nat-Fin M i))
            ( Hλ))
        ( le-real-ℕ MΛ M³ H<)
        ( pr2 (pr2 (pr2 series)) M³)
        ( mul-ℂ (complex-ℕ h₁) λ')
        ( leq-w)
        ( preserves-leq-real-ℕ {succ-ℕ MΛ} {M³} (leq-succ-le-ℕ MΛ M³ H<))
        ( t₁)
        ( y)
        ( pr1 (pr2 (pr2 series)) t₁ h₁)

    Qν Pν Sν R Z : ℕ
    Qν = exp-ℕ Q ν
    Pν = exp-ℕ P ν
    Sν = exp-ℕ S ν
    R = J *ℕ (Sν *ℕ (Pν +ℕ Qν))
    Z = factorial-ℕ t₁ *ℕ (X *ℕ Pν)

    schwarz-ℕ :
      leq-ℝ
        ( real-ℕ Δ *ℝ (magnitude-ℂ y *ℝ real-ℕ Qν))
        ( real-ℕ (factorial-ℕ t₁ *ℕ (Δ *ℕ (X *ℕ Pν) +ℕ R)))
    schwarz-ℕ =
      binary-tr leq-ℝ
        ( ap (λ u → real-ℕ Δ *ℝ (magnitude-ℂ y *ℝ u)) (ap (power-ℝ mT) eq-diff ∙ eq-pow Q))
        ( ( ap
            ( λ u →
              real-ℕ (factorial-ℕ t₁) *ℝ
              ( real-ℕ Δ *ℝ (real-ℕ X *ℝ u) +ℝ
                real-ℕ J *ℝ
                ( power-ℝ mT (add-ℝ (add-ℝ (real-ℕ M³) (real-ℕ MΛ)) one-ℝ) *ℝ
                  ( u +ℝ power-ℝ mT (diff-ℝ (real-ℕ M³) (real-ℕ MΛ))))))
            ( ap (power-ℝ mT) eq-add ∙ eq-pow P)) ∙
          ( ap
            ( λ u →
              real-ℕ (factorial-ℕ t₁) *ℝ
              ( real-ℕ Δ *ℝ (real-ℕ X *ℝ real-ℕ Pν) +ℝ
                real-ℕ J *ℝ
                ( power-ℝ mT (add-ℝ (add-ℝ (real-ℕ M³) (real-ℕ MΛ)) one-ℝ) *ℝ
                  ( real-ℕ Pν +ℝ u))))
            ( ap (power-ℝ mT) eq-diff ∙ eq-pow Q)) ∙
          ( ap
            ( λ u →
              real-ℕ (factorial-ℕ t₁) *ℝ
              ( real-ℕ Δ *ℝ (real-ℕ X *ℝ real-ℕ Pν) +ℝ
                real-ℕ J *ℝ (u *ℝ (real-ℕ Pν +ℝ real-ℕ Qν))))
            ( ap (power-ℝ mT) eq-S ∙ eq-pow S)) ∙
          ( eq-real-upper-bound-schwarz-extrapolation
            ( factorial-ℕ t₁) Δ X Pν J Sν Qν))
        ( schwarz)

    leq-interpolation : R ≤-ℕ Δ *ℕ (X *ℕ Pν)
    leq-interpolation =
      leq-interpolation-term-extrapolation J S P Q V ν X Δ
        ( leq-succ-add-extrapolation M³ MΛ leq-MΛ-M³)
        ( leq-succ-double-extrapolation M³ MΛ leq-MΛ-M³)
        ( leq-dist-extrapolation M³ MΛ leq-MΛ-M³)
        ( leq-one-mul-ℕ nB (exp-ℕ 3 (K *ℕ M³)) HnB (leq-one-exp-ℕ 3 (K *ℕ M³) star))
        ( star)
        ( HΔc1)

    upper-bound : leq-ℝ (magnitude-ℂ y *ℝ real-ℕ Qν) (real-ℕ (2 *ℕ Z))
    upper-bound =
      reflects-leq-left-mul-real-ℕ Δ HΔ _ _
        ( transitive-leq-ℝ
          ( real-ℕ Δ *ℝ (magnitude-ℂ y *ℝ real-ℕ Qν))
          ( real-ℕ (factorial-ℕ t₁ *ℕ (Δ *ℕ (X *ℕ Pν) +ℕ R)))
          ( real-ℕ Δ *ℝ real-ℕ (2 *ℕ Z))
          ( transitive-leq-ℝ
            ( real-ℕ (factorial-ℕ t₁ *ℕ (Δ *ℕ (X *ℕ Pν) +ℕ R)))
            ( real-ℕ (Δ *ℕ (2 *ℕ Z)))
            ( real-ℕ Δ *ℝ real-ℕ (2 *ℕ Z))
            ( leq-eq-ℝ (inv (eq-mul-real-ℕ Δ (2 *ℕ Z))))
            ( preserves-leq-real-ℕ
              ( leq-upper-bound-schwarz-extrapolation (factorial-ℕ t₁) Δ
                ( X *ℕ Pν)
                ( R)
                ( leq-interpolation))))
          ( schwarz-ℕ))

    -- 2. 外挿の不等式
    leq-two : leq-ℝ (real-ℕ (D *ℕ ℓ*) *ℝ magnitude-ℂ y) (real-ℕ 2)
    leq-two =
      leq-two-liouville-extrapolation-ℝ (magnitude-ℂ y) Qν Z D ℓ*
        ( left-side-extrapolation-inequality
          ( max-denominator-approximate-coordinate-system-ℂ 𝒜)
          ( c₀ +ℕ 3) Λ L M B A)
        ( upper-bound)
        ( leq-left-side-extrapolation-approximate
          ( max-denominator-approximate-coordinate-system-ℂ 𝒜)
          ( c₀ +ℕ 3) Λ L M B A D t₁
          ( leq-denominator-auxiliary-coordinate-data 𝒟 L t₁ h₁ T₁ M Ht₁' Hh₁')
          ( Ht₁'))
        ( Hineq)

    -- 3. 値の誤差と Liouville
    W : vector-coordinate-data 𝒟
    W = vector-auxiliary-coordinate-data 𝒟 L p t₁ h₁

    ev-W : ℂ lzero
    ev-W = ev-approximate-coordinate-system-ℂ 𝒜 W

    sup-W : sup-norm-vector-coordinate-data 𝒟 W ≤-ℕ nB *ℕ A
    sup-W =
      leq-sup-norm-vector-auxiliary-coordinate-data 𝒟 L p B Hp T₁ (succ-ℕ M)
        A HA t₁ h₁ Ht₁ Hh₁

    Dy : ℂ lzero
    Dy = mul-ℂ (complex-ℕ D) y

    error-W : leq-ℝ (dist-ℂ ev-W Dy) (real-ℕ Eₙ *ℝ η)
    error-W =
      error-vector-auxiliary-approximate α β γ η 𝒜 Hη L p B Hp T₁ (succ-ℕ M)
        t₁ h₁ Ht₁'
        ( leq-le-ℕ h₁ (succ-ℕ M) Hh₁)

    leq-ev-W :
      leq-ℝ (magnitude-ℂ ev-W) (real-ℕ Eₙ *ℝ η +ℝ real-ℕ D *ℝ magnitude-ℂ y)
    leq-ev-W =
      transitive-leq-ℝ
        ( magnitude-ℂ ev-W)
        ( magnitude-ℂ Dy +ℝ dist-ℂ ev-W Dy)
        ( real-ℕ Eₙ *ℝ η +ℝ real-ℕ D *ℝ magnitude-ℂ y)
        ( transitive-leq-ℝ
          ( magnitude-ℂ Dy +ℝ dist-ℂ ev-W Dy)
          ( real-ℕ D *ℝ magnitude-ℂ y +ℝ real-ℕ Eₙ *ℝ η)
          ( real-ℕ Eₙ *ℝ η +ℝ real-ℕ D *ℝ magnitude-ℂ y)
          ( leq-eq-ℝ (commutative-add-ℝ _ _))
          ( preserves-leq-add-ℝ
            ( leq-eq-ℝ (magnitude-mul-complex-ℕ D y))
            ( error-W)))
        ( leq-magnitude-dist-ℂ ev-W Dy)

    leq-D-y :
      leq-ℝ (real-ℕ D *ℝ magnitude-ℂ y) (magnitude-ℂ ev-W +ℝ real-ℕ Eₙ *ℝ η)
    leq-D-y =
      transitive-leq-ℝ
        ( real-ℕ D *ℝ magnitude-ℂ y)
        ( magnitude-ℂ ev-W +ℝ dist-ℂ Dy ev-W)
        ( magnitude-ℂ ev-W +ℝ real-ℕ Eₙ *ℝ η)
        ( preserves-leq-left-add-ℝ (magnitude-ℂ ev-W) _ _
          ( transitive-leq-ℝ
            ( dist-ℂ Dy ev-W)
            ( dist-ℂ ev-W Dy)
            ( real-ℕ Eₙ *ℝ η)
            ( error-W)
            ( leq-eq-ℝ (symmetric-dist-ℂ Dy ev-W))))
        ( tr
          ( λ u → leq-ℝ u (magnitude-ℂ ev-W +ℝ dist-ℂ Dy ev-W))
          ( magnitude-mul-complex-ℕ D y)
          ( leq-magnitude-dist-ℂ Dy ev-W))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）．
  構造は P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*,
  Compositio Math. **28** (1974), Theorem 3 の証明 pp. 171–174 に対応する（**未確認**）．
- 段階 A の `Gelfond.Extrapolation.Step`（`extrapolation-step`）— Schwarz の補題の当て方，実数への書き換え（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `complex-numbers/complex-numbers`（`neq-zero-one-ℂ`），
  `real-numbers/inequality-real-numbers`（`preserves-leq-real-ℕ`）．
