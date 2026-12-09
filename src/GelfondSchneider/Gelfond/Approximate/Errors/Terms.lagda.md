# 値の誤差：項の座標と補助函数のベクトル

`Gelfond.Approximate.Errors` の補助モジュール．$(\alpha,\beta,\gamma)$ の誤差 $\eta$ の近似座標系 $\mathcal A$ で，

- `leq-error-term-auxiliary-approximate`：$t \le T$，$h \le H$ なら
  $\bigl\lvert\mathrm{ev}(w(t,h,a,b)) - D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}\bigr\rvert \le \mathrm{Err}(T,H)\,\eta$．
- `leq-error-vector-auxiliary-approximate`：$\lvert p\rvert \le B$ なら
  $\lvert\mathrm{ev}(W(t,h)) - D_{t,h}F_t(h)\rvert \le nB\,\mathrm{Err}(T,H)\,\eta$．

$U$ の評価，ℓ¹ ノルムの積・冪の評価は `Gelfond.Approximate.CoordinateData` の補題を使う．

導出（`Gelfond.Approximate.Errors` の $W$ の誤差の節）：$w = C\cdot((PQ)R)$，$P = v_{ab}^t$，$Q = g_\alpha^{ah}$，$R = g_\gamma^{bh}$．
$Y = 3(L+1)U^3(G+1)$，$N_v = 2(L+1)U^2$ とすると，三つの底の ℓ¹ ノルムは $N_v$ 以下で $Y_{N_v} \le Y$．
因子 $z^n$ については $\lVert z^n\rVert_1, G\lVert z^n\rVert_1 \le Y^{n+1}$，$\lvert\mathrm{ev}(z)^n\rvert \le Y^n$，誤差 $\le nY^n\eta$．
積の一段（`leq-mul-step-error-approximate`）を二回使うと $(PQ)R$ の誤差は $(2 + t + ah + bh)Y^{t+ah+bh+4}\eta$ 以下，
$C \le Y^{(L-a)h + (L-b)h}$ を掛けて $\mathrm{Err}(T,H)\eta$ 以下になる．

```agda
module GelfondSchneider.Gelfond.Approximate.Errors.Terms where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
  using
    ( leq-size-coordinate-data ;
      leq-l1-norm-mul-vector-coordinate-data ;
      leq-l1-norm-power-vector-coordinate-data)
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using
    ( mul-complex-ℕ ;
      power-complex-ℕ ;
      rearrange-ev-coordinate-term-auxiliary ;
      power-split-exponent-coordinate-term-auxiliary)
open import GelfondSchneider.Sums.Inequalities
  using (leq-bound-sum-fin-sequence-ℕ)
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using
    ( left-mul-double-sum-auxiliary-ℂ ;
      htpy-double-sum-auxiliary-ℂ)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
  using (mul-real-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Errors.Real
open import GelfondSchneider.Gelfond.Approximate.Errors.Arithmetic
open import GelfondSchneider.Gelfond.Approximate.Errors.Values
```

</details>

## 設定

```agda
module _
  {α β γ : ℂ lzero} {η : ℝ lzero}
  (𝒜 : approximate-coordinate-system-ℂ 3 (triple-ℂ α β γ) η)
  (Hη : leq-ℝ zero-ℝ η)
  (L : ℕ)
  where

  private
    𝒟 : coordinate-data 3
    𝒟 = data-approximate-coordinate-system-ℂ 𝒜

    U G Y Nv : ℕ
    U = size-coordinate-data 𝒟
    G = generator-bound-approximate-coordinate-system-ℂ 𝒜
    Y = error-base-approximate U G L
    Nv = norm-node-error-term-approximate U L

    ev : vector-coordinate-data 𝒟 → ℂ lzero
    ev = ev-approximate-coordinate-system-ℂ 𝒜

    l1 : vector-coordinate-data 𝒟 → ℕ
    l1 = l1-norm-vector-coordinate-data 𝒟

    cα cβ cγ : ℕ
    cα = denominator-α-coordinate-data 𝒟
    cβ = denominator-β-coordinate-data 𝒟
    cγ = denominator-γ-coordinate-data 𝒟

    gα gβ gγ : vector-coordinate-data 𝒟
    gα = numerator-coordinate-data 𝒟 index-α-Fin-3
    gβ = numerator-coordinate-data 𝒟 index-β-Fin-3
    gγ = numerator-coordinate-data 𝒟 index-γ-Fin-3

    HU : leq-ℕ 1 U
    HU = star

    HY : leq-ℕ 1 Y
    HY = leq-one-error-base-approximate U G L HU

    HYN : leq-ℕ (power-error-base-approximate U G Nv) Y
    HYN = leq-power-error-base-error-term-approximate U G L HU

    HUY : leq-ℕ U Y
    HUY = leq-size-error-base-approximate U G L HU

    HGUY : leq-ℕ (G *ℕ U) Y
    HGUY =
      transitive-leq-ℕ (G *ℕ U) (power-error-base-approximate U G Nv) Y
        ( HYN)
        ( leq-mul-GU-power-error-base-approximate U G Nv HU)

    leq-l1-norm-unit : leq-ℕ (l1 (unit-coordinate-data 𝒟)) U
    leq-l1-norm-unit = pr1 (pr2 (leq-size-coordinate-data 3 𝒟))

    leq-l1-norm-numerator : (i : Fin 3) → leq-ℕ (l1 (numerator-coordinate-data 𝒟 i)) U
    leq-l1-norm-numerator = pr1 (pr2 (pr2 (leq-size-coordinate-data 3 𝒟)))

    leq-denominator : (i : Fin 3) → leq-ℕ (denominator-coordinate-data 𝒟 i) U
    leq-denominator = pr2 (pr2 (pr2 (leq-size-coordinate-data 3 𝒟)))
```

## 因子 $z^n$

```agda
  module _
    (z : vector-coordinate-data 𝒟) (Hz : leq-ℕ (l1 z) Nv) (n : ℕ)
    where

    abstract
      leq-norm-factor-approximate :
        leq-ℕ (l1 (power-vector-coordinate-data 𝒟 n z)) (exp-ℕ Y (succ-ℕ n))
      leq-norm-factor-approximate =
        leq-norm-factor-error-approximate U G Nv HU Y HYN n (l1 z)
          ( l1 (power-vector-coordinate-data 𝒟 n z))
          ( Hz)
          ( leq-l1-norm-power-vector-coordinate-data 3 𝒟 n z)

      leq-ev-factor-approximate :
        leq-ℝ
          ( magnitude-ℂ (ev (power-vector-coordinate-data 𝒟 n z)))
          ( real-ℕ (exp-ℕ Y (succ-ℕ n)))
      leq-ev-factor-approximate =
        transitive-leq-ℝ _ _ _
          ( preserves-leq-real-ℕ
            ( leq-generator-norm-factor-error-approximate U G Nv HU Y HYN n (l1 z)
              ( l1 (power-vector-coordinate-data 𝒟 n z))
              ( Hz)
              ( leq-l1-norm-power-vector-coordinate-data 3 𝒟 n z)))
          ( leq-magnitude-ev-approximate-coordinate-system-ℂ 𝒜
            ( power-vector-coordinate-data 𝒟 n z))

      leq-value-factor-approximate :
        leq-ℝ (magnitude-ℂ (power-ℂ₀ n (ev z))) (real-ℕ (exp-ℕ Y n))
      leq-value-factor-approximate =
        leq-magnitude-power-ℂ₀ n (ev z) Y
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-real-ℕ
              ( leq-value-factor-error-approximate U G Nv HU Y HYN n (l1 z)
                ( l1 (power-vector-coordinate-data 𝒟 n z))
                ( Hz)
                ( leq-l1-norm-power-vector-coordinate-data 3 𝒟 n z)))
            ( leq-magnitude-ev-approximate-coordinate-system-ℂ 𝒜 z))

      leq-error-factor-approximate :
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀ (ev (power-vector-coordinate-data 𝒟 n z)) (power-ℂ₀ n (ev z))))
          ( real-ℕ (n *ℕ exp-ℕ Y n) *ℝ η)
      leq-error-factor-approximate =
        transitive-leq-ℝ _ _ _
          ( leq-right-mul-real-ℕ η Hη _ _
            ( leq-error-factor-error-approximate U G Nv HU Y HYN n (l1 z)
              ( l1 (power-vector-coordinate-data 𝒟 n z))
              ( Hz)
              ( leq-l1-norm-power-vector-coordinate-data 3 𝒟 n z)))
          ( leq-error-power-vector-approximate-coordinate-system-ℂ 𝒜 Hη z Nv Hz n)
```

## 積の一段

```agda
  abstract
    leq-magnitude-mul-exp-approximate :
      (x y : ℂ lzero) (n₁ n₂ : ℕ) →
      leq-ℝ (magnitude-ℂ x) (real-ℕ (exp-ℕ Y n₁)) →
      leq-ℝ (magnitude-ℂ y) (real-ℕ (exp-ℕ Y n₂)) →
      leq-ℝ (magnitude-ℂ (mul-ℂ x y)) (real-ℕ (exp-ℕ Y (n₁ +ℕ n₂)))
    leq-magnitude-mul-exp-approximate x y n₁ n₂ Hx Hy =
      transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ
          ( ( mul-real-ℕ (exp-ℕ Y n₁) (exp-ℕ Y n₂)) ∙
            ( ap real-ℕ (inv (left-distributive-exp-add-ℕ Y n₁ n₂)))))
        ( transitive-leq-ℝ _ _ _
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ (exp-ℕ Y n₁)) Hy)
            ( preserves-leq-right-mul-ℝ⁰⁺ (nonnegative-magnitude-ℂ y) Hx))
          ( leq-eq-ℝ (distributive-magnitude-mul-ℂ x y)))

    leq-norm-mul-step-approximate :
      (V W : vector-coordinate-data 𝒟) (n₁ n₂ o₁ o₂ O : ℕ) →
      leq-ℕ (l1 V) (exp-ℕ Y (n₁ +ℕ o₁)) →
      leq-ℕ (l1 W) (exp-ℕ Y (n₂ +ℕ o₂)) →
      leq-ℕ (succ-ℕ (o₁ +ℕ o₂)) O →
      leq-ℕ (l1 (mul-vector-coordinate-data 𝒟 V W)) (exp-ℕ Y ((n₁ +ℕ n₂) +ℕ O))
    leq-norm-mul-step-approximate V W n₁ n₂ o₁ o₂ O HN₁ HN₂ HO =
      transitive-leq-ℕ
        ( l1 (mul-vector-coordinate-data 𝒟 V W))
        ( U *ℕ (l1 V *ℕ l1 W))
        ( exp-ℕ Y ((n₁ +ℕ n₂) +ℕ O))
        ( leq-norm-mul-step-error-approximate Y U n₁ n₂ o₁ o₂ O (l1 V) (l1 W)
          HY HUY HN₁ HN₂ HO)
        ( leq-l1-norm-mul-vector-coordinate-data 3 𝒟 V W)

    leq-ev-mul-step-approximate :
      (V W : vector-coordinate-data 𝒟) (n₁ n₂ o₁ o₂ O : ℕ) →
      leq-ℕ (l1 V) (exp-ℕ Y (n₁ +ℕ o₁)) →
      leq-ℕ (l1 W) (exp-ℕ Y (n₂ +ℕ o₂)) →
      leq-ℕ (succ-ℕ (o₁ +ℕ o₂)) O →
      leq-ℝ
        ( magnitude-ℂ (ev (mul-vector-coordinate-data 𝒟 V W)))
        ( real-ℕ (exp-ℕ Y ((n₁ +ℕ n₂) +ℕ O)))
    leq-ev-mul-step-approximate V W n₁ n₂ o₁ o₂ O HN₁ HN₂ HO =
      transitive-leq-ℝ _ _ _
        ( preserves-leq-real-ℕ
          ( transitive-leq-ℕ
            ( G *ℕ l1 (mul-vector-coordinate-data 𝒟 V W))
            ( (G *ℕ U) *ℕ (l1 V *ℕ l1 W))
            ( exp-ℕ Y ((n₁ +ℕ n₂) +ℕ O))
            ( leq-norm-mul-step-error-approximate Y (G *ℕ U) n₁ n₂ o₁ o₂ O
              ( l1 V) (l1 W) HY HGUY HN₁ HN₂ HO)
            ( concatenate-leq-eq-ℕ
              ( G *ℕ l1 (mul-vector-coordinate-data 𝒟 V W))
              ( preserves-leq-right-mul-ℕ G
                ( l1 (mul-vector-coordinate-data 𝒟 V W))
                ( U *ℕ (l1 V *ℕ l1 W))
                ( leq-l1-norm-mul-vector-coordinate-data 3 𝒟 V W))
              ( inv (associative-mul-ℕ G U (l1 V *ℕ l1 W))))))
        ( leq-magnitude-ev-approximate-coordinate-system-ℂ 𝒜
          ( mul-vector-coordinate-data 𝒟 V W))

    leq-error-mul-step-approximate :
      (V W : vector-coordinate-data 𝒟) (x y : ℂ lzero)
      (n₁ n₂ o₁ o₂ j₁ j₂ J K₁ K₂ : ℕ) →
      leq-ℕ (l1 V) (exp-ℕ Y (n₁ +ℕ o₁)) →
      leq-ℕ (l1 W) (exp-ℕ Y (n₂ +ℕ o₂)) →
      leq-ℝ (magnitude-ℂ (ev W)) (real-ℕ (exp-ℕ Y (n₂ +ℕ o₂))) →
      leq-ℝ (magnitude-ℂ x) (real-ℕ (exp-ℕ Y n₁)) →
      leq-ℝ
        ( magnitude-ℂ (diff-ℂ₀ (ev V) x))
        ( real-ℕ (K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁)) *ℝ η) →
      leq-ℝ
        ( magnitude-ℂ (diff-ℂ₀ (ev W) y))
        ( real-ℕ (K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂)) *ℝ η) →
      leq-ℕ (o₁ +ℕ o₂) J → leq-ℕ (j₁ +ℕ o₂) J → leq-ℕ (0 +ℕ j₂) J →
      leq-ℝ
        ( magnitude-ℂ
          ( diff-ℂ₀ (ev (mul-vector-coordinate-data 𝒟 V W)) (mul-ℂ x y)))
        ( real-ℕ (succ-ℕ (K₁ +ℕ K₂) *ℕ exp-ℕ Y ((n₁ +ℕ n₂) +ℕ J)) *ℝ η)
    leq-error-mul-step-approximate
      V W x y n₁ n₂ o₁ o₂ j₁ j₂ J K₁ K₂ HN₁ HN₂ Hg Hm He₁ He₂ HJ₁ HJ₂ HJ₃ =
      transitive-leq-ℝ _ _ _
        ( leq-right-mul-real-ℕ η Hη _ _
          ( leq-mul-step-error-approximate Y n₁ n₂ o₁ o₂ j₁ j₂ J K₁ K₂
            ( l1 V)
            ( l1 W)
            ( exp-ℕ Y (n₂ +ℕ o₂))
            ( exp-ℕ Y n₁)
            ( K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁))
            ( K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂))
            ( HY)
            ( HN₁)
            ( HN₂)
            ( refl-leq-ℕ (exp-ℕ Y (n₂ +ℕ o₂)))
            ( refl-leq-ℕ (exp-ℕ Y n₁))
            ( refl-leq-ℕ (K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁)))
            ( refl-leq-ℕ (K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂)))
            ( HJ₁)
            ( HJ₂)
            ( HJ₃)))
        ( leq-magnitude-diff-mul-ℂ₀ η Hη
          ( ev (mul-vector-coordinate-data 𝒟 V W))
          ( ev V)
          ( ev W)
          ( x)
          ( y)
          ( l1 V *ℕ l1 W)
          ( K₁ *ℕ exp-ℕ Y (n₁ +ℕ j₁))
          ( exp-ℕ Y (n₂ +ℕ o₂))
          ( exp-ℕ Y n₁)
          ( K₂ *ℕ exp-ℕ Y (n₂ +ℕ j₂))
          ( leq-error-mul-vector-approximate-coordinate-system-ℂ 𝒜 Hη V W)
          ( He₁)
          ( Hg)
          ( Hm)
          ( He₂))
```

## $v_{ab}$ の値と ℓ¹ ノルム

```agda
  abstract
    ev-coordinate-node-approximate :
      (a b : Fin (succ-ℕ L)) →
      ev (coordinate-node-auxiliary-coordinate-data 𝒟 L a b) ＝
      mul-ℂ (complex-ℕ cβ) (node-auxiliary-ℂ L β a b)
    ev-coordinate-node-approximate a b =
      ( ev-add-vector-approximate-coordinate-system-ℂ 𝒜 _ _) ∙
      ( ap-add-ℂ
        ( ( ev-scalar-mul-vector-approximate-coordinate-system-ℂ 𝒜 _
            ( unit-coordinate-data 𝒟)) ∙
          ( ap (mul-ℂ _) (ev-unit-approximate-coordinate-system-ℂ 𝒜)) ∙
          ( right-unit-law-mul-ℂ _) ∙
          ( mul-complex-ℕ (nat-Fin (succ-ℕ L) a) cβ) ∙
          ( commutative-mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) a)) (complex-ℕ cβ)))
        ( ( ev-scalar-mul-vector-approximate-coordinate-system-ℂ 𝒜 _ gβ) ∙
          ( ap (mul-ℂ _)
            ( ev-numerator-approximate-coordinate-system-ℂ 𝒜 index-β-Fin-3)) ∙
          ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
            ( complex-ℕ (nat-Fin (succ-ℕ L) b))
            ( complex-ℕ cβ)
            ( β)))) ∙
      ( inv
        ( left-distributive-mul-add-ℂ
          ( complex-ℕ cβ)
          ( complex-ℕ (nat-Fin (succ-ℕ L) a))
          ( mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β)))

    leq-succ-nat-Fin-approximate :
      (a : Fin (succ-ℕ L)) → leq-ℕ (nat-Fin (succ-ℕ L) a) (succ-ℕ L)
    leq-succ-nat-Fin-approximate a =
      transitive-leq-ℕ (nat-Fin (succ-ℕ L) a) L (succ-ℕ L)
        ( succ-leq-ℕ L)
        ( upper-bound-nat-Fin L a)

    leq-l1-norm-node-approximate :
      (a b : Fin (succ-ℕ L)) →
      leq-ℕ (l1 (coordinate-node-auxiliary-coordinate-data 𝒟 L a b)) Nv
    leq-l1-norm-node-approximate a b =
      transitive-leq-ℕ
        ( l1 (coordinate-node-auxiliary-coordinate-data 𝒟 L a b))
        ( l1 Vu +ℕ l1 Vg)
        ( Nv)
        ( concatenate-eq-leq-ℕ Nv
          ( ap-add-ℕ
            ( ( l1-norm-scalar-mul-vector-coordinate-data 𝒟
                ( int-ℕ (a' *ℕ cβ))
                ( unit-coordinate-data 𝒟)) ∙
              ( ap (_*ℕ l1 (unit-coordinate-data 𝒟)) (abs-int-ℕ (a' *ℕ cβ))))
            ( ( l1-norm-scalar-mul-vector-coordinate-data 𝒟 (int-ℕ b') gβ) ∙
              ( ap (_*ℕ l1 gβ) (abs-int-ℕ b'))))
          ( concatenate-leq-eq-ℕ
            ( ((a' *ℕ cβ) *ℕ l1 (unit-coordinate-data 𝒟)) +ℕ (b' *ℕ l1 gβ))
            ( preserves-leq-add-ℕ
              { m = (a' *ℕ cβ) *ℕ l1 (unit-coordinate-data 𝒟)}
              { m' = X}
              { n = b' *ℕ l1 gβ}
              { n' = X}
              ( concatenate-leq-eq-ℕ
                ( (a' *ℕ cβ) *ℕ l1 (unit-coordinate-data 𝒟))
                ( preserves-leq-mul-ℕ
                  ( a' *ℕ cβ)
                  ( succ-ℕ L *ℕ U)
                  ( l1 (unit-coordinate-data 𝒟))
                  ( U)
                  ( preserves-leq-mul-ℕ a' (succ-ℕ L) cβ U
                    ( leq-succ-nat-Fin-approximate a)
                    ( leq-denominator index-β-Fin-3))
                  ( leq-l1-norm-unit))
                ( associative-mul-ℕ (succ-ℕ L) U U))
              ( preserves-leq-mul-ℕ b' (succ-ℕ L) (l1 gβ) (U *ℕ U)
                ( leq-succ-nat-Fin-approximate b)
                ( transitive-leq-ℕ (l1 gβ) U (U *ℕ U)
                  ( leq-right-factor-ℕ U U HU)
                  ( leq-l1-norm-numerator index-β-Fin-3))))
            ( ap (_+ℕ X) (inv (left-unit-law-add-ℕ X)))))
        ( leq-l1-norm-add-vector-coordinate-data 𝒟 Vu Vg)
      where
      a' b' X : ℕ
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      X = succ-ℕ L *ℕ (U *ℕ U)
      Vu Vg : vector-coordinate-data 𝒟
      Vu =
        scalar-mul-vector-coordinate-data 𝒟
          ( int-ℕ (a' *ℕ cβ))
          ( unit-coordinate-data 𝒟)
      Vg = scalar-mul-vector-coordinate-data 𝒟 (int-ℕ b') gβ

    leq-l1-norm-numerator-approximate :
      (i : Fin 3) → leq-ℕ (l1 (numerator-coordinate-data 𝒟 i)) Nv
    leq-l1-norm-numerator-approximate i =
      transitive-leq-ℕ (l1 (numerator-coordinate-data 𝒟 i)) U Nv
        ( leq-size-norm-node-error-term-approximate U G L HU)
        ( leq-l1-norm-numerator i)
```

## 目標の値の書き換え（厳密）

$C\,(pq)r = D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$（$p = \mathrm{ev}(v_{ab})^t$ など）．段階 A の `ev-coordinate-term-auxiliary` の後半と同じ計算．

```agda
  module _
    (t h : ℕ) (a b : Fin (succ-ℕ L))
    where

    private
      a' b' A B C : ℕ
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      A = dist-ℕ L a' *ℕ h
      B = dist-ℕ L b' *ℕ h
      C = exp-ℕ cα A *ℕ exp-ℕ cγ B

      v : vector-coordinate-data 𝒟
      v = coordinate-node-auxiliary-coordinate-data 𝒟 L a b

      p q r : ℂ lzero
      p = power-ℂ₀ t (ev v)
      q = power-ℂ₀ (a' *ℕ h) (ev gα)
      r = power-ℂ₀ (b' *ℕ h) (ev gγ)

      P Q R : vector-coordinate-data 𝒟
      P = power-vector-coordinate-data 𝒟 t v
      Q = power-vector-coordinate-data 𝒟 (a' *ℕ h) gα
      R = power-vector-coordinate-data 𝒟 (b' *ℕ h) gγ

      target : ℂ lzero
      target =
        mul-ℂ
          ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
          ( mul-ℂ (power-ℂ₀ (a' *ℕ h) α) (power-ℂ₀ (b' *ℕ h) γ))

    abstract
      eq-target-term-auxiliary-approximate :
        mul-ℂ (complex-ℕ C) (mul-ℂ (mul-ℂ p q) r) ＝
        mul-ℂ (complex-ℕ (denominator-auxiliary-coordinate-data 𝒟 L t h)) target
      eq-target-term-auxiliary-approximate =
        ( ap-mul-ℂ
          ( ( mul-complex-ℕ (exp-ℕ cα A) (exp-ℕ cγ B)) ∙
            ( ap-mul-ℂ (power-complex-ℕ cα A) (power-complex-ℕ cγ B)))
          ( ap-mul-ℂ
            ( ap-mul-ℂ
              ( ( ap (power-ℂ₀ t) (ev-coordinate-node-approximate a b)) ∙
                ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                  t _ _))
              ( ( ap
                  ( power-ℂ₀ (a' *ℕ h))
                  ( ev-numerator-approximate-coordinate-system-ℂ 𝒜
                    index-α-Fin-3)) ∙
                ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                  ( a' *ℕ h) _ _)))
            ( ( ap
                ( power-ℂ₀ (b' *ℕ h))
                ( ev-numerator-approximate-coordinate-system-ℂ 𝒜 index-γ-Fin-3)) ∙
              ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                ( b' *ℕ h) _ _)))) ∙
        ( rearrange-ev-coordinate-term-auxiliary _ _ _ _ _ _ _ _) ∙
        ( ap
          ( λ z → mul-ℂ z target)
          ( ( ap-mul-ℂ
              ( inv (power-complex-ℕ cβ t))
              ( ( ap-mul-ℂ
                  ( power-split-exponent-coordinate-term-auxiliary
                    ( complex-ℕ cα) L a' h (upper-bound-nat-Fin L a))
                  ( power-split-exponent-coordinate-term-auxiliary
                    ( complex-ℕ cγ) L b' h (upper-bound-nat-Fin L b))) ∙
                ( inv
                  ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                    ( L *ℕ h)
                    ( complex-ℕ cα)
                    ( complex-ℕ cγ))) ∙
                ( ap (power-ℂ₀ (L *ℕ h)) (inv (mul-complex-ℕ cα cγ))) ∙
                ( inv (power-complex-ℕ (cα *ℕ cγ) (L *ℕ h))))) ∙
            ( inv
              ( mul-complex-ℕ
                ( exp-ℕ cβ t)
                ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))))))
```

## 項の誤差

```agda
      leq-error-mul-node-numerator-approximate :
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀ (ev (mul-vector-coordinate-data 𝒟 P Q)) (mul-ℂ p q)))
          ( real-ℕ (succ-ℕ (t +ℕ (a' *ℕ h)) *ℕ exp-ℕ Y ((t +ℕ (a' *ℕ h)) +ℕ 2)) *ℝ
            η)
      leq-error-mul-node-numerator-approximate =
        leq-error-mul-step-approximate P Q p q t (a' *ℕ h) 1 1 0 0 2 t (a' *ℕ h)
          ( leq-norm-factor-approximate v (leq-l1-norm-node-approximate a b) t)
          ( leq-norm-factor-approximate gα
            ( leq-l1-norm-numerator-approximate index-α-Fin-3)
            ( a' *ℕ h))
          ( leq-ev-factor-approximate gα
            ( leq-l1-norm-numerator-approximate index-α-Fin-3)
            ( a' *ℕ h))
          ( leq-value-factor-approximate v (leq-l1-norm-node-approximate a b) t)
          ( leq-error-factor-approximate v (leq-l1-norm-node-approximate a b) t)
          ( leq-error-factor-approximate gα
            ( leq-l1-norm-numerator-approximate index-α-Fin-3)
            ( a' *ℕ h))
          ( refl-leq-ℕ 2)
          ( star)
          ( star)

      leq-error-mul-term-approximate :
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀
              ( ev
                ( mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P Q) R))
              ( mul-ℂ (mul-ℂ p q) r)))
          ( real-ℕ
            ( succ-ℕ (succ-ℕ (t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) *ℕ
              exp-ℕ Y (((t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) +ℕ 4)) *ℝ
            η)
      leq-error-mul-term-approximate =
        leq-error-mul-step-approximate
          ( mul-vector-coordinate-data 𝒟 P Q)
          ( R)
          ( mul-ℂ p q)
          ( r)
          ( t +ℕ (a' *ℕ h))
          ( b' *ℕ h)
          3 1 2 0 4
          ( succ-ℕ (t +ℕ (a' *ℕ h)))
          ( b' *ℕ h)
          ( leq-norm-mul-step-approximate P Q t (a' *ℕ h) 1 1 3
            ( leq-norm-factor-approximate v (leq-l1-norm-node-approximate a b) t)
            ( leq-norm-factor-approximate gα
              ( leq-l1-norm-numerator-approximate index-α-Fin-3)
              ( a' *ℕ h))
            ( refl-leq-ℕ 3))
          ( leq-norm-factor-approximate gγ
            ( leq-l1-norm-numerator-approximate index-γ-Fin-3)
            ( b' *ℕ h))
          ( leq-ev-factor-approximate gγ
            ( leq-l1-norm-numerator-approximate index-γ-Fin-3)
            ( b' *ℕ h))
          ( leq-magnitude-mul-exp-approximate p q t (a' *ℕ h)
            ( leq-value-factor-approximate v (leq-l1-norm-node-approximate a b) t)
            ( leq-value-factor-approximate gα
              ( leq-l1-norm-numerator-approximate index-α-Fin-3)
              ( a' *ℕ h)))
          ( leq-error-mul-node-numerator-approximate)
          ( leq-error-factor-approximate gγ
            ( leq-l1-norm-numerator-approximate index-γ-Fin-3)
            ( b' *ℕ h))
          ( refl-leq-ℕ 4)
          ( star)
          ( star)

      leq-error-term-auxiliary-approximate :
        (T H : ℕ) → leq-ℕ t T → leq-ℕ h H →
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀
              ( ev (coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b))
              ( mul-ℂ
                ( complex-ℕ (denominator-auxiliary-coordinate-data 𝒟 L t h))
                ( target))))
          ( real-ℕ (error-term-approximate U G L T H) *ℝ η)
      leq-error-term-auxiliary-approximate T H Ht Hh =
        transitive-leq-ℝ _ _ _
          ( leq-right-mul-real-ℕ η Hη _ _
            ( leq-final-error-term-approximate U G L T H t h a' b' cα cγ
              ( succ-ℕ (succ-ℕ (t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) *ℕ
                exp-ℕ Y (((t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) +ℕ 4))
              ( HU)
              ( upper-bound-nat-Fin L a)
              ( upper-bound-nat-Fin L b)
              ( Ht)
              ( Hh)
              ( transitive-leq-ℕ cα U Y HUY (leq-denominator index-α-Fin-3))
              ( transitive-leq-ℕ cγ U Y HUY (leq-denominator index-γ-Fin-3))
              ( refl-leq-ℕ
                ( succ-ℕ (succ-ℕ (t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) *ℕ
                  exp-ℕ Y (((t +ℕ (a' *ℕ h)) +ℕ (b' *ℕ h)) +ℕ 4)))))
          ( transitive-leq-ℝ _ _ _
            ( leq-magnitude-diff-left-mul-complex-ℕ η Hη C
              ( ev (mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P Q) R))
              ( mul-ℂ (mul-ℂ p q) r)
              ( _)
              ( leq-error-mul-term-approximate))
            ( leq-eq-ℝ
              ( ap magnitude-ℂ
                ( ap-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
                  ( ev-scalar-mul-vector-approximate-coordinate-system-ℂ 𝒜
                    ( int-ℕ C)
                    ( mul-vector-coordinate-data 𝒟
                      ( mul-vector-coordinate-data 𝒟 P Q)
                      ( R)))
                  ( inv eq-target-term-auxiliary-approximate)))))
```

## 補助函数のベクトル $W$

```agda
  module _
    (p : coefficient-auxiliary L) (B : ℕ)
    (HB : (a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B)
    (T H t h : ℕ) (Ht : leq-ℕ t T) (Hh : leq-ℕ h H)
    where

    private
      D E : ℕ
      D = denominator-auxiliary-coordinate-data 𝒟 L t h
      E = error-term-approximate U G L T H

      w : Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-data 𝒟
      w = coordinate-term-auxiliary-coordinate-data 𝒟 L t h

      X : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
      X a b =
        mul-ℂ
          ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
          ( mul-ℂ
            ( power-ℂ₀ (nat-Fin (succ-ℕ L) a *ℕ h) α)
            ( power-ℂ₀ (nat-Fin (succ-ℕ L) b *ℕ h) γ))

    abstract
      eq-ev-vector-auxiliary-approximate :
        ev (vector-auxiliary-coordinate-data 𝒟 L p t h) ＝
        sum-ℂ₀ (succ-ℕ L)
          ( λ a →
            sum-ℂ₀ (succ-ℕ L) (λ b → mul-ℂ (complex-ℤ (p a b)) (ev (w a b))))
      eq-ev-vector-auxiliary-approximate =
        ( ev-sum-vector-approximate-coordinate-system-ℂ 𝒜 (succ-ℕ L)
          ( λ a l → sum-ℤ (succ-ℕ L) (λ b → mul-ℤ (p a b) (w a b l)))) ∙
        ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
          ( succ-ℕ L)
          ( λ a →
            ev-linear-combination-vector-approximate-coordinate-system-ℂ 𝒜
              ( succ-ℕ L)
              ( p a)
              ( w a)))

      eq-mul-denominator-auxiliary-value-approximate :
        mul-ℂ (complex-ℕ D) (auxiliary-value-ℂ L p α β γ t h) ＝
        sum-ℂ₀ (succ-ℕ L)
          ( λ a →
            sum-ℂ₀ (succ-ℕ L)
              ( λ b → mul-ℂ (complex-ℤ (p a b)) (mul-ℂ (complex-ℕ D) (X a b))))
      eq-mul-denominator-auxiliary-value-approximate =
        ( left-mul-double-sum-auxiliary-ℂ L p β (complex-ℕ D)
          ( term-auxiliary-ℂ L p α β γ t h)) ∙
        ( htpy-double-sum-auxiliary-ℂ L p β _ _
          ( λ a b →
            left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
              ( complex-ℕ D)
              ( complex-ℤ (p a b))
              ( X a b)))

      leq-sum-error-vector-auxiliary-approximate :
        leq-ℕ
          ( sum-fin-sequence-ℕ (succ-ℕ L)
            ( λ a →
              sum-fin-sequence-ℕ (succ-ℕ L) (λ b → abs-ℤ (p a b) *ℕ E)))
          ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ E)
      leq-sum-error-vector-auxiliary-approximate =
        concatenate-leq-eq-ℕ
          ( sum-fin-sequence-ℕ (succ-ℕ L)
            ( λ a →
              sum-fin-sequence-ℕ (succ-ℕ L) (λ b → abs-ℤ (p a b) *ℕ E)))
          ( leq-bound-sum-fin-sequence-ℕ (succ-ℕ L)
            ( λ a →
              sum-fin-sequence-ℕ (succ-ℕ L) (λ b → abs-ℤ (p a b) *ℕ E))
            ( succ-ℕ L *ℕ (B *ℕ E))
            ( λ a →
              leq-bound-sum-fin-sequence-ℕ (succ-ℕ L)
                ( λ b → abs-ℤ (p a b) *ℕ E)
                ( B *ℕ E)
                ( λ b → preserves-leq-left-mul-ℕ E (abs-ℤ (p a b)) B (HB a b))))
          ( ( inv (associative-mul-ℕ (succ-ℕ L) (succ-ℕ L) (B *ℕ E))) ∙
            ( inv (associative-mul-ℕ (succ-ℕ L *ℕ succ-ℕ L) B E)) ∙
            ( ap
              ( λ n → (n *ℕ B) *ℕ E)
              ( ap (_*ℕ succ-ℕ L) (inv (left-unit-law-mul-ℕ (succ-ℕ L))))))

      leq-error-vector-auxiliary-approximate :
        leq-ℝ
          ( magnitude-ℂ
            ( diff-ℂ₀
              ( ev (vector-auxiliary-coordinate-data 𝒟 L p t h))
              ( mul-ℂ (complex-ℕ D) (auxiliary-value-ℂ L p α β γ t h))))
          ( real-ℕ ((number-of-unknowns-auxiliary L *ℕ B) *ℕ E) *ℝ η)
      leq-error-vector-auxiliary-approximate =
        transitive-leq-ℝ _ _ _
          ( leq-right-mul-real-ℕ η Hη _ _
            ( leq-sum-error-vector-auxiliary-approximate))
          ( transitive-leq-ℝ _ _ _
            ( leq-magnitude-diff-sum-ℂ₀ η Hη (succ-ℕ L)
              ( λ a →
                sum-ℂ₀ (succ-ℕ L)
                  ( λ b → mul-ℂ (complex-ℤ (p a b)) (ev (w a b))))
              ( λ a →
                sum-ℂ₀ (succ-ℕ L)
                  ( λ b →
                    mul-ℂ (complex-ℤ (p a b)) (mul-ℂ (complex-ℕ D) (X a b))))
              ( λ a →
                sum-fin-sequence-ℕ (succ-ℕ L) (λ b → abs-ℤ (p a b) *ℕ E))
              ( λ a →
                leq-magnitude-diff-sum-ℂ₀ η Hη (succ-ℕ L)
                  ( λ b → mul-ℂ (complex-ℤ (p a b)) (ev (w a b)))
                  ( λ b →
                    mul-ℂ (complex-ℤ (p a b)) (mul-ℂ (complex-ℕ D) (X a b)))
                  ( λ b → abs-ℤ (p a b) *ℕ E)
                  ( λ b →
                    transitive-leq-ℝ _ _ _
                      ( leq-eq-ℝ (eq-left-mul-mul-real-ℕ η Hη (abs-ℤ (p a b)) E))
                      ( leq-magnitude-diff-left-mul-complex-ℤ
                        ( real-ℕ E *ℝ η)
                        ( p a b)
                        ( ev (w a b))
                        ( mul-ℂ (complex-ℕ D) (X a b))
                        ( leq-error-term-auxiliary-approximate t h a b T H
                          Ht Hh)))))
            ( leq-eq-ℝ
              ( ap magnitude-ℂ
                ( ap-right-subtraction-Commutative-Ring commutative-ring-ℂ₀
                  ( eq-ev-vector-auxiliary-approximate)
                  ( eq-mul-denominator-auxiliary-value-approximate)))))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（導出は `Gelfond.Approximate.Errors`，$\mathrm{Err}$ の式は `Gelfond.Approximate.Definitions`）．
- 段階 A の `Gelfond/CoordinateArithmetic`（`ev-coordinate-node-auxiliary`，`ev-coordinate-term-auxiliary` の計算）と
  `Gelfond/AuxiliarySeries`（二重和の補題）を移した・使った（自前の構成）．
