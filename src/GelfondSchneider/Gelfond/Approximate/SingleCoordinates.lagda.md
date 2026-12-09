# 一つの数の近似座標系

$\lvert\gamma\rvert \le \Lambda$，$f \ne 0$ なら，誤差 $C\lvert f(\gamma)\rvert$ の $\gamma$ の近似座標系がある
（`approximate-single-coordinate-system-ℂ`）．
段階 A の `Gelfond.Coordinates.Leading` と同じく主係数 $a$ を取り出し $z = a\gamma$ とおく．
段階 A の仮定「$f(\gamma) = 0$」を外すと，$z$ のモニックな関係に欠損 $\Delta_f$ が残り，それが $\lvert f(\gamma)\rvert$ で抑えられる．

## 方針

1. `Gelfond/Coordinates/Leading` の主係数の取り出し（`leading-index-integer-polynomial`）をそのまま使う．
   $D$ = 主係数の位置，$a = f_D \ne 0$．
2. **$D = 0$ の場合も $z$ を生成元にするため**，$f$ の代わりに $x f(x)$ の係数列
   $c'_0 = 0$，$c'_{n+1} = f_n$（`shift-coefficient-single-coordinates`）を，次数 $D' = D + 1$ で使う．
   主係数は同じ $a$ で，$z = a\gamma$．生成元は $1, z, \dots, z^{D+1}$（$D' \ge 1$ なので $z$ が生成元に入る）．
   （元の $f$ のままだと $D = 0$ のとき生成元が $1$ だけになり，分子の等式 $\lvert a\rvert\gamma = \pm z$ が厳密に書けない．）
3. 欠損（`SingleCoordinates/Defect`）：仮定 $f(\gamma) = 0$ を外した段階 A の計算から
   $$
   z^{D'+1} = \sum_{n \le D'} r_n z^n + \Delta,\qquad
   \Delta = a^{D'}\gamma\cdot\sum_{n \le D'} c'_n\gamma^n = a^{D'}\gamma\cdot\gamma f(\gamma).
   $$
   よって $\lvert\Delta\rvert \le P\,\lvert f(\gamma)\rvert$，$P := (\lvert a\rvert^{D'}\Lambda)(\Lambda\cdot 1)$．
4. 簡約と誤差（`SingleCoordinates/Reduction`）：$R_N$ は段階 A と同じ整数の再帰．
   $\mathrm{err}_{N+1} = z\,\mathrm{err}_N + R_N(D')\Delta$，$\lvert z\rvert \le K := \lvert a\rvert\Lambda + 1$ から
   $\lvert\mathrm{err}_N\rvert \le C_N\lvert f(\gamma)\rvert$，$C_0 = 0$，$C_{N+1} = K C_N + \lvert R_N(D')\rvert P$．
   $C_N$ は単調なので，$C := C_{2D'}$ が誤差の係数（$j + l \le 2D'$）．生成元の上界は $G = K^{D'}$．
5. $1$ の座標は $R_0$，分子は $c = \lvert a\rvert$，$\pm R_1$（$a$ の符号で分ける．段階 A の `single-coordinate-system-leading-ℂ` と同じ）．
   $R_0(D') = 0$（$D' \ge 1$）なので $\mathrm{err}_1 = 0$，$z = \sum_n R_1(n) z^n$ は厳密．

**誤差の係数について：** 主張は $C$ の存在（Σ）だけを要求するので，閉じた式
$2D((\lvert a\rvert\Lambda+1)(1+\lVert r\rVert_1))^{2D}\lvert a\rvert^D\Lambda$ ではなく，上の漸化式の $C_{2D'}$ を返す．

```agda
module GelfondSchneider.Gelfond.Approximate.SingleCoordinates where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.unit-type
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Transcendence.Complex.Evaluation
  using (ev-integer-polynomial-degree-bound-ℂ)
open import GelfondSchneider.Gelfond.Coordinates.Basics
  using
    ( neg-complex-ℤ ; zero-complex-ℤ ; cons-sum-ℕ-Commutative-Ring)
open import GelfondSchneider.Gelfond.Coordinates.Reduction
  using (ev-power-basis-ℂ)
open import GelfondSchneider.Gelfond.Coordinates.Leading
  using
    ( coefficient-leading ; leading-index-integer-polynomial-type ;
      leading-index-integer-polynomial)
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using (leq-magnitude-complex-ℤ)
open import GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Defect
open import GelfondSchneider.Gelfond.Approximate.SingleCoordinates.Reduction
```

</details>

## $x f(x)$ の係数列

```agda
shift-coefficient-single-coordinates : (ℕ → ℤ) → ℕ → ℤ
shift-coefficient-single-coordinates c zero-ℕ = zero-ℤ
shift-coefficient-single-coordinates c (succ-ℕ n) = c n
```

## 構成

```agda
module _
  (γ : ℂ lzero) (f : integer-polynomial 1) (D : ℕ)
  (HD : (n : ℕ) → leq-ℕ (succ-ℕ D) n → coefficient-leading f n ＝ zero-ℤ)
  (Λ : ℕ) (HΛ : leq-ℝ (magnitude-ℂ γ) (real-ℕ Λ))
  where

  coefficient-single-coordinates : ℕ → ℤ
  coefficient-single-coordinates =
    shift-coefficient-single-coordinates (coefficient-leading f)

  degree-single-coordinates : ℕ
  degree-single-coordinates = succ-ℕ D

  element-single-coordinates : ℂ lzero
  element-single-coordinates =
    element-defect-ℂ γ degree-single-coordinates coefficient-single-coordinates

  relation-single-coordinates : ℕ → ℤ
  relation-single-coordinates =
    relation-coefficient-defect-ℂ γ
      ( degree-single-coordinates)
      ( coefficient-single-coordinates)

  defect-single-coordinates : ℂ lzero
  defect-single-coordinates =
    defect-ℂ γ degree-single-coordinates coefficient-single-coordinates

  monic-relation-single-coordinates :
    power-ℂ₀ (succ-ℕ degree-single-coordinates) element-single-coordinates ＝
    add-Commutative-Ring commutative-ring-ℂ₀
      ( ev-power-basis-ℂ element-single-coordinates
        ( degree-single-coordinates)
        ( relation-single-coordinates))
      ( defect-single-coordinates)
  monic-relation-single-coordinates =
    monic-relation-defect-ℂ γ
      ( degree-single-coordinates)
      ( coefficient-single-coordinates)

  base-single-coordinates : ℕ
  base-single-coordinates = abs-ℤ (coefficient-leading f D) *ℕ Λ

  defect-bound-single-coordinates : ℕ
  defect-bound-single-coordinates =
    ( exp-ℕ (abs-ℤ (coefficient-leading f D)) degree-single-coordinates *ℕ Λ) *ℕ
    ( Λ *ℕ 1)

  value-single-coordinates : ℝ⁰⁺ lzero
  value-single-coordinates =
    nonnegative-magnitude-ℂ (ev-integer-polynomial-ℂ f γ)

  error-coefficient-single-coordinates : ℕ
  error-coefficient-single-coordinates =
    bound-error-approximate-reduction
      ( degree-single-coordinates)
      ( relation-single-coordinates)
      ( base-single-coordinates)
      ( defect-bound-single-coordinates)
      ( degree-single-coordinates +ℕ degree-single-coordinates)

  abstract
    sum-ev-single-coordinates :
      sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
        ( λ n → mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n γ)) ＝
      ev-integer-polynomial-ℂ f γ
    sum-ev-single-coordinates =
      ( inv
        ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
          ( succ-ℕ D)
          ( λ n →
            mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n γ)))) ∙
      ( inv (ev-integer-polynomial-degree-bound-ℂ f γ (succ-ℕ D) HD))

    sum-shift-single-coordinates :
      sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
        ( succ-ℕ degree-single-coordinates)
        ( λ n →
          mul-ℂ (complex-ℤ (coefficient-single-coordinates n)) (power-ℂ₀ n γ)) ＝
      mul-ℂ γ
        ( sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( λ n →
            mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n γ)))
    sum-shift-single-coordinates =
      ( cons-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
        ( degree-single-coordinates)
        ( _)) ∙
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( ( ap (λ t → mul-ℂ t (power-ℂ₀ zero-ℕ γ)) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _))
        ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D)
          ( λ n →
            ( ap
              ( mul-ℂ (complex-ℤ (coefficient-leading f n)))
              ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n γ)) ∙
            ( inv (associative-mul-Commutative-Ring commutative-ring-ℂ₀ _ _ _)) ∙
            ( commutative-mul-Commutative-Ring commutative-ring-ℂ₀ _ γ)))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _) ∙
      ( inv
        ( left-mul-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ (succ-ℕ D) γ
          ( λ n →
            mul-ℂ (complex-ℤ (coefficient-leading f n)) (power-ℂ₀ n γ))))

    leq-element-single-coordinates :
      leq-ℝ
        ( magnitude-ℂ element-single-coordinates)
        ( real-ℕ (succ-ℕ base-single-coordinates))
    leq-element-single-coordinates =
      transitive-leq-ℝ _ _ _
        ( preserves-leq-real-ℕ
          { base-single-coordinates}
          { succ-ℕ base-single-coordinates}
          ( succ-leq-ℕ base-single-coordinates))
        ( leq-mul-magnitude-real-ℕ-ℂ
          ( complex-ℤ (coefficient-leading f D))
          ( γ)
          ( abs-ℤ (coefficient-leading f D))
          ( Λ)
          ( leq-magnitude-complex-ℤ (coefficient-leading f D))
          ( HΛ))

    leq-defect-single-coordinates :
      leq-ℝ
        ( magnitude-ℂ defect-single-coordinates)
        ( real-ℕ defect-bound-single-coordinates *ℝ
          real-ℝ⁰⁺ value-single-coordinates)
    leq-defect-single-coordinates =
      leq-mul-magnitude-scaled-ℂ
        ( mul-ℂ
          ( power-ℂ₀ degree-single-coordinates
            ( complex-ℤ (coefficient-leading f D)))
          ( γ))
        ( _)
        ( exp-ℕ (abs-ℤ (coefficient-leading f D)) degree-single-coordinates *ℕ
          Λ)
        ( Λ *ℕ 1)
        ( value-single-coordinates)
        ( leq-mul-magnitude-real-ℕ-ℂ
          ( power-ℂ₀ degree-single-coordinates
            ( complex-ℤ (coefficient-leading f D)))
          ( γ)
          ( exp-ℕ (abs-ℤ (coefficient-leading f D)) degree-single-coordinates)
          ( Λ)
          ( leq-magnitude-power-ℂ₀
            ( complex-ℤ (coefficient-leading f D))
            ( abs-ℤ (coefficient-leading f D))
            ( leq-magnitude-complex-ℤ (coefficient-leading f D))
            ( degree-single-coordinates))
          ( HΛ))
        ( transitive-leq-ℝ _ _ _
          ( leq-mul-magnitude-scaled-ℂ γ _ Λ 1 value-single-coordinates
            ( HΛ)
            ( leq-eq-ℝ
              ( ( ap magnitude-ℂ sum-ev-single-coordinates) ∙
                ( inv
                  ( left-unit-law-mul-ℝ
                    ( magnitude-ℂ (ev-integer-polynomial-ℂ f γ)))))))
          ( leq-eq-ℝ (ap magnitude-ℂ sum-shift-single-coordinates)))

    eq-error-one-single-coordinates :
      error-approximate-reduction-ℂ element-single-coordinates
        ( degree-single-coordinates)
        ( relation-single-coordinates)
        ( defect-single-coordinates)
        ( monic-relation-single-coordinates)
        ( 1) ＝
      zero-Commutative-Ring commutative-ring-ℂ₀
    eq-error-one-single-coordinates =
      ( ap-add-Commutative-Ring commutative-ring-ℂ₀
        ( right-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀
          ( element-single-coordinates))
        ( ( ap (λ t → mul-ℂ t defect-single-coordinates) zero-complex-ℤ) ∙
          ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀
            ( defect-single-coordinates)))) ∙
      ( left-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

    ev-reduce-one-single-coordinates :
      element-single-coordinates ＝
      ev-power-basis-ℂ element-single-coordinates
        ( degree-single-coordinates)
        ( reduce-power-approximate
          ( degree-single-coordinates)
          ( relation-single-coordinates)
          ( 1))
    ev-reduce-one-single-coordinates =
      ( ev-approximate-reduce-power-ℂ element-single-coordinates
        ( degree-single-coordinates)
        ( relation-single-coordinates)
        ( defect-single-coordinates)
        ( monic-relation-single-coordinates)
        ( 1)) ∙
      ( ap
        ( add-Commutative-Ring commutative-ring-ℂ₀ _)
        ( eq-error-one-single-coordinates)) ∙
      ( right-unit-law-add-Commutative-Ring commutative-ring-ℂ₀ _)

  approximate-single-coordinate-system-sign-ℂ :
    (a : ℤ) → coefficient-leading f D ＝ a → ¬ (a ＝ zero-ℤ) →
    approximate-coordinate-system-ℂ 1 (λ _ → γ)
      ( real-ℕ error-coefficient-single-coordinates *ℝ
        real-ℝ⁰⁺ value-single-coordinates)
  approximate-single-coordinate-system-sign-ℂ (inr (inr k)) p nz =
    approximate-single-coordinate-system-reduction-ℂ
      ( element-single-coordinates)
      ( degree-single-coordinates)
      ( relation-single-coordinates)
      ( defect-single-coordinates)
      ( monic-relation-single-coordinates)
      ( base-single-coordinates)
      ( defect-bound-single-coordinates)
      ( value-single-coordinates)
      ( leq-element-single-coordinates)
      ( leq-defect-single-coordinates)
      ( γ)
      ( succ-ℕ k)
      ( leq-zero-ℕ k)
      ( reduce-power-approximate
        ( degree-single-coordinates)
        ( relation-single-coordinates)
        ( 1))
      ( ( ap (λ t → mul-ℂ (complex-ℤ t) γ) (inv p)) ∙
        ( ev-reduce-one-single-coordinates))
  approximate-single-coordinate-system-sign-ℂ (inr (inl star)) p nz =
    ex-falso (nz refl)
  approximate-single-coordinate-system-sign-ℂ (inl k) p nz =
    approximate-single-coordinate-system-reduction-ℂ
      ( element-single-coordinates)
      ( degree-single-coordinates)
      ( relation-single-coordinates)
      ( defect-single-coordinates)
      ( monic-relation-single-coordinates)
      ( base-single-coordinates)
      ( defect-bound-single-coordinates)
      ( value-single-coordinates)
      ( leq-element-single-coordinates)
      ( leq-defect-single-coordinates)
      ( γ)
      ( succ-ℕ k)
      ( leq-zero-ℕ k)
      ( λ n →
        neg-ℤ
          ( reduce-power-approximate
            ( degree-single-coordinates)
            ( relation-single-coordinates)
            ( 1)
            ( n)))
      ( inv
        ( ( htpy-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ degree-single-coordinates)
            ( λ n →
              ( ap
                ( λ t → mul-ℂ t (power-ℂ₀ n element-single-coordinates))
                ( neg-complex-ℤ _)) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ _))) ∙
          ( neg-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ degree-single-coordinates)
            ( _)) ∙
          ( ap
            ( neg-Commutative-Ring commutative-ring-ℂ₀)
            ( ( inv ev-reduce-one-single-coordinates) ∙
              ( ap (λ t → mul-ℂ (complex-ℤ t) γ) p) ∙
              ( ap (λ t → mul-ℂ t γ) (neg-complex-ℤ (inr (inr k)))) ∙
              ( left-negative-law-mul-Commutative-Ring commutative-ring-ℂ₀
                _ γ))) ∙
          ( neg-neg-Commutative-Ring commutative-ring-ℂ₀ _)))
```

## 一つの数の近似座標系

```agda
opaque
  approximate-single-coordinate-system-ℂ :
    (γ : ℂ lzero) (f : integer-polynomial 1) →
    is-nonzero-integer-polynomial-one-variable f →
    (Λ : ℕ) → leq-ℝ (magnitude-ℂ γ) (real-ℕ Λ) →
    Σ ℕ
      ( λ C →
        approximate-coordinate-system-ℂ 1
          ( λ _ → γ)
          ( mul-ℝ (real-ℕ C) (magnitude-ℂ (ev-integer-polynomial-ℂ f γ))))
  approximate-single-coordinate-system-ℂ γ f nz Λ HΛ =
    ( error-coefficient-single-coordinates γ f D HD Λ HΛ ,
      approximate-single-coordinate-system-sign-ℂ γ f D HD Λ HΛ
        ( coefficient-leading f D)
        ( refl)
        ( pr1 (pr2 L)))
    where
    L : leading-index-integer-polynomial-type f
    L = leading-index-integer-polynomial f nz

    D : ℕ
    D = pr1 L

    HD : (n : ℕ) → leq-ℕ (succ-ℕ D) n → coefficient-leading f n ＝ zero-ℤ
    HD = pr2 (pr2 L)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.2）— $\Delta_f$ と $\mathrm{err}_N$ の漸化式．
  $D = 0$ を避けるため $x f(x)$ の係数列に移したこと，誤差の係数を漸化式 $C_{N+1} = KC_N + \lvert R_N(D')\rvert P$ のまま取ったことは，
  このファイルでの自前の選択．
- 段階 A の `Gelfond/Coordinates/Leading`（`leading-index-integer-polynomial`，`single-coordinate-system-leading-ℂ`，
  `sum-root-integer-polynomial-ℂ`），`Coordinates/Reduction` — 一般化する元（自前の構成．特定の文献には依っていない）．
- `GelfondSchneider.Transcendence.Complex.Evaluation` の `ev-integer-polynomial-degree-bound-ℂ`（このプロジェクト）
  — $\sum_{n \le D} f_n\gamma^n = f(\gamma)$（`sum-ev-single-coordinates`）．
