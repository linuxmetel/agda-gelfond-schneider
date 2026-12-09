# 精度 $\Delta$ と予算 $\mathcal E$

$1 \le U$，$1 \le N$ とし，$L = N^4$，$B$ = `coefficient-bound-gelfond-approximate U N`，
$\Delta$ = `precision-gelfond-approximate Δ₀ N s`，$\mathcal E$ = `error-budget-gelfond-approximate U G d c₀ N Δ` とすると
（`precision-gelfond`）：

1. $\Delta_0 \le \Delta$．
2. $1 \le B$．
3. $N \le M < N^2$ のすべてで（c1）：`interpolation-condition-extrapolation M s` $\le \Delta$．
4. $N \le M < N^2$ のすべてで $\mathrm{budget}_M \le \mathcal E$（$A = \mathrm{bound}(U,L,(M+1)^6,M+1)$）．
5. 基底の場合：$\Delta\cdot nB\,\mathrm{Err}(N^6, N) \le \mathcal E$．

$\Delta_0$（`vanishes-zero-approximate` の出力）を引数にしてある．$h=0$ のスナップは `vanishes-zero-approximate` の中で済んでいる．
$\mathcal E$ の $(2\Delta)^{d}$ を $(2\Delta)^{d+1}$ にしてあるのは，$d \ge 1$ を自然数の議論で仮定しなくてよくするため．
$\eta \le 1$ はどこでも使わないので，$\mathcal E \ge 1$ の条件は置いていない．

## 方針

自然数の不等式だけ．

1. 単調性の補題：`interpolation-bound m T s`（$m$，$T$ について），`bound-coefficient-auxiliary U L T H`（$T$，$H$．$U \ge 1$），
   `error-term-approximate U G L T H`（$T$，$H$），`liouville-bound-approximate c₀ X`（$X$），冪の底と指数．
   これらは `Precision/Monotonicity` に置いた．段階 A の `Gelfond/Parameters/Inequalities` の冪の単調性を使う．
2. $N \le M < N^2$ から $M + 1 \le N^2$，$(M+1)^6 \le (N^2)^6 = N^{12}$，$M \le N^2$，$1 \le M$．
3. `precision-gelfond-approximate` $\ge 1$，$(2\Delta)^d \le (2\Delta)^{d+1}$，$\Delta \le 2\Delta \le (2\Delta)^{d+1}$．
4. 因子 $\ge 1$：$n \ge 1$，$\mathrm{bound} \ge 1$（$U \ge 1$），$\ell \ge 1$．

大きな数の式は正規化させない．補題はすべて `abstract` にし，定数は名前のまま引数に渡す．

```agda
module GelfondSchneider.Gelfond.Approximate.Precision where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.identity-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers

open import GelfondSchneider.Gelfond.Definitions
  using
    ( number-of-unknowns-auxiliary
    ; bound-coefficient-auxiliary
    ; first-order-extrapolation)
open import GelfondSchneider.Gelfond.Approximate.Definitions
  using
    ( interpolation-condition-extrapolation
    ; error-term-approximate
    ; liouville-bound-approximate
    ; coefficient-bound-gelfond-approximate
    ; precision-gelfond-approximate
    ; error-budget-extrapolation-approximate
    ; error-budget-gelfond-approximate)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( concatenate-leq-ℕ
    ; left-swap-mul-ℕ
    ; preserves-leq-exp-base-ℕ
    ; preserves-leq-exp-exponent-ℕ
    ; leq-exp-one-ℕ)
open import GelfondSchneider.Gelfond.Approximate.Precision.Monotonicity
  using
    ( leq-one-mul-ℕ
    ; leq-left-factor-ℕ
    ; leq-one-number-of-unknowns-auxiliary
    ; preserves-leq-interpolation-condition-extrapolation
    ; leq-one-bound-coefficient-auxiliary
    ; preserves-leq-bound-coefficient-auxiliary
    ; preserves-leq-error-term-approximate
    ; leq-one-liouville-bound-approximate
    ; preserves-leq-liouville-bound-approximate)
```

</details>

## 予算の形の不等式

$\mathcal E$ と $\mathrm{budget}_M$ はどちらも $8\,x\,(E\,(\ell\,p))$ の形．因子ごとの単調性で比べる．

```agda
abstract
  leq-error-budget-ℕ :
    (x E E' l l' p p' : ℕ) → leq-ℕ E E' → leq-ℕ l l' → leq-ℕ p p' →
    leq-ℕ (8 *ℕ (x *ℕ (E *ℕ (l *ℕ p)))) (8 *ℕ (x *ℕ (E' *ℕ (l' *ℕ p'))))
  leq-error-budget-ℕ x E E' l l' p p' H K P =
    preserves-leq-right-mul-ℕ 8
      ( x *ℕ (E *ℕ (l *ℕ p)))
      ( x *ℕ (E' *ℕ (l' *ℕ p')))
      ( preserves-leq-right-mul-ℕ x
        ( E *ℕ (l *ℕ p))
        ( E' *ℕ (l' *ℕ p'))
        ( preserves-leq-mul-ℕ E E' (l *ℕ p) (l' *ℕ p') H
          ( preserves-leq-mul-ℕ l l' p p' K P)))
```

基底の場合：$\Delta\,(xE) = x\,(E\Delta) \le x\,(E'(\ell p)) \le 8\,x\,(E'(\ell p))$（$\Delta \le p$，$\ell \ge 1$）．

```agda
abstract
  leq-base-error-budget-ℕ :
    (Δ x E E' l p : ℕ) → leq-ℕ E E' → leq-ℕ 1 l → leq-ℕ Δ p →
    leq-ℕ (Δ *ℕ (x *ℕ E)) (8 *ℕ (x *ℕ (E' *ℕ (l *ℕ p))))
  leq-base-error-budget-ℕ Δ x E E' l p H K P =
    concatenate-eq-leq-ℕ
      { x *ℕ (E *ℕ Δ)}
      { Δ *ℕ (x *ℕ E)}
      ( 8 *ℕ (x *ℕ (E' *ℕ (l *ℕ p))))
      ( left-swap-mul-ℕ Δ x E ∙ ap (x *ℕ_) (commutative-mul-ℕ Δ E))
      ( concatenate-leq-ℕ
        ( x *ℕ (E *ℕ Δ))
        ( x *ℕ (E' *ℕ (l *ℕ p)))
        ( 8 *ℕ (x *ℕ (E' *ℕ (l *ℕ p))))
        ( preserves-leq-right-mul-ℕ x (E *ℕ Δ) (E' *ℕ (l *ℕ p))
          ( preserves-leq-mul-ℕ E E' Δ (l *ℕ p) H
            ( concatenate-leq-ℕ Δ p (l *ℕ p) P (leq-left-factor-ℕ l p K))))
        ( leq-left-factor-ℕ 8 (x *ℕ (E' *ℕ (l *ℕ p))) star))
```

## 精度 $\Delta$ についての不等式

```agda
abstract
  leq-interpolation-condition-precision-gelfond-approximate :
    (Δ₀ N s : ℕ) →
    leq-ℕ
      ( interpolation-condition-extrapolation (exp-ℕ N 2) s)
      ( precision-gelfond-approximate Δ₀ N s)
  leq-interpolation-condition-precision-gelfond-approximate Δ₀ N s =
    concatenate-leq-ℕ
      ( I)
      ( Δ₀ +ℕ I)
      ( succ-ℕ (Δ₀ +ℕ I))
      ( leq-add-ℕ' I Δ₀)
      ( succ-leq-ℕ (Δ₀ +ℕ I))
    where
    I : ℕ
    I = interpolation-condition-extrapolation (exp-ℕ N 2) s

  leq-initial-precision-gelfond-approximate :
    (Δ₀ N s : ℕ) → leq-ℕ Δ₀ (precision-gelfond-approximate Δ₀ N s)
  leq-initial-precision-gelfond-approximate Δ₀ N s =
    concatenate-leq-ℕ
      ( Δ₀)
      ( Δ₀ +ℕ I)
      ( succ-ℕ (Δ₀ +ℕ I))
      ( leq-add-ℕ Δ₀ I)
      ( succ-leq-ℕ (Δ₀ +ℕ I))
    where
    I : ℕ
    I = interpolation-condition-extrapolation (exp-ℕ N 2) s

  leq-one-double-precision-gelfond-approximate :
    (Δ₀ N s : ℕ) → leq-ℕ 1 (2 *ℕ precision-gelfond-approximate Δ₀ N s)
  leq-one-double-precision-gelfond-approximate Δ₀ N s =
    leq-one-mul-ℕ 2 (precision-gelfond-approximate Δ₀ N s) star star

  leq-precision-exp-double-precision-gelfond-approximate :
    (Δ₀ N s d : ℕ) →
    leq-ℕ
      ( precision-gelfond-approximate Δ₀ N s)
      ( exp-ℕ (2 *ℕ precision-gelfond-approximate Δ₀ N s) (succ-ℕ d))
  leq-precision-exp-double-precision-gelfond-approximate Δ₀ N s d =
    concatenate-leq-ℕ
      ( Δ)
      ( 2 *ℕ Δ)
      ( exp-ℕ (2 *ℕ Δ) (succ-ℕ d))
      ( leq-left-factor-ℕ 2 Δ star)
      ( leq-exp-one-ℕ (2 *ℕ Δ) (succ-ℕ d)
        ( leq-one-double-precision-gelfond-approximate Δ₀ N s)
        ( star))
    where
    Δ : ℕ
    Δ = precision-gelfond-approximate Δ₀ N s
```

## $N \le M < N^2$ からの不等式

```agda
abstract
  leq-exp-six-succ-le-square-ℕ :
    (N M : ℕ) → le-ℕ M (exp-ℕ N 2) →
    leq-ℕ (exp-ℕ (succ-ℕ M) 6) (exp-ℕ N 12)
  leq-exp-six-succ-le-square-ℕ N M H =
    concatenate-leq-eq-ℕ
      ( exp-ℕ (succ-ℕ M) 6)
      ( preserves-leq-exp-base-ℕ 6 (succ-ℕ M) (exp-ℕ N 2)
        ( leq-succ-le-ℕ M (exp-ℕ N 2) H))
      ( inv (exp-mul-ℕ N 2 6))
```

## 精度と予算の条件

```agda
opaque
  precision-gelfond :
    (d c₀ U G s N Δ₀ : ℕ) → leq-ℕ 1 U → leq-ℕ 1 N →
    ( leq-ℕ Δ₀ (precision-gelfond-approximate Δ₀ N s)) ×
    ( ( leq-ℕ 1 (coefficient-bound-gelfond-approximate U N)) ×
      ( ( (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
          leq-ℕ
            ( interpolation-condition-extrapolation M s)
            ( precision-gelfond-approximate Δ₀ N s)) ×
        ( ( (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
            leq-ℕ
              ( error-budget-extrapolation-approximate U G d c₀
                ( exp-ℕ N 4)
                ( M)
                ( coefficient-bound-gelfond-approximate U N)
                ( bound-coefficient-auxiliary U (exp-ℕ N 4)
                  ( exp-ℕ (succ-ℕ M) 6)
                  ( succ-ℕ M))
                ( precision-gelfond-approximate Δ₀ N s))
              ( error-budget-gelfond-approximate U G d c₀ N
                ( precision-gelfond-approximate Δ₀ N s))) ×
          ( leq-ℕ
            ( precision-gelfond-approximate Δ₀ N s *ℕ
              ( ( number-of-unknowns-auxiliary (exp-ℕ N 4) *ℕ
                  coefficient-bound-gelfond-approximate U N) *ℕ
                error-term-approximate U G (exp-ℕ N 4) (exp-ℕ N 6) N))
            ( error-budget-gelfond-approximate U G d c₀ N
              ( precision-gelfond-approximate Δ₀ N s))))))
  precision-gelfond d c₀ U G s N Δ₀ HU HN =
    ( leq-initial-precision-gelfond-approximate Δ₀ N s ,
      ( leq-one-mul-ℕ
          ( number-of-unknowns-auxiliary L)
          ( bound-coefficient-auxiliary U L (exp-ℕ N 6) N)
          ( leq-one-number-of-unknowns-auxiliary L)
          ( leq-one-bound-coefficient-auxiliary U L (exp-ℕ N 6) N HU) ,
        ( interpolation-step ,
          ( budget-step , base-step))))
    where
    L B Δ nB : ℕ
    L = exp-ℕ N 4
    B = coefficient-bound-gelfond-approximate U N
    Δ = precision-gelfond-approximate Δ₀ N s
    nB = number-of-unknowns-auxiliary L *ℕ B

    E' : ℕ
    E' = error-term-approximate U G L (exp-ℕ N 12) (exp-ℕ N 2)

    l' : ℕ
    l' =
      liouville-bound-approximate c₀
        ( nB *ℕ bound-coefficient-auxiliary U L (exp-ℕ N 12) (exp-ℕ N 2))

    interpolation-step :
      (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
      leq-ℕ (interpolation-condition-extrapolation M s) Δ
    interpolation-step M K P =
      concatenate-leq-ℕ
        ( interpolation-condition-extrapolation M s)
        ( interpolation-condition-extrapolation (exp-ℕ N 2) s)
        ( Δ)
        ( preserves-leq-interpolation-condition-extrapolation M (exp-ℕ N 2) s
          ( concatenate-leq-ℕ 1 N M HN K)
          ( leq-le-ℕ M (exp-ℕ N 2) P))
        ( leq-interpolation-condition-precision-gelfond-approximate Δ₀ N s)

    budget-step :
      (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
      leq-ℕ
        ( 8 *ℕ
          ( nB *ℕ
            ( error-term-approximate U G L
                ( first-order-extrapolation M)
                ( succ-ℕ M) *ℕ
              ( liouville-bound-approximate c₀
                  ( nB *ℕ
                    bound-coefficient-auxiliary U L
                      ( exp-ℕ (succ-ℕ M) 6)
                      ( succ-ℕ M)) *ℕ
                exp-ℕ (2 *ℕ Δ) d))))
        ( 8 *ℕ (nB *ℕ (E' *ℕ (l' *ℕ exp-ℕ (2 *ℕ Δ) (succ-ℕ d)))))
    budget-step M K P =
      leq-error-budget-ℕ
        ( nB)
        ( error-term-approximate U G L (first-order-extrapolation M) (succ-ℕ M))
        ( E')
        ( liouville-bound-approximate c₀
          ( nB *ℕ
            bound-coefficient-auxiliary U L (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M)))
        ( l')
        ( exp-ℕ (2 *ℕ Δ) d)
        ( exp-ℕ (2 *ℕ Δ) (succ-ℕ d))
        ( preserves-leq-error-term-approximate U G L
          ( first-order-extrapolation M)
          ( exp-ℕ N 12)
          ( succ-ℕ M)
          ( exp-ℕ N 2)
          ( HU)
          ( K6)
          ( K1))
        ( preserves-leq-liouville-bound-approximate c₀
          ( nB *ℕ
            bound-coefficient-auxiliary U L (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M))
          ( nB *ℕ bound-coefficient-auxiliary U L (exp-ℕ N 12) (exp-ℕ N 2))
          ( preserves-leq-right-mul-ℕ nB
            ( bound-coefficient-auxiliary U L (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M))
            ( bound-coefficient-auxiliary U L (exp-ℕ N 12) (exp-ℕ N 2))
            ( preserves-leq-bound-coefficient-auxiliary U L
              ( exp-ℕ (succ-ℕ M) 6)
              ( exp-ℕ N 12)
              ( succ-ℕ M)
              ( exp-ℕ N 2)
              ( HU)
              ( K6)
              ( K1))))
        ( preserves-leq-exp-exponent-ℕ (2 *ℕ Δ) d (succ-ℕ d)
          ( leq-one-double-precision-gelfond-approximate Δ₀ N s)
          ( succ-leq-ℕ d))
      where
      K1 : leq-ℕ (succ-ℕ M) (exp-ℕ N 2)
      K1 = leq-succ-le-ℕ M (exp-ℕ N 2) P

      K6 : leq-ℕ (exp-ℕ (succ-ℕ M) 6) (exp-ℕ N 12)
      K6 = leq-exp-six-succ-le-square-ℕ N M P

    base-step :
      leq-ℕ
        ( Δ *ℕ (nB *ℕ error-term-approximate U G L (exp-ℕ N 6) N))
        ( 8 *ℕ (nB *ℕ (E' *ℕ (l' *ℕ exp-ℕ (2 *ℕ Δ) (succ-ℕ d)))))
    base-step =
      leq-base-error-budget-ℕ
        ( Δ)
        ( nB)
        ( error-term-approximate U G L (exp-ℕ N 6) N)
        ( E')
        ( l')
        ( exp-ℕ (2 *ℕ Δ) (succ-ℕ d))
        ( preserves-leq-error-term-approximate U G L
          ( exp-ℕ N 6)
          ( exp-ℕ N 12)
          ( N)
          ( exp-ℕ N 2)
          ( HU)
          ( preserves-leq-exp-exponent-ℕ N 6 12 HN star)
          ( leq-exp-one-ℕ N 2 HN star))
        ( leq-one-liouville-bound-approximate c₀
          ( nB *ℕ bound-coefficient-auxiliary U L (exp-ℕ N 12) (exp-ℕ N 2)))
        ( leq-precision-exp-double-precision-gelfond-approximate Δ₀ N s d)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）— $\Delta$ と $\mathcal E$ の選び方（式は `Gelfond.Approximate.Definitions`）．
  このファイルの証明は，その式についての自然数の単調性だけの計算．
- 段階 A の `Gelfond/Parameters/Inequalities`（自前の構成）— 冪の単調性（`preserves-leq-exp-base-ℕ`，
  `preserves-leq-exp-exponent-ℕ`，`leq-exp-one-ℕ`）と `left-swap-mul-ℕ`．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`（`exp-mul-ℕ`：$(N^2)^6 = N^{12}$），
  `elementary-number-theory/inequality-natural-numbers`（`leq-add-ℕ`，`leq-add-ℕ'`，`succ-leq-ℕ`，`preserves-leq-mul-ℕ` など），
  `elementary-number-theory/strict-inequality-natural-numbers`（`leq-le-ℕ`，`leq-succ-le-ℕ`）．
