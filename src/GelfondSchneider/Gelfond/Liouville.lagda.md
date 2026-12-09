# Liouville 型の不等式

## 方針

行列式を使わない．座標系 $S$（次元 $d$，大きさ $U$）を固定する．
$N = d+1$，$Y = U(X+1)$，$W = NY$，$Q = W^{d+2}$，$A = Y^{d+1}$，$B = Q^d$，
$c_0 = (NU)(d+2)(d+1)$ とおく（`Liouville/Arithmetic`）．$c_0$ は $X$ によらない．

1. $\xi = \mathrm{ev}(v)$，$\lVert v\rVert_\infty \le X$．$v^i$（$i \le d$）の座標は $Y^{i+1} \le A$ 以下
   （`Liouville/Norms`）．
2. 未知数 $N$ 個・方程式 $d$ 個に Siegel の補題（`siegel-lemma`）を使う．条件
   $(NAB+1)^d < (B+1)^{N}$ は $NA \le Q$ から出る．$q \ne 0$，$\lvert q_j\rvert \le B$，
   $\sum_j q_j v^j = 0$（座標ごと）を得る．
3. $\mathrm{ev}$ の線形性と $\mathrm{ev}(v^j) = \xi^j$（`Gelfond/CoordinateArithmetic`）から
   $P(\xi) = \sum_j q_j \xi^j = 0$．
4. $NB \le K := (c_0(X+1))^{c_0}$，$1 \le K$，$\lvert\xi\rvert K < 1$ なので，
   `Liouville/SmallRoots` の `is-zero-small-root-integer-polynomial-ℂ` により $\xi = 0$．
   そこでは「最小の添字」を取る代わりに，$N$ の帰納法（$q_0 = 0$ なら $\xi$ で割る）と，
   Heyting 体で「可逆でない元は 0」であることを使う．

```agda
module GelfondSchneider.Gelfond.Liouville where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-extensionality
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.ring-of-integers
open import foundation.cartesian-product-types
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
open import GelfondSchneider.Combinatorics.Siegel
open import GelfondSchneider.Gelfond.Parameters.Inequalities
open import GelfondSchneider.Gelfond.Liouville.SmallRoots
open import GelfondSchneider.Gelfond.Liouville.Arithmetic
open import GelfondSchneider.Gelfond.Liouville.Norms
```

</details>

## 零ベクトルの値

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  ev-zero-vector-coordinate-system-ℂ :
    ev-coordinate-system-ℂ S (λ _ → zero-ℤ) ＝ zero-ℂ
  ev-zero-vector-coordinate-system-ℂ =
    ( ap
      ( ev-coordinate-system-ℂ S)
      ( eq-htpy
        ( λ l → inv (left-zero-law-mul-ℤ (unit-coordinate-system-ℂ S l))))) ∙
    ( ev-scalar-mul-vector-coordinate-system-ℂ S zero-ℤ
      ( unit-coordinate-system-ℂ S)) ∙
    ( ap
      ( λ z → mul-ℂ z (ev-coordinate-system-ℂ S (unit-coordinate-system-ℂ S)))
      ( zero-complex-ℤ)) ∙
    ( left-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ _) ∙
    ( eq-zero-commutative-ring-ℂ₀)
```

## Siegel の補題による零化多項式

```agda
  private
    d U : ℕ
    d = dim-coordinate-system-ℂ S
    U = size-coordinate-system-ℂ S

  module _
    (X : ℕ) (v : vector-coordinate-system-ℂ S)
    (H : leq-ℕ (sup-norm-vector-coordinate-system-ℂ S v) X)
    where

    matrix-liouville : Fin d → Fin (succ-ℕ d) → ℤ
    matrix-liouville l i =
      power-vector-coordinate-system-ℂ S (nat-Fin (succ-ℕ d) i) v l

    bound-matrix-liouville :
      (l : Fin d) (i : Fin (succ-ℕ d)) →
      leq-ℕ (abs-ℤ (matrix-liouville l i)) (coefficient-bound-liouville d U X)
    bound-matrix-liouville l i =
      concatenate-leq-ℕ
        ( abs-ℤ (matrix-liouville l i))
        ( sup-norm-vector-coordinate-system-ℂ S
          ( power-vector-coordinate-system-ℂ S (nat-Fin (succ-ℕ d) i) v))
        ( coefficient-bound-liouville d U X)
        ( leq-abs-sup-norm-vector-coordinate-system-ℂ S
          ( power-vector-coordinate-system-ℂ S (nat-Fin (succ-ℕ d) i) v)
          ( l))
        ( concatenate-leq-ℕ
          ( sup-norm-vector-coordinate-system-ℂ S
            ( power-vector-coordinate-system-ℂ S (nat-Fin (succ-ℕ d) i) v))
          ( exp-ℕ (power-base-liouville d U X) (succ-ℕ (nat-Fin (succ-ℕ d) i)))
          ( coefficient-bound-liouville d U X)
          ( leq-sup-norm-power-vector-coordinate-system-ℂ S X v H
            ( nat-Fin (succ-ℕ d) i))
          ( preserves-leq-exp-exponent-ℕ
            ( power-base-liouville d U X)
            ( succ-ℕ (nat-Fin (succ-ℕ d) i))
            ( succ-ℕ d)
            ( leq-one-power-base-liouville d U X star)
            ( upper-bound-nat-Fin d i)))

    siegel-liouville :
      Σ ( Fin (succ-ℕ d) → ℤ)
        ( λ q →
          ( Σ (Fin (succ-ℕ d)) (λ j → is-nonzero-ℤ (q j))) ×
          ( ( (j : Fin (succ-ℕ d)) →
              leq-ℕ (abs-ℤ (q j)) (solution-bound-liouville d U X)) ×
            ( (l : Fin d) →
              sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring
                ( succ-ℕ d)
                ( λ j → mul-ℤ (matrix-liouville l j) (q j)) ＝
              zero-ℤ)))
    siegel-liouville =
      siegel-lemma d (succ-ℕ d)
        ( coefficient-bound-liouville d U X)
        ( solution-bound-liouville d U X)
        ( matrix-liouville)
        ( bound-matrix-liouville)
        ( siegel-condition-liouville d U X star)

    is-root-siegel-liouville :
      evaluate-integer-polynomial-ℂ
        ( succ-ℕ d)
        ( pr1 siegel-liouville)
        ( ev-coordinate-system-ℂ S v) ＝
      zero-ℂ
    is-root-siegel-liouville =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( succ-ℕ d)
        ( λ j →
          ap
            ( mul-ℂ (complex-ℤ (q j)))
            ( inv
              ( ev-power-vector-coordinate-system-ℂ S
                ( nat-Fin (succ-ℕ d) j)
                ( v))))) ∙
      ( inv
        ( ev-linear-combination-vector-coordinate-system-ℂ S
          ( succ-ℕ d)
          ( q)
          ( λ j →
            power-vector-coordinate-system-ℂ S (nat-Fin (succ-ℕ d) j) v))) ∙
      ( ap
        ( ev-coordinate-system-ℂ S)
        ( eq-htpy
          ( λ l →
            ( htpy-sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring
              ( succ-ℕ d)
              ( λ j → commutative-mul-ℤ (q j) (matrix-liouville l j))) ∙
            ( pr2 (pr2 (pr2 siegel-liouville)) l)))) ∙
      ( ev-zero-vector-coordinate-system-ℂ)
      where
      q : Fin (succ-ℕ d) → ℤ
      q = pr1 siegel-liouville
```

## Liouville 定数

各座標系に Liouville 定数 $c_0$ がある：$\max_l \lvert v_l\rvert \le X$ かつ
$\lvert\mathrm{ev}(v)\rvert \cdot (c_0(X+1))^{c_0} < 1$ なら $\mathrm{ev}(v) = 0$．

```agda
  is-liouville-constant-liouville :
    is-liouville-constant-coordinate-system-ℂ S (constant-liouville d U)
  is-liouville-constant-liouville X v H K =
    is-zero-small-root-integer-polynomial-ℂ
      ( succ-ℕ d)
      ( solution-bound-liouville d U X)
      ( exp-ℕ (constant-liouville d U *ℕ succ-ℕ X) (constant-liouville d U))
      ( pr1 (siegel-liouville X v H))
      ( ev-coordinate-system-ℂ S v)
      ( pr1 (pr2 (siegel-liouville X v H)))
      ( pr1 (pr2 (pr2 (siegel-liouville X v H))))
      ( is-root-siegel-liouville X v H)
      ( leq-one-liouville d U X star)
      ( leq-bound-liouville d U X star)
      ( K)

opaque
  liouville-coordinate-system-ℂ :
    (k : ℕ) (x : Fin k → ℂ lzero) (S : coordinate-system-ℂ k x) →
    Σ ℕ (is-liouville-constant-coordinate-system-ℂ S)
  liouville-coordinate-system-ℂ k x S =
    ( constant-liouville
        ( dim-coordinate-system-ℂ S)
        ( size-coordinate-system-ℂ S) ,
      is-liouville-constant-liouville S)
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, Lemma 1.1.2 p. 1.3；
  P. P. Varjú, *Diophantine Analysis*, Lemma 29 pp. 24–25（未確認）
  — $P = X^k P'$，$P'(0) \ne 0$ による議論（文献では特性多項式版）．
  ここでは Siegel の補題で零化多項式を作る形に置き換え（STRUCTURE.md §4.2），さらに「最小の添字 $k$」の代わりに
  多項式の長さの帰納法を使う（`Liouville/SmallRoots`）．
- 定数 $c_0$ の取り方と不等式（`Liouville/Arithmetic`），座標の評価（`Liouville/Norms`）は自前の構成で，特定の文献には依っていない．
