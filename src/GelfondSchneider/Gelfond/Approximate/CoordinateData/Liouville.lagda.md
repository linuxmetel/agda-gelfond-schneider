# データの上の Liouville の Siegel の段

段階 A の `Gelfond/Liouville` の `siegel-liouville` を，整数のデータ $\mathcal D$（`coordinate-data`）の上に移す．
$d$ = 次元，$U$ = `size-coordinate-data 𝒟`，$\lVert v\rVert_\infty \le X$ とする．

1. $v^i$（$i \le d$）の座標は $(U(X+1))^{i+1} \le (U(X+1))^{d+1}$ 以下
   （`leq-sup-norm-power-vector-coordinate-data`，`CoordinateData/Norms`）．
2. 未知数 $d+1$ 個・方程式 $d$ 個に Siegel の補題（C1，`siegel-lemma`）を使う．条件は段階 A の
   `siegel-condition-liouville`（`Liouville/Arithmetic`，自然数だけの補題）そのもの．
3. 解の上界 $B$ は $B \le (d+1)B \le (c(X+1))^c$（$c$ = `constant-liouville d U`，`leq-bound-liouville`）．

```agda
module GelfondSchneider.Gelfond.Approximate.CoordinateData.Liouville where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions using (sum-ℤ)
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Combinatorics.Siegel using (siegel-lemma)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (concatenate-leq-ℕ ; preserves-leq-exp-exponent-ℕ)
open import GelfondSchneider.Gelfond.Liouville.Arithmetic
open import GelfondSchneider.Gelfond.Approximate.CoordinateData.Norms
```

</details>

## Siegel の補題による零化の係数

```agda
module _
  {k : ℕ} (𝒟 : coordinate-data k)
  where

  private
    d U : ℕ
    d = dim-coordinate-data 𝒟
    U = size-coordinate-data 𝒟

  module _
    (X : ℕ) (v : vector-coordinate-data 𝒟)
    (H : sup-norm-vector-coordinate-data 𝒟 v ≤-ℕ X)
    where

    matrix-liouville-coordinate-data : Fin d → Fin (succ-ℕ d) → ℤ
    matrix-liouville-coordinate-data l i =
      power-vector-coordinate-data 𝒟 (nat-Fin (succ-ℕ d) i) v l

    abstract
      bound-matrix-liouville-coordinate-data :
        (l : Fin d) (i : Fin (succ-ℕ d)) →
        abs-ℤ (matrix-liouville-coordinate-data l i) ≤-ℕ
        coefficient-bound-liouville d U X
      bound-matrix-liouville-coordinate-data l i =
        concatenate-leq-ℕ
          ( abs-ℤ (matrix-liouville-coordinate-data l i))
          ( sup-norm-vector-coordinate-data 𝒟 vi)
          ( coefficient-bound-liouville d U X)
          ( leq-coordinate-sup-norm-vector-coordinate-data 𝒟 vi l)
          ( concatenate-leq-ℕ
            ( sup-norm-vector-coordinate-data 𝒟 vi)
            ( exp-ℕ (power-base-liouville d U X) (succ-ℕ (nat-Fin (succ-ℕ d) i)))
            ( coefficient-bound-liouville d U X)
            ( leq-sup-norm-power-vector-coordinate-data 𝒟 X v H
              ( nat-Fin (succ-ℕ d) i))
            ( preserves-leq-exp-exponent-ℕ
              ( power-base-liouville d U X)
              ( succ-ℕ (nat-Fin (succ-ℕ d) i))
              ( succ-ℕ d)
              ( leq-one-power-base-liouville d U X star)
              ( upper-bound-nat-Fin d i)))
        where
        vi : vector-coordinate-data 𝒟
        vi = power-vector-coordinate-data 𝒟 (nat-Fin (succ-ℕ d) i) v

    siegel-liouville-coordinate-data' :
      Σ ( Fin (succ-ℕ d) → ℤ)
        ( λ q →
          ( Σ (Fin (succ-ℕ d)) (λ j → is-nonzero-ℤ (q j))) ×
          ( ( (j : Fin (succ-ℕ d)) →
              abs-ℤ (q j) ≤-ℕ solution-bound-liouville d U X) ×
            ( (l : Fin d) →
              sum-ℤ
                ( succ-ℕ d)
                ( λ j → mul-ℤ (matrix-liouville-coordinate-data l j) (q j)) ＝
              zero-ℤ)))
    siegel-liouville-coordinate-data' =
      siegel-lemma d (succ-ℕ d)
        ( coefficient-bound-liouville d U X)
        ( solution-bound-liouville d U X)
        ( matrix-liouville-coordinate-data)
        ( bound-matrix-liouville-coordinate-data)
        ( siegel-condition-liouville d U X star)

    abstract
      leq-solution-bound-liouville-coordinate-data :
        solution-bound-liouville d U X ≤-ℕ
        liouville-bound-approximate (constant-liouville d U) X
      leq-solution-bound-liouville-coordinate-data =
        concatenate-leq-ℕ
          ( solution-bound-liouville d U X)
          ( succ-ℕ d *ℕ solution-bound-liouville d U X)
          ( liouville-bound-approximate (constant-liouville d U) X)
          ( leq-left-factor-ℕ (succ-ℕ d) (solution-bound-liouville d U X) star)
          ( leq-bound-liouville d U X star)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．段階 A の `Gelfond/Liouville`（`siegel-liouville`）の証明を `coordinate-data` の上に移したもの．定数と不等式は
  `Gelfond/Liouville/Arithmetic` をそのまま使う．
