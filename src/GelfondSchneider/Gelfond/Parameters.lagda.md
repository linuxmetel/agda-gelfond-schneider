# パラメータの不等式

## 方針

自然数の冪の比較だけで示す（$\exp$・$\log$ は使わない）．$L = N^4$，$N \le M$，$P = M^6$，$\nu = M^7 = PM$．

- Siegel の条件：$2dN^7 \le N \cdot N^7 = N^4 N^4 \le (N^4+1)^2$（$2d \le N$）．
- $(N^4+1)^2 \le (N^5)^2 \le N^{12}$（$N \ge 2$）．
- 外挿の不等式（`Parameters/Bounds` の各補題）：左辺の因子を
  - $c^{(M+1)^6 + 2LM} \le M^{66P}$，$((M+1)^6)! \le M^{448P}$，$nB \le M^{38P}$，
    $(c_0(nBA+1))^{c_0} \le M^{625 c_0 P}$（以上の積は $M^{CP} \le M^{\nu}$，$C = 552 + 625c_0 \le M$），
  - $3^{L(1+\Lambda)M^3} \le (3^{\Lambda+1})^{\nu}$，$(2M\Lambda+1)^{\nu} \le (M(2\Lambda+1))^{\nu}$
  
  で押さえ，左辺 $\le W^{\nu}$，$W = M \cdot 3^{\Lambda+1} \cdot M(2\Lambda+1)$ とする．
  $K = 3^{\Lambda+1}(2\Lambda+1) < M$，$\Lambda < M$ から $W + M\Lambda < M^3$，
  したがって $W < M^3 - M\Lambda$ で，$W^{\nu} < (M^3 - M\Lambda)^{\nu}$ = 右辺．

$N_0 = 2d + c + U + c_0 + C + (K + 1) + (\Lambda + 1)$（`lower-bound-parameters-gelfond`）．
仮定 $M < N^2$ は使わない．

```agda
module GelfondSchneider.Gelfond.Parameters where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.factorials

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Parameters.Inequalities
open import GelfondSchneider.Gelfond.Parameters.Bounds
```

</details>

## $N_0$

```agda
lower-bound-parameters-gelfond : (d c c₀ Λ U : ℕ) → ℕ
lower-bound-parameters-gelfond d c c₀ Λ U =
  ( 2 *ℕ d) +ℕ
  ( c +ℕ
    ( U +ℕ
      ( c₀ +ℕ
        ( constant-exponent-parameters-gelfond c₀ +ℕ
          ( succ-ℕ (constant-base-parameters-gelfond Λ) +ℕ succ-ℕ Λ)))))
```

## Siegel の条件と $(N^4+1)^2 \le N^{12}$

```agda
leq-siegel-parameters-gelfond :
  (d N : ℕ) → leq-ℕ (2 *ℕ d) N →
  leq-ℕ
    ( 2 *ℕ (d *ℕ (exp-ℕ N 6 *ℕ N)))
    ( number-of-unknowns-auxiliary (exp-ℕ N 4))
leq-siegel-parameters-gelfond d N H =
  concatenate-eq-leq-eq-ℕ
    ( inv (associative-mul-ℕ 2 d (exp-ℕ N 7)))
    ( concatenate-leq-ℕ
      ( (2 *ℕ d) *ℕ exp-ℕ N 7)
      ( exp-ℕ N 4 *ℕ exp-ℕ N 4)
      ( succ-ℕ (exp-ℕ N 4) *ℕ succ-ℕ (exp-ℕ N 4))
      ( concatenate-leq-eq-ℕ ((2 *ℕ d) *ℕ exp-ℕ N 7)
        ( preserves-leq-left-mul-ℕ (exp-ℕ N 7) (2 *ℕ d) N H)
        ( ( commutative-mul-ℕ N (exp-ℕ N 7)) ∙
          ( left-distributive-exp-add-ℕ N 4 4)))
      ( preserves-leq-mul-ℕ
        ( exp-ℕ N 4) (succ-ℕ (exp-ℕ N 4)) (exp-ℕ N 4) (succ-ℕ (exp-ℕ N 4))
        ( succ-leq-ℕ (exp-ℕ N 4))
        ( succ-leq-ℕ (exp-ℕ N 4))))
    ( inv (square-exp-ℕ (succ-ℕ (exp-ℕ N 4))))

leq-number-of-unknowns-exp-twelve-parameters-gelfond :
  (N : ℕ) → leq-ℕ 2 N →
  leq-ℕ (number-of-unknowns-auxiliary (exp-ℕ N 4)) (exp-ℕ N 12)
leq-number-of-unknowns-exp-twelve-parameters-gelfond N H =
  leq-exp-exp-ℕ N 5 2 12 (succ-ℕ (exp-ℕ N 4))
    ( leq-one-leq-two-ℕ N H)
    ( leq-succ-exp-four-ℕ N N (refl-leq-ℕ N) H)
    ( star)
```

## 外挿の不等式

```agda
module _
  (c c₀ Λ U N M : ℕ) (H : leq-ℕ N M) (K : leq-ℕ 64 M)
  (Hc : leq-ℕ c M) (HU : leq-ℕ U M) (Hc₀ : leq-ℕ c₀ M)
  (HC : leq-ℕ (constant-exponent-parameters-gelfond c₀) M)
  (HK : leq-ℕ (succ-ℕ (constant-base-parameters-gelfond Λ)) M)
  (HΛ : leq-ℕ (succ-ℕ Λ) M)
  where

  private
    P ν L n B A F1 F2 F3 F4 F5 F6 G4 G5 W D C : ℕ
    P = exp-ℕ M 6
    ν = exp-ℕ M 7
    L = exp-ℕ N 4
    n = number-of-unknowns-auxiliary L
    B = n *ℕ bound-coefficient-auxiliary U L (exp-ℕ N 6) N
    A = bound-coefficient-auxiliary U L (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M)
    F1 = max-denominator-extrapolation c L M
    F2 = factorial-ℕ (first-order-extrapolation M)
    F3 = n *ℕ B
    F4 = exp-ℕ 3 (L *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3))
    F5 = exp-ℕ (succ-ℕ (2 *ℕ (M *ℕ Λ))) ν
    F6 = exp-ℕ (c₀ *ℕ succ-ℕ (F3 *ℕ A)) c₀
    G4 = exp-ℕ (exp-ℕ 3 (succ-ℕ Λ)) ν
    G5 = exp-ℕ (M *ℕ succ-ℕ (2 *ℕ Λ)) ν
    W = M *ℕ (exp-ℕ 3 (succ-ℕ Λ) *ℕ (M *ℕ succ-ℕ (2 *ℕ Λ)))
    D = dist-ℕ (exp-ℕ M 3) (M *ℕ Λ)
    C = constant-exponent-parameters-gelfond c₀

    one : leq-ℕ 1 M
    one = leq-one-parameters-gelfond N M H K

    one-P : leq-ℕ 1 P
    one-P = leq-one-exp-six-parameters-gelfond N M H K

    bound-n : leq-ℕ n (exp-ℕ M (10 *ℕ P))
    bound-n = leq-number-of-unknowns-parameters-gelfond N M H K

    bound-B : leq-ℕ B (exp-ℕ M (28 *ℕ P))
    bound-B =
      leq-mul-exp-mul-ℕ M P 10 18 n
        ( bound-coefficient-auxiliary U L (exp-ℕ N 6) N)
        ( bound-n)
        ( leq-bound-small-parameters-gelfond N M H K U HU)

    bound-F3 : leq-ℕ F3 (exp-ℕ M (38 *ℕ P))
    bound-F3 = leq-mul-exp-mul-ℕ M P 10 28 n B bound-n bound-B

    bound-F3A : leq-ℕ (F3 *ℕ A) (exp-ℕ M (623 *ℕ P))
    bound-F3A =
      leq-mul-exp-mul-ℕ M P 38 585 F3 A
        ( bound-F3)
        ( leq-bound-large-parameters-gelfond N M H K U HU)

    bound-c₀ : leq-ℕ c₀ (exp-ℕ M (1 *ℕ P))
    bound-c₀ =
      concatenate-leq-ℕ c₀ M (exp-ℕ M (1 *ℕ P))
        ( Hc₀)
        ( leq-exp-one-ℕ M (1 *ℕ P) one (preserves-leq-right-mul-ℕ 1 1 P one-P))

    bound-base-F6 : leq-ℕ (c₀ *ℕ succ-ℕ (F3 *ℕ A)) (exp-ℕ M (625 *ℕ P))
    bound-base-F6 =
      leq-mul-exp-mul-ℕ M P 1 624 c₀ (succ-ℕ (F3 *ℕ A))
        ( bound-c₀)
        ( leq-succ-exp-mul-ℕ M P 623 (F3 *ℕ A)
          ( leq-two-parameters-gelfond N M H K)
          ( one-P)
          ( bound-F3A))

    bound-F6 : leq-ℕ F6 (exp-ℕ M ((625 *ℕ c₀) *ℕ P))
    bound-F6 =
      leq-exp-exp-ℕ M (625 *ℕ P) c₀ ((625 *ℕ c₀) *ℕ P)
        ( c₀ *ℕ succ-ℕ (F3 *ℕ A))
        ( one)
        ( bound-base-F6)
        ( leq-eq-ℕ
          ( (625 *ℕ P) *ℕ c₀)
          ( (625 *ℕ c₀) *ℕ P)
          ( right-swap-mul-ℕ 625 P c₀))

    bound-small : leq-ℕ (F1 *ℕ (F2 *ℕ (F3 *ℕ F6))) (exp-ℕ M ν)
    bound-small =
      concatenate-leq-ℕ
        ( F1 *ℕ (F2 *ℕ (F3 *ℕ F6)))
        ( exp-ℕ M (C *ℕ P))
        ( exp-ℕ M ν)
        ( leq-mul-exp-mul-ℕ M P 66 (448 +ℕ (38 +ℕ 625 *ℕ c₀))
          ( F1)
          ( F2 *ℕ (F3 *ℕ F6))
          ( leq-max-denominator-parameters-gelfond N M H K c Hc)
          ( leq-mul-exp-mul-ℕ M P 448 (38 +ℕ 625 *ℕ c₀) F2 (F3 *ℕ F6)
            ( leq-factorial-parameters-gelfond N M H K)
            ( leq-mul-exp-mul-ℕ M P 38 (625 *ℕ c₀) F3 F6 bound-F3 bound-F6)))
        ( preserves-leq-exp-exponent-ℕ M (C *ℕ P) ν one
          ( concatenate-leq-eq-ℕ (C *ℕ P)
            ( preserves-leq-left-mul-ℕ P C M HC)
            ( commutative-mul-ℕ M P)))

    le-base : le-ℕ (W +ℕ M *ℕ Λ) (exp-ℕ M 3)
    le-base = le-base-parameters-gelfond Λ M one HK HΛ

    eq-W : exp-ℕ M ν *ℕ (G4 *ℕ G5) ＝ exp-ℕ W ν
    eq-W =
      inv
        ( ( right-distributive-exp-mul-ℕ M
            ( exp-ℕ 3 (succ-ℕ Λ) *ℕ (M *ℕ succ-ℕ (2 *ℕ Λ)))
            ( ν)) ∙
          ( ap
            ( exp-ℕ M ν *ℕ_)
            ( right-distributive-exp-mul-ℕ
              ( exp-ℕ 3 (succ-ℕ Λ))
              ( M *ℕ succ-ℕ (2 *ℕ Λ))
              ( ν))))

  extrapolation-inequality-parameters-gelfond :
    extrapolation-inequality c c₀ Λ L M B A
  pr1 extrapolation-inequality-parameters-gelfond =
    concatenate-leq-le-ℕ {M *ℕ Λ} {W +ℕ M *ℕ Λ} {exp-ℕ M 3}
      ( leq-add-ℕ' (M *ℕ Λ) W)
      ( le-base)
  pr2 extrapolation-inequality-parameters-gelfond =
    concatenate-leq-le-ℕ
      { left-side-extrapolation-inequality c c₀ Λ L M B A}
      { exp-ℕ W ν}
      { exp-ℕ D ν}
      ( concatenate-eq-leq-eq-ℕ
        ( rearrange-left-side-parameters-gelfond F1 F2 F3 F4 F5 F6)
        ( preserves-leq-mul-ℕ
          ( F1 *ℕ (F2 *ℕ (F3 *ℕ F6)))
          ( exp-ℕ M ν)
          ( F4 *ℕ F5)
          ( G4 *ℕ G5)
          ( bound-small)
          ( preserves-leq-mul-ℕ F4 G4 F5 G5
            ( leq-exp-three-parameters-gelfond N M H K Λ)
            ( leq-schwarz-factor-parameters-gelfond N M H K Λ)))
        ( eq-W))
      ( preserves-le-exp-base-ℕ ν W D
        ( leq-one-exp-ℕ M 7 one)
        ( le-dist-le-add-ℕ W (M *ℕ Λ) (exp-ℕ M 3) le-base))
```

## $N_0$ からの条件の取り出しと組み立て

```agda
module _
  (d c c₀ Λ U N : ℕ)
  (H : leq-ℕ (lower-bound-parameters-gelfond d c c₀ Λ U) N)
  where

  private
    C K : ℕ
    C = constant-exponent-parameters-gelfond c₀
    K = constant-base-parameters-gelfond Λ

    r1 r2 r3 r4 r5 : ℕ
    r5 = succ-ℕ K +ℕ succ-ℕ Λ
    r4 = C +ℕ r5
    r3 = c₀ +ℕ r4
    r2 = U +ℕ r3
    r1 = c +ℕ r2

    H1 : leq-ℕ r1 N
    H1 = leq-right-summand-ℕ (2 *ℕ d) r1 N H

    H2 : leq-ℕ r2 N
    H2 = leq-right-summand-ℕ c r2 N H1

    H3 : leq-ℕ r3 N
    H3 = leq-right-summand-ℕ U r3 N H2

    H4 : leq-ℕ r4 N
    H4 = leq-right-summand-ℕ c₀ r4 N H3

    H5 : leq-ℕ r5 N
    H5 = leq-right-summand-ℕ C r5 N H4

  leq-double-lower-bound-parameters-gelfond : leq-ℕ (2 *ℕ d) N
  leq-double-lower-bound-parameters-gelfond =
    leq-left-summand-ℕ (2 *ℕ d) r1 N H

  leq-c-lower-bound-parameters-gelfond : leq-ℕ c N
  leq-c-lower-bound-parameters-gelfond = leq-left-summand-ℕ c r2 N H1

  leq-U-lower-bound-parameters-gelfond : leq-ℕ U N
  leq-U-lower-bound-parameters-gelfond = leq-left-summand-ℕ U r3 N H2

  leq-c₀-lower-bound-parameters-gelfond : leq-ℕ c₀ N
  leq-c₀-lower-bound-parameters-gelfond = leq-left-summand-ℕ c₀ r4 N H3

  leq-constant-exponent-lower-bound-parameters-gelfond : leq-ℕ C N
  leq-constant-exponent-lower-bound-parameters-gelfond =
    leq-left-summand-ℕ C r5 N H4

  leq-constant-base-lower-bound-parameters-gelfond : leq-ℕ (succ-ℕ K) N
  leq-constant-base-lower-bound-parameters-gelfond =
    leq-left-summand-ℕ (succ-ℕ K) (succ-ℕ Λ) N H5

  leq-Λ-lower-bound-parameters-gelfond : leq-ℕ (succ-ℕ Λ) N
  leq-Λ-lower-bound-parameters-gelfond =
    leq-right-summand-ℕ (succ-ℕ K) (succ-ℕ Λ) N H5

  leq-64-lower-bound-parameters-gelfond : leq-ℕ 64 N
  leq-64-lower-bound-parameters-gelfond =
    transitive-leq-ℕ 64 66 N
      ( leq-left-summand-ℕ 66 (448 +ℕ (38 +ℕ 625 *ℕ c₀)) N
        ( leq-constant-exponent-lower-bound-parameters-gelfond))
      ( star)

  leq-two-lower-bound-parameters-gelfond : leq-ℕ 2 N
  leq-two-lower-bound-parameters-gelfond =
    transitive-leq-ℕ 2 64 N leq-64-lower-bound-parameters-gelfond star

```

## パラメータの存在

座標系の定数（$d$，$c$，$c_0$，$U$）と $\Lambda$ を固定すると，$N_0$ があって，$N \ge N_0$ なら次が成り立つ．
$L = N^4$，$n = (L+1)^2$，$B = n \cdot \mathrm{bound}(U, L, N^6, N)$，$A_M = \mathrm{bound}(U, L, (M+1)^6, M+1)$ とおく．

- Siegel の条件：$2 d N^6 N \le (N^4+1)^2$．
- $N \le M < N^2$ のすべてで `extrapolation-inequality c c₀ Λ L M B A_M`．
- $(N^4+1)^2 \le N^{12}$．

正しさの確認（対数で見た主要項）：右辺は $M^7 \cdot 3\log M$，左辺は
$M^7(\log M + \log(2\Lambda+1)) + (1+\Lambda)\log 3 \cdot N^4M^3 + O(M^6\log M)$
（$N^4M^3 \le M^7$，$\log T_1! = O(M^6\log M)$，$\log A_M, \log B = O(M^6\log M)$）．
差は $M^7(2\log M - \log(2\Lambda+1) - (1+\Lambda)\log 3) - O(M^6\log M)$ で，$M \ge N$ が大きければ正．
Waldschmidt p. 2.5 の条件（$\ell = 4, t = 6, h = 1, r = 3$）に対応する．

```agda
opaque
  parameters-gelfond :
    (d c c₀ Λ U : ℕ) →
    Σ ℕ
      ( λ N₀ →
        (N : ℕ) → leq-ℕ N₀ N →
        ( leq-ℕ
            ( 2 *ℕ (d *ℕ (exp-ℕ N 6 *ℕ N)))
            ( number-of-unknowns-auxiliary (exp-ℕ N 4))) ×
        ( ( (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
            extrapolation-inequality c c₀ Λ (exp-ℕ N 4) M
              ( number-of-unknowns-auxiliary (exp-ℕ N 4) *ℕ
                bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ N 6) N)
              ( bound-coefficient-auxiliary U (exp-ℕ N 4)
                ( exp-ℕ (succ-ℕ M) 6)
                ( succ-ℕ M))) ×
          ( leq-ℕ (number-of-unknowns-auxiliary (exp-ℕ N 4)) (exp-ℕ N 12))))
  pr1 (parameters-gelfond d c c₀ Λ U) = lower-bound-parameters-gelfond d c c₀ Λ U
  pr2 (parameters-gelfond d c c₀ Λ U) N H =
    ( leq-siegel-parameters-gelfond d N
        ( leq-double-lower-bound-parameters-gelfond d c c₀ Λ U N H) ,
      ( λ M K _ →
        extrapolation-inequality-parameters-gelfond c c₀ Λ U N M K
          ( transitive-leq-ℕ 64 N M K
            ( leq-64-lower-bound-parameters-gelfond d c c₀ Λ U N H))
          ( transitive-leq-ℕ c N M K
            ( leq-c-lower-bound-parameters-gelfond d c c₀ Λ U N H))
          ( transitive-leq-ℕ U N M K
            ( leq-U-lower-bound-parameters-gelfond d c c₀ Λ U N H))
          ( transitive-leq-ℕ c₀ N M K
            ( leq-c₀-lower-bound-parameters-gelfond d c c₀ Λ U N H))
          ( transitive-leq-ℕ (constant-exponent-parameters-gelfond c₀) N M K
            ( leq-constant-exponent-lower-bound-parameters-gelfond
              d c c₀ Λ U N H))
          ( transitive-leq-ℕ
            ( succ-ℕ (constant-base-parameters-gelfond Λ)) N M K
            ( leq-constant-base-lower-bound-parameters-gelfond d c c₀ Λ U N H))
          ( transitive-leq-ℕ (succ-ℕ Λ) N M K
            ( leq-Λ-lower-bound-parameters-gelfond d c c₀ Λ U N H))) ,
      ( leq-number-of-unknowns-exp-twelve-parameters-gelfond N
        ( leq-two-lower-bound-parameters-gelfond d c c₀ Λ U N H)))
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, p. 2.5 の条件（$\ell = 4, t = 6, h = 1, r = 3$）（未確認）．
- 主要項の比較と $N_0$ の選び方は自前の計算（`parameters-gelfond` の前の説明と，このファイルの「方針」）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`，`elementary-number-theory/inequality-natural-numbers`，
  `elementary-number-theory/strict-inequality-natural-numbers`，`elementary-number-theory/distance-natural-numbers`．
