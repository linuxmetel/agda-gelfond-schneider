# 外挿の不等式の各因子の上界

`parameters-gelfond` のための補題．$L = N^4$，$N \le M$，$64 \le M$，$P = M^6$ とおき，
外挿の不等式の左辺の各因子を $M^{kP}$（$k$ は定数）の形で上から押さえる．

| 因子 | 上界 | 補題 |
|---|---|---|
| $c^{(M+1)^6 + 2LM}$ | $M^{66P}$ | `leq-max-denominator-parameters-gelfond` |
| $((M+1)^6)!$ | $M^{448P}$ | `leq-factorial-parameters-gelfond` |
| $n = (L+1)^2$ | $M^{10P}$ | `leq-number-of-unknowns-parameters-gelfond` |
| $\mathrm{bound}(U, L, N^6, N)$ | $M^{18P}$ | `leq-bound-small-parameters-gelfond` |
| $\mathrm{bound}(U, L, (M+1)^6, M+1)$ | $M^{585P}$ | `leq-bound-large-parameters-gelfond` |
| $3^{L(1+\Lambda)M^3}$ | $(3^{\Lambda+1})^{M^7}$ | `leq-exp-three-parameters-gelfond` |
| $(2M\Lambda+1)^{M^7}$ | $(M(2\Lambda+1))^{M^7}$ | `leq-schwarz-factor-parameters-gelfond` |

最後に，$K = 3^{\Lambda+1}(2\Lambda+1)$，$W = M \cdot 3^{\Lambda+1} \cdot M(2\Lambda+1)$ について，
$K < M$，$\Lambda < M$ なら $W + M\Lambda < M^3$（`le-base-parameters-gelfond`）．

```agda
module GelfondSchneider.Gelfond.Parameters.Bounds where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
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
```

</details>

## 定数

```agda
constant-exponent-parameters-gelfond : ℕ → ℕ
constant-exponent-parameters-gelfond c₀ = 66 +ℕ (448 +ℕ (38 +ℕ 625 *ℕ c₀))

constant-base-parameters-gelfond : ℕ → ℕ
constant-base-parameters-gelfond Λ = exp-ℕ 3 (succ-ℕ Λ) *ℕ succ-ℕ (2 *ℕ Λ)
```

## $M$ についての小さな不等式

```agda
leq-one-leq-two-ℕ : (M : ℕ) → leq-ℕ 2 M → leq-ℕ 1 M
leq-one-leq-two-ℕ M H = transitive-leq-ℕ 1 2 M H star

leq-succ-double-ℕ : (M : ℕ) → leq-ℕ 1 M → leq-ℕ (succ-ℕ M) (2 *ℕ M)
leq-succ-double-ℕ M H =
  concatenate-leq-eq-ℕ (succ-ℕ M)
    ( preserves-leq-right-add-ℕ M 1 M H)
    ( inv (left-two-law-mul-ℕ M))

leq-succ-square-ℕ : (M : ℕ) → leq-ℕ 2 M → leq-ℕ (succ-ℕ M) (M *ℕ M)
leq-succ-square-ℕ M H =
  concatenate-leq-ℕ (succ-ℕ M) (2 *ℕ M) (M *ℕ M)
    ( leq-succ-double-ℕ M (leq-one-leq-two-ℕ M H))
    ( preserves-leq-left-mul-ℕ M 2 M H)

leq-exp-succ-six-ℕ :
  (M : ℕ) → leq-ℕ 1 M → leq-ℕ (exp-ℕ (succ-ℕ M) 6) (64 *ℕ exp-ℕ M 6)
leq-exp-succ-six-ℕ M H =
  concatenate-leq-eq-ℕ (exp-ℕ (succ-ℕ M) 6)
    ( preserves-leq-exp-base-ℕ 6 (succ-ℕ M) (2 *ℕ M) (leq-succ-double-ℕ M H))
    ( right-distributive-exp-mul-ℕ 2 M 6)

leq-succ-exp-four-ℕ :
  (N M : ℕ) → leq-ℕ N M → leq-ℕ 2 M →
  leq-ℕ (succ-ℕ (exp-ℕ N 4)) (exp-ℕ M 5)
leq-succ-exp-four-ℕ N M H K =
  concatenate-leq-ℕ (succ-ℕ (exp-ℕ N 4)) (2 *ℕ exp-ℕ M 4) (exp-ℕ M 5)
    ( concatenate-leq-eq-ℕ (succ-ℕ (exp-ℕ N 4))
      ( preserves-leq-add-ℕ {exp-ℕ N 4} {exp-ℕ M 4} {1} {exp-ℕ M 4}
        ( preserves-leq-exp-base-ℕ 4 N M H)
        ( leq-one-exp-ℕ M 4 (leq-one-leq-two-ℕ M K)))
      ( inv (left-two-law-mul-ℕ (exp-ℕ M 4))))
    ( concatenate-leq-eq-ℕ (2 *ℕ exp-ℕ M 4)
      ( preserves-leq-left-mul-ℕ (exp-ℕ M 4) 2 M K)
      ( commutative-mul-ℕ M (exp-ℕ M 4)))
```

## $\mathrm{bound}(U, L, T, H)$ の上界

$U \le M$，$L + 1 \le M^5$，$2 \le M$ なら $2(L+1)U^3 \le M^9$ なので
$\mathrm{bound}(U,L,T,H) = U^5 (2(L+1)U^3)^T U^{4LH} \le M^{5 + 9T + 4LH}$．

```agda
leq-exp-bound-coefficient-auxiliary :
  (M U L T H : ℕ) → leq-ℕ 2 M → leq-ℕ U M → leq-ℕ (succ-ℕ L) (exp-ℕ M 5) →
  leq-ℕ
    ( bound-coefficient-auxiliary U L T H)
    ( exp-ℕ M (5 +ℕ (9 *ℕ T +ℕ 4 *ℕ (L *ℕ H))))
leq-exp-bound-coefficient-auxiliary M U L T H K KU KL =
  leq-mul-exp-ℕ M 5 (9 *ℕ T +ℕ 4 *ℕ (L *ℕ H))
    ( exp-ℕ U 5)
    ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T *ℕ exp-ℕ U (4 *ℕ (L *ℕ H)))
    ( preserves-leq-exp-base-ℕ 5 U M KU)
    ( leq-mul-exp-ℕ M (9 *ℕ T) (4 *ℕ (L *ℕ H))
      ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T)
      ( exp-ℕ U (4 *ℕ (L *ℕ H)))
      ( leq-exp-exp-ℕ M 9 T (9 *ℕ T) (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3))
        ( leq-one-leq-two-ℕ M K)
        ( leq-mul-exp-ℕ M 1 8 2 (succ-ℕ L *ℕ exp-ℕ U 3)
          ( concatenate-leq-eq-ℕ 2 K (inv (left-unit-law-mul-ℕ M)))
          ( leq-mul-exp-ℕ M 5 3 (succ-ℕ L) (exp-ℕ U 3)
            ( KL)
            ( preserves-leq-exp-base-ℕ 3 U M KU)))
        ( refl-leq-ℕ (9 *ℕ T)))
      ( preserves-leq-exp-base-ℕ (4 *ℕ (L *ℕ H)) U M KU))
```

## 各因子の上界

```agda
module _
  (N M : ℕ) (H : leq-ℕ N M) (K : leq-ℕ 64 M)
  where

  leq-two-parameters-gelfond : leq-ℕ 2 M
  leq-two-parameters-gelfond = transitive-leq-ℕ 2 64 M K star

  leq-one-parameters-gelfond : leq-ℕ 1 M
  leq-one-parameters-gelfond = transitive-leq-ℕ 1 64 M K star

  leq-one-exp-six-parameters-gelfond : leq-ℕ 1 (exp-ℕ M 6)
  leq-one-exp-six-parameters-gelfond =
    leq-one-exp-ℕ M 6 leq-one-parameters-gelfond

  leq-mul-exp-four-parameters-gelfond :
    leq-ℕ (exp-ℕ N 4 *ℕ M) (exp-ℕ M 6)
  leq-mul-exp-four-parameters-gelfond =
    concatenate-leq-ℕ (exp-ℕ N 4 *ℕ M) (exp-ℕ M 5) (exp-ℕ M 6)
      ( preserves-leq-left-mul-ℕ M (exp-ℕ N 4) (exp-ℕ M 4)
        ( preserves-leq-exp-base-ℕ 4 N M H))
      ( preserves-leq-exp-exponent-ℕ M 5 6 leq-one-parameters-gelfond star)

  leq-exp-five-parameters-gelfond :
    leq-ℕ (exp-ℕ N 4 *ℕ N) (exp-ℕ M 6)
  leq-exp-five-parameters-gelfond =
    concatenate-leq-ℕ (exp-ℕ N 5) (exp-ℕ M 5) (exp-ℕ M 6)
      ( preserves-leq-exp-base-ℕ 5 N M H)
      ( preserves-leq-exp-exponent-ℕ M 5 6 leq-one-parameters-gelfond star)

  leq-mul-succ-parameters-gelfond :
    leq-ℕ (exp-ℕ N 4 *ℕ succ-ℕ M) (exp-ℕ M 6)
  leq-mul-succ-parameters-gelfond =
    concatenate-leq-eq-ℕ (exp-ℕ N 4 *ℕ succ-ℕ M)
      ( preserves-leq-mul-ℕ (exp-ℕ N 4) (exp-ℕ M 4) (succ-ℕ M) (M *ℕ M)
        ( preserves-leq-exp-base-ℕ 4 N M H)
        ( leq-succ-square-ℕ M leq-two-parameters-gelfond))
      ( inv (associative-mul-ℕ (exp-ℕ M 4) M M))
```

$c^{(M+1)^6 + 2LM}$：$(M+1)^6 \le 64P$，$LM \le P$．

```agda
  leq-max-denominator-parameters-gelfond :
    (c : ℕ) → leq-ℕ c M →
    leq-ℕ
      ( max-denominator-extrapolation c (exp-ℕ N 4) M)
      ( exp-ℕ M (66 *ℕ exp-ℕ M 6))
  leq-max-denominator-parameters-gelfond c Hc =
    concatenate-leq-ℕ (exp-ℕ c e) (exp-ℕ M e) (exp-ℕ M (66 *ℕ exp-ℕ M 6))
      ( preserves-leq-exp-base-ℕ e c M Hc)
      ( preserves-leq-exp-exponent-ℕ M e (66 *ℕ exp-ℕ M 6)
        ( leq-one-parameters-gelfond)
        ( leq-add-mul-ℕ 64 2 (exp-ℕ M 6)
          ( exp-ℕ (succ-ℕ M) 6)
          ( 2 *ℕ (exp-ℕ N 4 *ℕ M))
          ( leq-exp-succ-six-ℕ M leq-one-parameters-gelfond)
          ( preserves-leq-right-mul-ℕ 2 (exp-ℕ N 4 *ℕ M) (exp-ℕ M 6)
            ( leq-mul-exp-four-parameters-gelfond))))
    where
    e : ℕ
    e = exp-ℕ (succ-ℕ M) 6 +ℕ 2 *ℕ (exp-ℕ N 4 *ℕ M)
```

$T_1! \le T_1^{T_1} \le (M^7)^{T_1} = M^{7T_1} \le M^{448P}$（$T_1 = (M+1)^6 \le 64P \le M^7$）．

```agda
  leq-factorial-parameters-gelfond :
    leq-ℕ
      ( factorial-ℕ (first-order-extrapolation M))
      ( exp-ℕ M (448 *ℕ exp-ℕ M 6))
  leq-factorial-parameters-gelfond =
    concatenate-leq-ℕ (factorial-ℕ T) (exp-ℕ T T) (exp-ℕ M (448 *ℕ P))
      ( leq-factorial-exp-ℕ T)
      ( leq-exp-exp-ℕ M 7 T (448 *ℕ P) T leq-one-parameters-gelfond
        ( concatenate-leq-ℕ T (64 *ℕ P) (exp-ℕ M 7)
          ( leq-exp-succ-six-ℕ M leq-one-parameters-gelfond)
          ( concatenate-leq-eq-ℕ (64 *ℕ P)
            ( preserves-leq-left-mul-ℕ P 64 M K)
            ( commutative-mul-ℕ M P)))
        ( concatenate-leq-eq-ℕ (7 *ℕ T)
          ( preserves-leq-right-mul-ℕ 7 T (64 *ℕ P)
            ( leq-exp-succ-six-ℕ M leq-one-parameters-gelfond))
          ( inv (associative-mul-ℕ 7 64 P))))
    where
    T : ℕ
    T = exp-ℕ (succ-ℕ M) 6

    P : ℕ
    P = exp-ℕ M 6
```

$n = (L+1)^2 \le (M^5)^2 = M^{10} \le M^{10P}$．

```agda
  leq-number-of-unknowns-parameters-gelfond :
    leq-ℕ
      ( number-of-unknowns-auxiliary (exp-ℕ N 4))
      ( exp-ℕ M (10 *ℕ exp-ℕ M 6))
  leq-number-of-unknowns-parameters-gelfond =
    leq-exp-exp-ℕ M 5 2 (10 *ℕ exp-ℕ M 6) (succ-ℕ (exp-ℕ N 4))
      ( leq-one-parameters-gelfond)
      ( leq-succ-exp-four-ℕ N M H leq-two-parameters-gelfond)
      ( preserves-leq-right-mul-ℕ 10 1 (exp-ℕ M 6)
        ( leq-one-exp-six-parameters-gelfond))
```

$\mathrm{bound}(U, L, N^6, N) \le M^{5 + 9N^6 + 4N^5} \le M^{18P}$．

```agda
  leq-bound-small-parameters-gelfond :
    (U : ℕ) → leq-ℕ U M →
    leq-ℕ
      ( bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ N 6) N)
      ( exp-ℕ M (18 *ℕ exp-ℕ M 6))
  leq-bound-small-parameters-gelfond U HU =
    concatenate-leq-ℕ
      ( bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ N 6) N)
      ( exp-ℕ M e)
      ( exp-ℕ M (18 *ℕ P))
      ( leq-exp-bound-coefficient-auxiliary M U (exp-ℕ N 4) (exp-ℕ N 6) N
        ( leq-two-parameters-gelfond)
        ( HU)
        ( leq-succ-exp-four-ℕ N M H leq-two-parameters-gelfond))
      ( preserves-leq-exp-exponent-ℕ M e (18 *ℕ P) leq-one-parameters-gelfond
        ( leq-add-mul-ℕ 5 13 P 5 (9 *ℕ exp-ℕ N 6 +ℕ 4 *ℕ (exp-ℕ N 4 *ℕ N))
          ( preserves-leq-right-mul-ℕ 5 1 P leq-one-exp-six-parameters-gelfond)
          ( leq-add-mul-ℕ 9 4 P (9 *ℕ exp-ℕ N 6) (4 *ℕ (exp-ℕ N 4 *ℕ N))
            ( preserves-leq-right-mul-ℕ 9 (exp-ℕ N 6) P
              ( preserves-leq-exp-base-ℕ 6 N M H))
            ( preserves-leq-right-mul-ℕ 4 (exp-ℕ N 4 *ℕ N) P
              ( leq-exp-five-parameters-gelfond)))))
    where
    P : ℕ
    P = exp-ℕ M 6

    e : ℕ
    e = 5 +ℕ (9 *ℕ exp-ℕ N 6 +ℕ 4 *ℕ (exp-ℕ N 4 *ℕ N))
```

$\mathrm{bound}(U, L, (M+1)^6, M+1) \le M^{5 + 9 \cdot 64P + 4P} = M^{585P}$．

```agda
  leq-bound-large-parameters-gelfond :
    (U : ℕ) → leq-ℕ U M →
    leq-ℕ
      ( bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M))
      ( exp-ℕ M (585 *ℕ exp-ℕ M 6))
  leq-bound-large-parameters-gelfond U HU =
    concatenate-leq-ℕ
      ( bound-coefficient-auxiliary U (exp-ℕ N 4) T (succ-ℕ M))
      ( exp-ℕ M e)
      ( exp-ℕ M (585 *ℕ P))
      ( leq-exp-bound-coefficient-auxiliary M U (exp-ℕ N 4) T (succ-ℕ M)
        ( leq-two-parameters-gelfond)
        ( HU)
        ( leq-succ-exp-four-ℕ N M H leq-two-parameters-gelfond))
      ( preserves-leq-exp-exponent-ℕ M e (585 *ℕ P) leq-one-parameters-gelfond
        ( leq-add-mul-ℕ 5 580 P 5 (9 *ℕ T +ℕ 4 *ℕ (exp-ℕ N 4 *ℕ succ-ℕ M))
          ( preserves-leq-right-mul-ℕ 5 1 P leq-one-exp-six-parameters-gelfond)
          ( leq-add-mul-ℕ 576 4 P (9 *ℕ T) (4 *ℕ (exp-ℕ N 4 *ℕ succ-ℕ M))
            ( concatenate-leq-eq-ℕ (9 *ℕ T)
              ( preserves-leq-right-mul-ℕ 9 T (64 *ℕ P)
                ( leq-exp-succ-six-ℕ M leq-one-parameters-gelfond))
              ( inv (associative-mul-ℕ 9 64 P)))
            ( preserves-leq-right-mul-ℕ 4 (exp-ℕ N 4 *ℕ succ-ℕ M) P
              ( leq-mul-succ-parameters-gelfond)))))
    where
    T : ℕ
    T = exp-ℕ (succ-ℕ M) 6

    P : ℕ
    P = exp-ℕ M 6

    e : ℕ
    e = 5 +ℕ (9 *ℕ T +ℕ 4 *ℕ (exp-ℕ N 4 *ℕ succ-ℕ M))
```

$3^{L(\Lambda+1)M^3} \le 3^{(\Lambda+1)M^7} = (3^{\Lambda+1})^{M^7}$．

```agda
  leq-exp-three-parameters-gelfond :
    (Λ : ℕ) →
    leq-ℕ
      ( exp-ℕ 3 (exp-ℕ N 4 *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3)))
      ( exp-ℕ (exp-ℕ 3 (succ-ℕ Λ)) (exp-ℕ M 7))
  leq-exp-three-parameters-gelfond Λ =
    concatenate-leq-eq-ℕ
      ( exp-ℕ 3 (exp-ℕ N 4 *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3)))
      ( preserves-leq-exp-exponent-ℕ 3
        ( exp-ℕ N 4 *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3))
        ( succ-ℕ Λ *ℕ exp-ℕ M 7)
        ( star)
        ( concatenate-leq-eq-ℕ (exp-ℕ N 4 *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3))
          ( preserves-leq-left-mul-ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3)
            ( exp-ℕ N 4)
            ( exp-ℕ M 4)
            ( preserves-leq-exp-base-ℕ 4 N M H))
          ( ( left-swap-mul-ℕ (exp-ℕ M 4) (succ-ℕ Λ) (exp-ℕ M 3)) ∙
            ( ap (succ-ℕ Λ *ℕ_) (inv (left-distributive-exp-add-ℕ M 4 3))))))
      ( exp-mul-ℕ 3 (succ-ℕ Λ) (exp-ℕ M 7))
```

$2M\Lambda + 1 \le M(2\Lambda + 1)$．

```agda
  leq-schwarz-factor-parameters-gelfond :
    (Λ : ℕ) →
    leq-ℕ
      ( exp-ℕ (succ-ℕ (2 *ℕ (M *ℕ Λ))) (exp-ℕ M 7))
      ( exp-ℕ (M *ℕ succ-ℕ (2 *ℕ Λ)) (exp-ℕ M 7))
  leq-schwarz-factor-parameters-gelfond Λ =
    preserves-leq-exp-base-ℕ (exp-ℕ M 7)
      ( succ-ℕ (2 *ℕ (M *ℕ Λ)))
      ( M *ℕ succ-ℕ (2 *ℕ Λ))
      ( concatenate-leq-eq-ℕ (succ-ℕ (2 *ℕ (M *ℕ Λ)))
        ( preserves-leq-right-add-ℕ (2 *ℕ (M *ℕ Λ)) 1 M
          ( leq-one-parameters-gelfond))
        ( ( commutative-add-ℕ (2 *ℕ (M *ℕ Λ)) M) ∙
          ( ap (M +ℕ_) (left-swap-mul-ℕ 2 M Λ)) ∙
          ( inv (right-successor-law-mul-ℕ M (2 *ℕ Λ)))))
```

## 底の比較

$W = M \cdot (3^{\Lambda+1} \cdot M(2\Lambda+1)) = M \cdot MK$ なので
$W + M\Lambda = M(MK + \Lambda) < M(M M) = M^3$（$MK + \Lambda < MK + M = M(K+1) \le MM$）．

```agda
le-base-parameters-gelfond :
  (Λ M : ℕ) → leq-ℕ 1 M →
  leq-ℕ (succ-ℕ (constant-base-parameters-gelfond Λ)) M →
  leq-ℕ (succ-ℕ Λ) M →
  le-ℕ
    ( M *ℕ (exp-ℕ 3 (succ-ℕ Λ) *ℕ (M *ℕ succ-ℕ (2 *ℕ Λ))) +ℕ M *ℕ Λ)
    ( exp-ℕ M 3)
le-base-parameters-gelfond Λ M H HK HΛ =
  concatenate-eq-le-eq-ℕ
    ( ( ap
        ( λ z → M *ℕ z +ℕ M *ℕ Λ)
        ( left-swap-mul-ℕ (exp-ℕ 3 (succ-ℕ Λ)) M (succ-ℕ (2 *ℕ Λ)))) ∙
      ( inv (left-distributive-mul-add-ℕ M (M *ℕ K) Λ)))
    ( preserves-le-left-mul-positive-ℕ M (M *ℕ K +ℕ Λ) (M *ℕ M) H
      ( concatenate-le-leq-ℕ
        { M *ℕ K +ℕ Λ}
        { M *ℕ K +ℕ M}
        { M *ℕ M}
        ( preserves-le-left-add-ℕ (M *ℕ K) Λ M (le-leq-succ-ℕ Λ M HΛ))
        ( concatenate-eq-leq-ℕ (M *ℕ M)
          ( ( commutative-add-ℕ (M *ℕ K) M) ∙
            ( inv (right-successor-law-mul-ℕ M K)))
          ( preserves-leq-right-mul-ℕ M (succ-ℕ K) M HK))))
    ( ( inv (associative-mul-ℕ M M M)) ∙
      ( ap (λ z → (z *ℕ M) *ℕ M) (inv (left-unit-law-mul-ℕ M))))
  where
  K : ℕ
  K = constant-base-parameters-gelfond Λ
```

$w + y < x$ なら $w < \lvert x - y \rvert$（`dist-ℕ`）．

```agda
le-dist-le-add-ℕ :
  (w y x : ℕ) → le-ℕ (w +ℕ y) x → le-ℕ w (dist-ℕ x y)
le-dist-le-add-ℕ w y x H =
  reflects-le-right-add-ℕ y w (dist-ℕ x y)
    ( concatenate-le-eq-ℕ H
      ( inv
        ( ( ap (_+ℕ y) (commutative-dist-ℕ x y)) ∙
          ( is-difference-dist-ℕ' y x
            ( leq-le-ℕ y x
              ( concatenate-leq-le-ℕ {y} {w +ℕ y} {x} (leq-add-ℕ' y w) H))))))
```

## 左辺の並べ替え

```agda
rearrange-left-side-parameters-gelfond :
  (a b c x y d : ℕ) →
  a *ℕ (b *ℕ (c *ℕ (x *ℕ (y *ℕ d)))) ＝ (a *ℕ (b *ℕ (c *ℕ d))) *ℕ (x *ℕ y)
rearrange-left-side-parameters-gelfond a b c x y d =
  ( ap
    ( a *ℕ_)
    ( ( ap
        ( b *ℕ_)
        ( ( ap
            ( c *ℕ_)
            ( inv (associative-mul-ℕ x y d) ∙ commutative-mul-ℕ (x *ℕ y) d)) ∙
          ( inv (associative-mul-ℕ c d (x *ℕ y))))) ∙
      ( inv (associative-mul-ℕ b (c *ℕ d) (x *ℕ y))))) ∙
  ( inv (associative-mul-ℕ a (b *ℕ (c *ℕ d)) (x *ℕ y)))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．各因子の出どころは `Gelfond/Definitions` の
  `extrapolation-inequality` の説明（このプロジェクトの自前の計算）による．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`，
  `elementary-number-theory/distance-natural-numbers`（`is-difference-dist-ℕ'`，`commutative-dist-ℕ`），
  `elementary-number-theory/strict-inequality-natural-numbers`（`preserves-le-left-add-ℕ` など），
  `elementary-number-theory/multiplication-natural-numbers`（`right-swap-mul-ℕ` など）．
