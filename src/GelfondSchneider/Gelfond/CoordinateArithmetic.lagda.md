# 座標系の算術

座標系 $S$（`coordinate-system-ℂ`，`Gelfond/Definitions`）の整数ベクトルについて，
値 $\mathrm{ev}$ が和・整数倍・構造定数による積・冪・単位元と両立すること，
および ℓ¹ ノルム・sup ノルムの評価をまとめる．`Sums/` と同じく，証明を含むライブラリの層である．

| 名前 | 内容 |
|---|---|
| `add-complex-ℤ`，`mul-complex-ℤ`，`neg-complex-ℤ` | `complex-ℤ` は環準同型 |
| `is-zero-is-zero-complex-ℤ` | $\mathrm{complex}(k) = 0 \Rightarrow k = 0$ |
| `ev-add-vector-coordinate-system-ℂ` | $\mathrm{ev}(v + w) = \mathrm{ev}(v) + \mathrm{ev}(w)$ |
| `ev-scalar-mul-vector-coordinate-system-ℂ` | $\mathrm{ev}(kv) = k\,\mathrm{ev}(v)$ |
| `ev-sum-vector-coordinate-system-ℂ` | $\mathrm{ev}(\sum_j f_j) = \sum_j \mathrm{ev}(f_j)$ |
| `ev-linear-combination-vector-coordinate-system-ℂ` | $\mathrm{ev}(\sum_j p_j v_j) = \sum_j p_j\,\mathrm{ev}(v_j)$ |
| `ev-mul-vector-coordinate-system-ℂ` | $\mathrm{ev}(vw) = \mathrm{ev}(v)\,\mathrm{ev}(w)$ |
| `ev-power-vector-coordinate-system-ℂ` | $\mathrm{ev}(v^n) = \mathrm{ev}(v)^n$ |
| `ev-unit-coordinate-system-ℂ` | $\mathrm{ev}(u) = 1$ |
| `mul-complex-ℕ`，`power-complex-ℕ` | `complex-ℕ` は積・冪を保つ |
| `ev-coordinate-node-auxiliary` | $\mathrm{ev}(v_{ab}) = c_\beta(a+b\beta)$ |
| `ev-coordinate-term-auxiliary` | $\mathrm{ev}(w(t,h,a,b)) = D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$ |
| `l1-norm-vector-coordinate-system-ℂ` | $\lVert v\rVert_1 = \sum_l \lvert v_l\rvert$ |
| `leq-sup-norm-l1-norm-vector-coordinate-system-ℂ` | $\max_l \lvert v_l\rvert \le \lVert v\rVert_1$ |
| `leq-l1-norm-mul-vector-coordinate-system-ℂ` | $\lVert vw\rVert_1 \le U\lVert v\rVert_1\lVert w\rVert_1$ |
| `leq-l1-norm-power-vector-coordinate-system-ℂ` | $\lVert v^n\rVert_1 \le U(U\lVert v\rVert_1)^n$ |

```agda
module GelfondSchneider.Gelfond.CoordinateArithmetic where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.rational-numbers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.similarity-complex-numbers
open import complex-numbers.raising-universe-levels-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums
open import GelfondSchneider.Transcendence.Complex.Evaluation
open import GelfondSchneider.Gelfond.Liouville.Norms
open import GelfondSchneider.Gelfond.Parameters.Inequalities
```

</details>

## $\mathbb{C}$ の零と一

可換環 `commutative-ring-ℂ₀` の零・一は `raise-ℂ lzero` を通したもので，`zero-ℂ`・`one-ℂ` とは定義的には一致しない．

```agda
abstract
  eq-zero-commutative-ring-ℂ₀ :
    zero-Commutative-Ring commutative-ring-ℂ₀ ＝ zero-ℂ
  eq-zero-commutative-ring-ℂ₀ = eq-sim-ℂ (sim-raise-ℂ' lzero zero-ℂ)

  eq-one-commutative-ring-ℂ₀ :
    one-ℂ ＝ one-Commutative-Ring commutative-ring-ℂ₀
  eq-one-commutative-ring-ℂ₀ = eq-sim-ℂ (sim-raise-ℂ lzero one-ℂ)
```

## `complex-ℤ` は環準同型

```agda
abstract
  add-complex-ℤ :
    (a b : ℤ) → complex-ℤ (a +ℤ b) ＝ add-ℂ (complex-ℤ a) (complex-ℤ b)
  add-complex-ℤ a b =
    preserves-add-hom-Ring ℤ-Ring
      ( ring-Commutative-Ring commutative-ring-ℂ₀)
      ( hom-ring-complex-ℤ)
      { a}
      { b}

  mul-complex-ℤ :
    (a b : ℤ) → complex-ℤ (a *ℤ b) ＝ mul-ℂ (complex-ℤ a) (complex-ℤ b)
  mul-complex-ℤ a b =
    preserves-mul-hom-Ring ℤ-Ring
      ( ring-Commutative-Ring commutative-ring-ℂ₀)
      ( hom-ring-complex-ℤ)
      { a}
      { b}

  neg-complex-ℤ :
    (a : ℤ) → complex-ℤ (neg-ℤ a) ＝ neg-ℂ (complex-ℤ a)
  neg-complex-ℤ a =
    preserves-neg-hom-Ring ℤ-Ring
      ( ring-Commutative-Ring commutative-ring-ℂ₀)
      ( hom-ring-complex-ℤ)
      { a}

  zero-complex-ℤ :
    complex-ℤ zero-ℤ ＝ zero-Commutative-Ring commutative-ring-ℂ₀
  zero-complex-ℤ =
    preserves-zero-hom-Ring ℤ-Ring
      ( ring-Commutative-Ring commutative-ring-ℂ₀)
      ( hom-ring-complex-ℤ)

  one-complex-ℤ :
    complex-ℤ one-ℤ ＝ one-Commutative-Ring commutative-ring-ℂ₀
  one-complex-ℤ =
    preserves-one-hom-Ring ℤ-Ring
      ( ring-Commutative-Ring commutative-ring-ℂ₀)
      ( hom-ring-complex-ℤ)

complex-ℕ-complex-ℤ : (n : ℕ) → complex-ℕ n ＝ complex-ℤ (int-ℕ n)
complex-ℕ-complex-ℤ n = refl

abstract
  is-zero-is-zero-complex-ℤ :
    (k : ℤ) → complex-ℤ k ＝ zero-ℂ → k ＝ zero-ℤ
  is-zero-is-zero-complex-ℤ k p =
    ap numerator-ℚ (is-injective-real-ℚ (ap re-ℂ p))
```

## 値と演算

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  abstract
    ev-unit-coordinate-system-ℂ :
      ev-coordinate-system-ℂ S (unit-coordinate-system-ℂ S) ＝ one-ℂ
    ev-unit-coordinate-system-ℂ = eq-unit-coordinate-system-ℂ S

    ev-add-vector-coordinate-system-ℂ :
      (v w : vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (add-vector-coordinate-system-ℂ S v w) ＝
      add-ℂ (ev-coordinate-system-ℂ S v) (ev-coordinate-system-ℂ S w)
    ev-add-vector-coordinate-system-ℂ v w =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( dim-coordinate-system-ℂ S)
        ( λ l →
          ( ap
            ( λ z → mul-ℂ z (generator-coordinate-system-ℂ S l))
            ( add-complex-ℤ (v l) (w l))) ∙
          ( right-distributive-mul-add-ℂ
            ( complex-ℤ (v l))
            ( complex-ℤ (w l))
            ( generator-coordinate-system-ℂ S l)))) ∙
      ( inv
        ( interchange-add-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( dim-coordinate-system-ℂ S)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (generator-coordinate-system-ℂ S l))
          ( λ l → mul-ℂ (complex-ℤ (w l)) (generator-coordinate-system-ℂ S l))))

    ev-scalar-mul-vector-coordinate-system-ℂ :
      (n : ℤ) (v : vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (scalar-mul-vector-coordinate-system-ℂ S n v) ＝
      mul-ℂ (complex-ℤ n) (ev-coordinate-system-ℂ S v)
    ev-scalar-mul-vector-coordinate-system-ℂ n v =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( dim-coordinate-system-ℂ S)
        ( λ l →
          ( ap
            ( λ z → mul-ℂ z (generator-coordinate-system-ℂ S l))
            ( mul-complex-ℤ n (v l))) ∙
          ( associative-mul-ℂ
            ( complex-ℤ n)
            ( complex-ℤ (v l))
            ( generator-coordinate-system-ℂ S l)))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( dim-coordinate-system-ℂ S)
          ( complex-ℤ n)
          ( λ l → mul-ℂ (complex-ℤ (v l)) (generator-coordinate-system-ℂ S l))))

    ev-sum-vector-coordinate-system-ℂ :
      (n : ℕ) (f : Fin n → vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (λ l → sum-ℤ n (λ j → f j l)) ＝
      sum-ℂ₀ n (λ j → ev-coordinate-system-ℂ S (f j))
    ev-sum-vector-coordinate-system-ℂ n f =
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( dim-coordinate-system-ℂ S)
        ( λ l →
          ( ap
            ( λ z → mul-ℂ z (generator-coordinate-system-ℂ S l))
            ( preserves-sum-fin-sequence-additive-map-Commutative-Ring
              ( ℤ-Commutative-Ring)
              ( commutative-ring-ℂ₀)
              ( complex-ℤ)
              ( zero-complex-ℤ)
              ( add-complex-ℤ)
              ( n)
              ( λ j → f j l))) ∙
          ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring
            ( commutative-ring-ℂ₀)
            ( n)
            ( λ j → complex-ℤ (f j l))
            ( generator-coordinate-system-ℂ S l)))) ∙
      ( commute-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( dim-coordinate-system-ℂ S)
        ( n)
        ( λ l j →
          mul-ℂ (complex-ℤ (f j l)) (generator-coordinate-system-ℂ S l)))

    ev-linear-combination-vector-coordinate-system-ℂ :
      (n : ℕ) (p : Fin n → ℤ) (v : Fin n → vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (λ l → sum-ℤ n (λ j → mul-ℤ (p j) (v j l))) ＝
      sum-ℂ₀ n (λ j → mul-ℂ (complex-ℤ (p j)) (ev-coordinate-system-ℂ S (v j)))
    ev-linear-combination-vector-coordinate-system-ℂ n p v =
      ( ev-sum-vector-coordinate-system-ℂ n
        ( λ j → scalar-mul-vector-coordinate-system-ℂ S (p j) (v j))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n
        ( λ j → ev-scalar-mul-vector-coordinate-system-ℂ (p j) (v j)))
```

### 積

$(vw)_m = \sum_j \sum_l (v_j w_l) s_{jlm}$ なので，
$\mathrm{ev}(vw) = \sum_j \sum_l v_j w_l\,\mathrm{ev}(s_{jl\cdot}) = \sum_j \sum_l (v_j e_j)(w_l e_l)$．

```agda
  abstract
    ev-mul-vector-coordinate-system-ℂ :
      (v w : vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (mul-vector-coordinate-system-ℂ S v w) ＝
      mul-ℂ (ev-coordinate-system-ℂ S v) (ev-coordinate-system-ℂ S w)
    ev-mul-vector-coordinate-system-ℂ v w =
      ( ev-sum-vector-coordinate-system-ℂ d
        ( λ j m →
          sum-ℤ d
            ( λ l →
              mul-ℤ
                ( mul-ℤ (v j) (w l))
                ( structure-constant-coordinate-system-ℂ S j l m)))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
        ( λ j →
          ( ev-linear-combination-vector-coordinate-system-ℂ d
            ( λ l → mul-ℤ (v j) (w l))
            ( structure-constant-coordinate-system-ℂ S j)) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ d
            ( λ l →
              ( ap-mul-ℂ
                ( mul-complex-ℤ (v j) (w l))
                ( inv (eq-structure-constant-coordinate-system-ℂ S j l))) ∙
              ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
                ( complex-ℤ (v j))
                ( complex-ℤ (w l))
                ( e j)
                ( e l)))) ∙
          ( inv
            ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( d)
              ( mul-ℂ (complex-ℤ (v j)) (e j))
              ( λ l → mul-ℂ (complex-ℤ (w l)) (e l)))))) ∙
      ( inv
        ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( d)
          ( λ j → mul-ℂ (complex-ℤ (v j)) (e j))
          ( ev-coordinate-system-ℂ S w)))
      where
      d : ℕ
      d = dim-coordinate-system-ℂ S
      e : Fin d → ℂ lzero
      e = generator-coordinate-system-ℂ S

    ev-power-vector-coordinate-system-ℂ :
      (n : ℕ) (v : vector-coordinate-system-ℂ S) →
      ev-coordinate-system-ℂ S (power-vector-coordinate-system-ℂ S n v) ＝
      power-ℂ₀ n (ev-coordinate-system-ℂ S v)
    ev-power-vector-coordinate-system-ℂ zero-ℕ v =
      ev-unit-coordinate-system-ℂ ∙ eq-one-commutative-ring-ℂ₀
    ev-power-vector-coordinate-system-ℂ (succ-ℕ n) v =
      ( ev-mul-vector-coordinate-system-ℂ
        ( power-vector-coordinate-system-ℂ S n v)
        ( v)) ∙
      ( ap
        ( λ z → mul-ℂ z (ev-coordinate-system-ℂ S v))
        ( ev-power-vector-coordinate-system-ℂ n v)) ∙
      ( inv
        ( power-succ-Commutative-Ring commutative-ring-ℂ₀ n
          ( ev-coordinate-system-ℂ S v)))

    ev-numerator-coordinate-system-ℂ :
      (i : Fin k) →
      ev-coordinate-system-ℂ S (numerator-coordinate-system-ℂ S i) ＝
      mul-ℂ (complex-ℕ (denominator-coordinate-system-ℂ S i)) (x i)
    ev-numerator-coordinate-system-ℂ i =
      inv (eq-numerator-coordinate-system-ℂ S i)

    ev-power-numerator-coordinate-system-ℂ :
      (n : ℕ) (i : Fin k) →
      ev-coordinate-system-ℂ S
        ( power-vector-coordinate-system-ℂ S n
          ( numerator-coordinate-system-ℂ S i)) ＝
      mul-ℂ
        ( power-ℂ₀ n (complex-ℕ (denominator-coordinate-system-ℂ S i)))
        ( power-ℂ₀ n (x i))
    ev-power-numerator-coordinate-system-ℂ n i =
      ( ev-power-vector-coordinate-system-ℂ n
        ( numerator-coordinate-system-ℂ S i)) ∙
      ( ap (power-ℂ₀ n) (ev-numerator-coordinate-system-ℂ i)) ∙
      ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀ n _ _)
```

## 自然数の像の積と冪

```agda
abstract
  mul-complex-ℕ :
    (a b : ℕ) → complex-ℕ (a *ℕ b) ＝ mul-ℂ (complex-ℕ a) (complex-ℕ b)
  mul-complex-ℕ a b =
    ( ap complex-ℤ (inv (mul-int-ℕ a b))) ∙
    ( mul-complex-ℤ (int-ℕ a) (int-ℕ b))

  power-complex-ℕ :
    (m n : ℕ) → complex-ℕ (exp-ℕ m n) ＝ power-ℂ₀ n (complex-ℕ m)
  power-complex-ℕ m zero-ℕ = one-complex-ℤ
  power-complex-ℕ m (succ-ℕ n) =
    ( mul-complex-ℕ (exp-ℕ m n) m) ∙
    ( ap (λ z → mul-ℂ z (complex-ℕ m)) (power-complex-ℕ m n)) ∙
    ( inv (power-succ-Commutative-Ring commutative-ring-ℂ₀ n (complex-ℕ m)))
```

## 項の座標 $w(t,h,a,b)$ の値

$$
\mathrm{ev}(w(t,h,a,b)) = D_{t,h} \cdot (a+b\beta)^t\,\alpha^{ah}\,\gamma^{bh}
$$

（`coordinate-term-auxiliary`，`denominator-auxiliary`）．右辺の積の形は `term-auxiliary-ℂ` の $p(a,b)$ 以外の部分と同じ．

```agda
abstract
  rearrange-ev-coordinate-term-auxiliary :
    (P1 P2 Q R S1 X S2 Y : ℂ lzero) →
    mul-ℂ
      ( mul-ℂ P1 P2)
      ( mul-ℂ (mul-ℂ (mul-ℂ Q R) (mul-ℂ S1 X)) (mul-ℂ S2 Y)) ＝
    mul-ℂ
      ( mul-ℂ Q (mul-ℂ (mul-ℂ P1 S1) (mul-ℂ P2 S2)))
      ( mul-ℂ R (mul-ℂ X Y))
  rearrange-ev-coordinate-term-auxiliary P1 P2 Q R S1 X S2 Y =
    ( ap
      ( mul-ℂ (mul-ℂ P1 P2))
      ( ( associative-mul-ℂ (mul-ℂ Q R) (mul-ℂ S1 X) (mul-ℂ S2 Y)) ∙
        ( ap
          ( mul-ℂ (mul-ℂ Q R))
          ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
            S1 X S2 Y)))) ∙
    ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
      ( mul-ℂ P1 P2)
      ( mul-ℂ Q R)
      ( mul-ℂ (mul-ℂ S1 S2) (mul-ℂ X Y))) ∙
    ( ap
      ( mul-ℂ (mul-ℂ Q R))
      ( ( inv
          ( associative-mul-ℂ (mul-ℂ P1 P2) (mul-ℂ S1 S2) (mul-ℂ X Y))) ∙
        ( ap
          ( λ z → mul-ℂ z (mul-ℂ X Y))
          ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
            P1 P2 S1 S2)))) ∙
    ( interchange-mul-mul-Commutative-Ring commutative-ring-ℂ₀
      Q R (mul-ℂ (mul-ℂ P1 S1) (mul-ℂ P2 S2)) (mul-ℂ X Y))

  split-exponent-coordinate-term-auxiliary :
    (L a h : ℕ) → leq-ℕ a L →
    (dist-ℕ L a *ℕ h) +ℕ (a *ℕ h) ＝ L *ℕ h
  split-exponent-coordinate-term-auxiliary L a h H =
    ( inv (right-distributive-mul-add-ℕ (dist-ℕ L a) a h)) ∙
    ( ap
      ( _*ℕ h)
      ( ( commutative-add-ℕ (dist-ℕ L a) a) ∙
        ( ap (a +ℕ_) (commutative-dist-ℕ L a)) ∙
        ( is-additive-right-inverse-dist-ℕ a L H)))

  power-split-exponent-coordinate-term-auxiliary :
    (z : ℂ lzero) (L a h : ℕ) → leq-ℕ a L →
    mul-ℂ (power-ℂ₀ (dist-ℕ L a *ℕ h) z) (power-ℂ₀ (a *ℕ h) z) ＝
    power-ℂ₀ (L *ℕ h) z
  power-split-exponent-coordinate-term-auxiliary z L a h H =
    ( inv
      ( distributive-power-add-Commutative-Ring commutative-ring-ℂ₀
        ( dist-ℕ L a *ℕ h)
        ( a *ℕ h))) ∙
    ( ap (λ n → power-ℂ₀ n z) (split-exponent-coordinate-term-auxiliary L a h H))

module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  where

  abstract
    ev-coordinate-node-auxiliary :
      (L : ℕ) (a b : Fin (succ-ℕ L)) →
      ev-coordinate-system-ℂ S (coordinate-node-auxiliary S L a b) ＝
      mul-ℂ
        ( complex-ℕ (denominator-β-coordinate-system-ℂ S))
        ( node-auxiliary-ℂ L β a b)
    ev-coordinate-node-auxiliary L a b =
      ( ev-add-vector-coordinate-system-ℂ S _ _) ∙
      ( ap-add-ℂ
        ( ( ev-scalar-mul-vector-coordinate-system-ℂ S _
            ( unit-coordinate-system-ℂ S)) ∙
          ( ap (mul-ℂ _) (ev-unit-coordinate-system-ℂ S)) ∙
          ( right-unit-law-mul-ℂ _) ∙
          ( mul-complex-ℕ (nat-Fin (succ-ℕ L) a) cβ) ∙
          ( commutative-mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) a)) (complex-ℕ cβ)))
        ( ( ev-scalar-mul-vector-coordinate-system-ℂ S _
            ( numerator-coordinate-system-ℂ S index-β-Fin-3)) ∙
          ( ap (mul-ℂ _) (ev-numerator-coordinate-system-ℂ S index-β-Fin-3)) ∙
          ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
            ( complex-ℕ (nat-Fin (succ-ℕ L) b))
            ( complex-ℕ cβ)
            ( β)))) ∙
      ( inv
        ( left-distributive-mul-add-ℂ
          ( complex-ℕ cβ)
          ( complex-ℕ (nat-Fin (succ-ℕ L) a))
          ( mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β)))
      where
      cβ : ℕ
      cβ = denominator-β-coordinate-system-ℂ S

    ev-coordinate-term-auxiliary :
      (L t h : ℕ) (a b : Fin (succ-ℕ L)) →
      ev-coordinate-system-ℂ S (coordinate-term-auxiliary S L t h a b) ＝
      mul-ℂ
        ( complex-ℕ (denominator-auxiliary S L t h))
        ( mul-ℂ
          ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
          ( mul-ℂ
            ( power-ℂ₀ (nat-Fin (succ-ℕ L) a *ℕ h) α)
            ( power-ℂ₀ (nat-Fin (succ-ℕ L) b *ℕ h) γ)))
    ev-coordinate-term-auxiliary L t h a b =
      ( ev-scalar-mul-vector-coordinate-system-ℂ S _ _) ∙
      ( ap-mul-ℂ
        ( ( mul-complex-ℕ
            ( exp-ℕ cα (dist-ℕ L a' *ℕ h))
            ( exp-ℕ cγ (dist-ℕ L b' *ℕ h))) ∙
          ( ap-mul-ℂ
            ( power-complex-ℕ cα (dist-ℕ L a' *ℕ h))
            ( power-complex-ℕ cγ (dist-ℕ L b' *ℕ h))))
        ( ( ev-mul-vector-coordinate-system-ℂ S _ _) ∙
          ( ap-mul-ℂ
            ( ( ev-mul-vector-coordinate-system-ℂ S _ _) ∙
              ( ap-mul-ℂ
                ( ( ev-power-vector-coordinate-system-ℂ S t
                    ( coordinate-node-auxiliary S L a b)) ∙
                  ( ap (power-ℂ₀ t) (ev-coordinate-node-auxiliary L a b)) ∙
                  ( distributive-power-mul-Commutative-Ring commutative-ring-ℂ₀
                    t _ _))
                ( ev-power-numerator-coordinate-system-ℂ S
                  ( a' *ℕ h)
                  ( index-α-Fin-3))))
            ( ev-power-numerator-coordinate-system-ℂ S
              ( b' *ℕ h)
              ( index-γ-Fin-3))))) ∙
      ( rearrange-ev-coordinate-term-auxiliary _ _ _ _ _ _ _ _) ∙
      ( ap
        ( λ z →
          mul-ℂ z
            ( mul-ℂ
              ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
              ( mul-ℂ (power-ℂ₀ (a' *ℕ h) α) (power-ℂ₀ (b' *ℕ h) γ))))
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
      where
      cα cβ cγ a' b' : ℕ
      cα = denominator-α-coordinate-system-ℂ S
      cβ = denominator-β-coordinate-system-ℂ S
      cγ = denominator-γ-coordinate-system-ℂ S
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
```

## 自然数の有限和・最大値・冪の補題

`Sums/` 候補（自然数の和についての一般的な補題）．
`preserves-leq-sum-fin-sequence-ℕ`，`left-distributive-mul-sum-fin-sequence-ℕ`，`leq-max-Fin-ℕ`，
`leq-bound-max-Fin-ℕ` は `Gelfond/Liouville/Norms` のもの，冪の単調性は
`Gelfond/Parameters/Inequalities` のものを使う（重複を避ける）．

```agda
abstract
  right-distributive-mul-sum-fin-sequence-ℕ :
    (n : ℕ) (f : Fin n → ℕ) (c : ℕ) →
    sum-fin-sequence-ℕ n f *ℕ c ＝ sum-fin-sequence-ℕ n (λ i → f i *ℕ c)
  right-distributive-mul-sum-fin-sequence-ℕ zero-ℕ f c = refl
  right-distributive-mul-sum-fin-sequence-ℕ (succ-ℕ n) f c =
    ( right-distributive-mul-add-ℕ
      ( sum-fin-sequence-ℕ n (f ∘ inl))
      ( f (inr star))
      ( c)) ∙
    ( ap
      ( _+ℕ (f (inr star) *ℕ c))
      ( right-distributive-mul-sum-fin-sequence-ℕ n (f ∘ inl) c))

  interchange-add-sum-fin-sequence-ℕ :
    (n : ℕ) (f g : Fin n → ℕ) →
    sum-fin-sequence-ℕ n f +ℕ sum-fin-sequence-ℕ n g ＝
    sum-fin-sequence-ℕ n (λ i → f i +ℕ g i)
  interchange-add-sum-fin-sequence-ℕ zero-ℕ f g = refl
  interchange-add-sum-fin-sequence-ℕ (succ-ℕ n) f g =
    ( interchange-law-add-add-ℕ
      ( sum-fin-sequence-ℕ n (f ∘ inl))
      ( f (inr star))
      ( sum-fin-sequence-ℕ n (g ∘ inl))
      ( g (inr star))) ∙
    ( ap
      ( _+ℕ (f (inr star) +ℕ g (inr star)))
      ( interchange-add-sum-fin-sequence-ℕ n (f ∘ inl) (g ∘ inl)))

  commute-sum-fin-sequence-ℕ :
    (m n : ℕ) (f : Fin m → Fin n → ℕ) →
    sum-fin-sequence-ℕ m (λ i → sum-fin-sequence-ℕ n (f i)) ＝
    sum-fin-sequence-ℕ n (λ j → sum-fin-sequence-ℕ m (λ i → f i j))
  commute-sum-fin-sequence-ℕ zero-ℕ n f =
    inv
      ( ( htpy-sum-fin-sequence-ℕ n (λ j → refl)) ∙
        ( constant-sum-fin-sequence-ℕ n zero-ℕ) ∙
        ( right-zero-law-mul-ℕ n))
  commute-sum-fin-sequence-ℕ (succ-ℕ m) n f =
    ( ap
      ( _+ℕ sum-fin-sequence-ℕ n (f (inr star)))
      ( commute-sum-fin-sequence-ℕ m n (f ∘ inl))) ∙
    ( interchange-add-sum-fin-sequence-ℕ n
      ( λ j → sum-fin-sequence-ℕ m (λ i → f (inl i) j))
      ( f (inr star)))

  leq-max-sum-Fin-ℕ :
    (n : ℕ) (f : Fin n → ℕ) → max-Fin-ℕ n f ≤-ℕ sum-fin-sequence-ℕ n f
  leq-max-sum-Fin-ℕ n f =
    leq-bound-max-Fin-ℕ n f (sum-fin-sequence-ℕ n f) (leq-sum-fin-sequence-ℕ n f)
```

## ℓ¹ ノルムと sup ノルム

$\lVert v\rVert_1 = \sum_l \lvert v_l\rvert$．$U$ = `size-coordinate-system-ℂ S` とすると，

- $\max_l \lvert v_l\rvert \le \lVert v\rVert_1$
- $\lVert v + w\rVert_1 \le \lVert v\rVert_1 + \lVert w\rVert_1$，$\lVert kv\rVert_1 = \lvert k\rvert\,\lVert v\rVert_1$
- $\sum_m \lvert s_{jlm}\rvert$，$\lVert u\rVert_1$，$\lVert g_i\rVert_1$，$c_i$ はどれも $U$ 以下，$U \ge 1$
- $\lVert vw\rVert_1 \le U\,\lVert v\rVert_1\lVert w\rVert_1$，$\lVert v^n\rVert_1 \le U\,(U\lVert v\rVert_1)^n$

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  l1-norm-vector-coordinate-system-ℂ : vector-coordinate-system-ℂ S → ℕ
  l1-norm-vector-coordinate-system-ℂ v =
    sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S) (λ l → abs-ℤ (v l))

  abstract
    leq-sup-norm-l1-norm-vector-coordinate-system-ℂ :
      (v : vector-coordinate-system-ℂ S) →
      sup-norm-vector-coordinate-system-ℂ S v ≤-ℕ
      l1-norm-vector-coordinate-system-ℂ v
    leq-sup-norm-l1-norm-vector-coordinate-system-ℂ v =
      leq-max-sum-Fin-ℕ (dim-coordinate-system-ℂ S) (λ l → abs-ℤ (v l))

    leq-coordinate-sup-norm-vector-coordinate-system-ℂ :
      (v : vector-coordinate-system-ℂ S) (l : Fin (dim-coordinate-system-ℂ S)) →
      abs-ℤ (v l) ≤-ℕ sup-norm-vector-coordinate-system-ℂ S v
    leq-coordinate-sup-norm-vector-coordinate-system-ℂ v =
      leq-max-Fin-ℕ (dim-coordinate-system-ℂ S) (λ l → abs-ℤ (v l))

    leq-l1-norm-add-vector-coordinate-system-ℂ :
      (v w : vector-coordinate-system-ℂ S) →
      l1-norm-vector-coordinate-system-ℂ (add-vector-coordinate-system-ℂ S v w) ≤-ℕ
      l1-norm-vector-coordinate-system-ℂ v +ℕ l1-norm-vector-coordinate-system-ℂ w
    leq-l1-norm-add-vector-coordinate-system-ℂ v w =
      concatenate-leq-eq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ (add-vector-coordinate-system-ℂ S v w))
        ( preserves-leq-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
          ( λ l → abs-ℤ (v l +ℤ w l))
          ( λ l → abs-ℤ (v l) +ℕ abs-ℤ (w l))
          ( λ l → subadditive-abs-ℤ (v l) (w l)))
        ( inv
          ( interchange-add-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
            ( λ l → abs-ℤ (v l))
            ( λ l → abs-ℤ (w l))))

    l1-norm-scalar-mul-vector-coordinate-system-ℂ :
      (n : ℤ) (v : vector-coordinate-system-ℂ S) →
      l1-norm-vector-coordinate-system-ℂ
        ( scalar-mul-vector-coordinate-system-ℂ S n v) ＝
      abs-ℤ n *ℕ l1-norm-vector-coordinate-system-ℂ v
    l1-norm-scalar-mul-vector-coordinate-system-ℂ n v =
      ( htpy-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
        ( λ l → multiplicative-abs-ℤ n (v l))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
          ( abs-ℤ n)
          ( λ l → abs-ℤ (v l))))
```

### $U$ による評価

$U = 1 + (A + (B + (C + D)))$ と分けて書く．

```agda
  sum-structure-constant-coordinate-system-ℂ :
    (j l : Fin (dim-coordinate-system-ℂ S)) → ℕ
  sum-structure-constant-coordinate-system-ℂ j l =
    sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
      ( λ m → abs-ℤ (structure-constant-coordinate-system-ℂ S j l m))

  sum-row-structure-constant-coordinate-system-ℂ :
    Fin (dim-coordinate-system-ℂ S) → ℕ
  sum-row-structure-constant-coordinate-system-ℂ j =
    sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
      ( sum-structure-constant-coordinate-system-ℂ j)

  size-A-coordinate-system-ℂ : ℕ
  size-A-coordinate-system-ℂ =
    sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
      ( sum-row-structure-constant-coordinate-system-ℂ)

  size-B-coordinate-system-ℂ : ℕ
  size-B-coordinate-system-ℂ =
    l1-norm-vector-coordinate-system-ℂ (unit-coordinate-system-ℂ S)

  size-C-coordinate-system-ℂ : ℕ
  size-C-coordinate-system-ℂ =
    sum-fin-sequence-ℕ k
      ( λ i →
        l1-norm-vector-coordinate-system-ℂ (numerator-coordinate-system-ℂ S i))

  size-D-coordinate-system-ℂ : ℕ
  size-D-coordinate-system-ℂ =
    sum-fin-sequence-ℕ k (denominator-coordinate-system-ℂ S)

  size-CD-coordinate-system-ℂ : ℕ
  size-CD-coordinate-system-ℂ =
    size-C-coordinate-system-ℂ +ℕ size-D-coordinate-system-ℂ

  size-BCD-coordinate-system-ℂ : ℕ
  size-BCD-coordinate-system-ℂ =
    size-B-coordinate-system-ℂ +ℕ size-CD-coordinate-system-ℂ

  size-ABCD-coordinate-system-ℂ : ℕ
  size-ABCD-coordinate-system-ℂ =
    size-A-coordinate-system-ℂ +ℕ size-BCD-coordinate-system-ℂ

  abstract
    leq-ABCD-size-coordinate-system-ℂ :
      size-ABCD-coordinate-system-ℂ ≤-ℕ size-coordinate-system-ℂ S
    leq-ABCD-size-coordinate-system-ℂ =
      succ-leq-ℕ size-ABCD-coordinate-system-ℂ

    leq-BCD-size-coordinate-system-ℂ :
      size-BCD-coordinate-system-ℂ ≤-ℕ size-coordinate-system-ℂ S
    leq-BCD-size-coordinate-system-ℂ =
      transitive-leq-ℕ
        ( size-BCD-coordinate-system-ℂ)
        ( size-ABCD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-ABCD-size-coordinate-system-ℂ)
        ( leq-add-ℕ' size-BCD-coordinate-system-ℂ size-A-coordinate-system-ℂ)

    leq-CD-size-coordinate-system-ℂ :
      size-CD-coordinate-system-ℂ ≤-ℕ size-coordinate-system-ℂ S
    leq-CD-size-coordinate-system-ℂ =
      transitive-leq-ℕ
        ( size-CD-coordinate-system-ℂ)
        ( size-BCD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-BCD-size-coordinate-system-ℂ)
        ( leq-add-ℕ' size-CD-coordinate-system-ℂ size-B-coordinate-system-ℂ)

    leq-sum-structure-constant-size-coordinate-system-ℂ :
      (j l : Fin (dim-coordinate-system-ℂ S)) →
      sum-structure-constant-coordinate-system-ℂ j l ≤-ℕ
      size-coordinate-system-ℂ S
    leq-sum-structure-constant-size-coordinate-system-ℂ j l =
      transitive-leq-ℕ
        ( sum-structure-constant-coordinate-system-ℂ j l)
        ( size-ABCD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-ABCD-size-coordinate-system-ℂ)
        ( transitive-leq-ℕ
          ( sum-structure-constant-coordinate-system-ℂ j l)
          ( size-A-coordinate-system-ℂ)
          ( size-ABCD-coordinate-system-ℂ)
          ( leq-add-ℕ size-A-coordinate-system-ℂ size-BCD-coordinate-system-ℂ)
          ( transitive-leq-ℕ
            ( sum-structure-constant-coordinate-system-ℂ j l)
            ( sum-row-structure-constant-coordinate-system-ℂ j)
            ( size-A-coordinate-system-ℂ)
            ( leq-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
              ( sum-row-structure-constant-coordinate-system-ℂ)
              ( j))
            ( leq-sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
              ( sum-structure-constant-coordinate-system-ℂ j)
              ( l))))

    leq-l1-norm-unit-size-coordinate-system-ℂ :
      l1-norm-vector-coordinate-system-ℂ (unit-coordinate-system-ℂ S) ≤-ℕ
      size-coordinate-system-ℂ S
    leq-l1-norm-unit-size-coordinate-system-ℂ =
      transitive-leq-ℕ
        ( size-B-coordinate-system-ℂ)
        ( size-BCD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-BCD-size-coordinate-system-ℂ)
        ( leq-add-ℕ size-B-coordinate-system-ℂ size-CD-coordinate-system-ℂ)

    leq-l1-norm-numerator-size-coordinate-system-ℂ :
      (i : Fin k) →
      l1-norm-vector-coordinate-system-ℂ (numerator-coordinate-system-ℂ S i) ≤-ℕ
      size-coordinate-system-ℂ S
    leq-l1-norm-numerator-size-coordinate-system-ℂ i =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ (numerator-coordinate-system-ℂ S i))
        ( size-CD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-CD-size-coordinate-system-ℂ)
        ( transitive-leq-ℕ
          ( l1-norm-vector-coordinate-system-ℂ
            ( numerator-coordinate-system-ℂ S i))
          ( size-C-coordinate-system-ℂ)
          ( size-CD-coordinate-system-ℂ)
          ( leq-add-ℕ size-C-coordinate-system-ℂ size-D-coordinate-system-ℂ)
          ( leq-sum-fin-sequence-ℕ k
            ( λ i' →
              l1-norm-vector-coordinate-system-ℂ
                ( numerator-coordinate-system-ℂ S i'))
            ( i)))

    leq-denominator-size-coordinate-system-ℂ :
      (i : Fin k) →
      denominator-coordinate-system-ℂ S i ≤-ℕ size-coordinate-system-ℂ S
    leq-denominator-size-coordinate-system-ℂ i =
      transitive-leq-ℕ
        ( denominator-coordinate-system-ℂ S i)
        ( size-CD-coordinate-system-ℂ)
        ( size-coordinate-system-ℂ S)
        ( leq-CD-size-coordinate-system-ℂ)
        ( transitive-leq-ℕ
          ( denominator-coordinate-system-ℂ S i)
          ( size-D-coordinate-system-ℂ)
          ( size-CD-coordinate-system-ℂ)
          ( leq-add-ℕ' size-D-coordinate-system-ℂ size-C-coordinate-system-ℂ)
          ( leq-sum-fin-sequence-ℕ k (denominator-coordinate-system-ℂ S) i))
```

### 積と冪

```agda
  abstract
    leq-l1-norm-mul-vector-coordinate-system-ℂ :
      (v w : vector-coordinate-system-ℂ S) →
      l1-norm-vector-coordinate-system-ℂ (mul-vector-coordinate-system-ℂ S v w) ≤-ℕ
      size-coordinate-system-ℂ S *ℕ
      ( l1-norm-vector-coordinate-system-ℂ v *ℕ
        l1-norm-vector-coordinate-system-ℂ w)
    leq-l1-norm-mul-vector-coordinate-system-ℂ v w =
      transitive-leq-ℕ N1 T2 goal
        ( concatenate-leq-eq-ℕ T2
          ( preserves-leq-sum-fin-sequence-ℕ d
            ( λ j →
              sum-fin-sequence-ℕ d
                ( λ l →
                  (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-system-ℂ j l))
            ( λ j → sum-fin-sequence-ℕ d (λ l → (a j *ℕ b l) *ℕ U))
            ( λ j →
              preserves-leq-sum-fin-sequence-ℕ d
                ( λ l →
                  (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-system-ℂ j l)
                ( λ l → (a j *ℕ b l) *ℕ U)
                ( λ l →
                  preserves-leq-right-mul-ℕ
                    ( a j *ℕ b l)
                    ( sum-structure-constant-coordinate-system-ℂ j l)
                    ( U)
                    ( leq-sum-structure-constant-size-coordinate-system-ℂ j l))))
          ( ( htpy-sum-fin-sequence-ℕ d
              ( λ j →
                inv
                  ( right-distributive-mul-sum-fin-sequence-ℕ d
                    ( λ l → a j *ℕ b l)
                    ( U)))) ∙
            ( inv
              ( right-distributive-mul-sum-fin-sequence-ℕ d
                ( λ j → sum-fin-sequence-ℕ d (λ l → a j *ℕ b l))
                ( U))) ∙
            ( ap
              ( _*ℕ U)
              ( ( htpy-sum-fin-sequence-ℕ d
                  ( λ j →
                    inv (left-distributive-mul-sum-fin-sequence-ℕ d (a j) b))) ∙
                ( inv
                  ( right-distributive-mul-sum-fin-sequence-ℕ d a
                    ( sum-fin-sequence-ℕ d b))))) ∙
            ( commutative-mul-ℕ
              ( sum-fin-sequence-ℕ d a *ℕ sum-fin-sequence-ℕ d b)
              ( U))))
        ( concatenate-leq-eq-ℕ N1
          ( preserves-leq-sum-fin-sequence-ℕ d
            ( λ m → abs-ℤ (mul-vector-coordinate-system-ℂ S v w m))
            ( λ m → sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (Y j m)))
            ( λ m →
              transitive-leq-ℕ
                ( abs-ℤ (mul-vector-coordinate-system-ℂ S v w m))
                ( sum-fin-sequence-ℕ d (λ j → abs-ℤ (inner m j)))
                ( sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (Y j m)))
                ( preserves-leq-sum-fin-sequence-ℕ d
                  ( λ j → abs-ℤ (inner m j))
                  ( λ j → sum-fin-sequence-ℕ d (Y j m))
                  ( λ j →
                    concatenate-leq-eq-ℕ
                      ( abs-ℤ (inner m j))
                      ( leq-abs-sum-fin-sequence-ℤ d (λ l → X j l m))
                      ( htpy-sum-fin-sequence-ℕ d
                        ( λ l →
                          ( multiplicative-abs-ℤ
                            ( mul-ℤ (v j) (w l))
                            ( structure-constant-coordinate-system-ℂ S j l m)) ∙
                          ( ap
                            ( _*ℕ σ j l m)
                            ( multiplicative-abs-ℤ (v j) (w l)))))))
                ( leq-abs-sum-fin-sequence-ℤ d (inner m))))
          ( ( commute-sum-fin-sequence-ℕ d d
              ( λ m j → sum-fin-sequence-ℕ d (Y j m))) ∙
            ( htpy-sum-fin-sequence-ℕ d
              ( λ j →
                ( commute-sum-fin-sequence-ℕ d d (λ m l → Y j m l)) ∙
                ( htpy-sum-fin-sequence-ℕ d
                  ( λ l →
                    inv
                      ( left-distributive-mul-sum-fin-sequence-ℕ d
                        ( a j *ℕ b l)
                        ( σ j l))))))))
      where
      d U : ℕ
      d = dim-coordinate-system-ℂ S
      U = size-coordinate-system-ℂ S
      a b : Fin d → ℕ
      a j = abs-ℤ (v j)
      b l = abs-ℤ (w l)
      σ : Fin d → Fin d → Fin d → ℕ
      σ j l m = abs-ℤ (structure-constant-coordinate-system-ℂ S j l m)
      X : Fin d → Fin d → Fin d → ℤ
      X j l m =
        mul-ℤ (mul-ℤ (v j) (w l)) (structure-constant-coordinate-system-ℂ S j l m)
      inner : Fin d → Fin d → ℤ
      inner m j = sum-ℤ d (λ l → X j l m)
      Y : Fin d → Fin d → Fin d → ℕ
      Y j m l = (a j *ℕ b l) *ℕ σ j l m
      N1 T2 goal : ℕ
      N1 =
        l1-norm-vector-coordinate-system-ℂ (mul-vector-coordinate-system-ℂ S v w)
      T2 =
        sum-fin-sequence-ℕ d
          ( λ j →
            sum-fin-sequence-ℕ d
              ( λ l →
                (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-system-ℂ j l))
      goal =
        U *ℕ
        ( l1-norm-vector-coordinate-system-ℂ v *ℕ
          l1-norm-vector-coordinate-system-ℂ w)

    leq-l1-norm-power-vector-coordinate-system-ℂ :
      (n : ℕ) (v : vector-coordinate-system-ℂ S) →
      l1-norm-vector-coordinate-system-ℂ (power-vector-coordinate-system-ℂ S n v) ≤-ℕ
      size-coordinate-system-ℂ S *ℕ
      exp-ℕ
        ( size-coordinate-system-ℂ S *ℕ l1-norm-vector-coordinate-system-ℂ v)
        ( n)
    leq-l1-norm-power-vector-coordinate-system-ℂ zero-ℕ v =
      concatenate-leq-eq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ (unit-coordinate-system-ℂ S))
        ( leq-l1-norm-unit-size-coordinate-system-ℂ)
        ( inv (right-unit-law-mul-ℕ (size-coordinate-system-ℂ S)))
    leq-l1-norm-power-vector-coordinate-system-ℂ (succ-ℕ n) v =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ
          ( power-vector-coordinate-system-ℂ S (succ-ℕ n) v))
        ( U *ℕ (P *ℕ X))
        ( U *ℕ exp-ℕ (U *ℕ X) (succ-ℕ n))
        ( concatenate-leq-eq-ℕ
          ( U *ℕ (P *ℕ X))
          ( preserves-leq-right-mul-ℕ U (P *ℕ X) ((U *ℕ E) *ℕ X)
            ( preserves-leq-left-mul-ℕ X P (U *ℕ E)
              ( leq-l1-norm-power-vector-coordinate-system-ℂ n v)))
          ( ap
            ( U *ℕ_)
            ( ( ap (_*ℕ X) (commutative-mul-ℕ U E)) ∙
              ( associative-mul-ℕ E U X))))
        ( leq-l1-norm-mul-vector-coordinate-system-ℂ
          ( power-vector-coordinate-system-ℂ S n v)
          ( v))
      where
      U X P E : ℕ
      U = size-coordinate-system-ℂ S
      X = l1-norm-vector-coordinate-system-ℂ v
      P =
        l1-norm-vector-coordinate-system-ℂ (power-vector-coordinate-system-ℂ S n v)
      E = exp-ℕ (U *ℕ X) n
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（座標系の設定は，このプロジェクトでの構成（STRUCTURE.md §4.1））．
  ℓ¹ ノルムの劣乗法性と冪の評価は `Gelfond.Siegel` の `leq-bound-coefficient-auxiliary` の前に書いた $A_0$ の導出（手順 1–2）に従った．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `ring-theory/homomorphisms-rings`（`preserves-add-hom-Ring`，`preserves-mul-hom-Ring` など），
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`（分配則・`interchange-add-…`），
  `commutative-algebra/powers-of-elements-commutative-rings`（`power-succ-…`，`distributive-power-…`），
  `complex-numbers/raising-universe-levels-complex-numbers`（`sim-raise-ℂ`），
  `elementary-number-theory/maximum-natural-numbers`（`max-Fin-ℕ`）．
- `Transcendence/Complex/Evaluation` の `hom-ring-complex-ℤ` を使った．
