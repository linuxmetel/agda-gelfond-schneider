# Siegel の補題の適用と $A_0$ の上界

## 方針

1. **値の補題：** $\mathrm{ev}(w(t,h,a,b)) = D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$
   （`ev-coordinate-term-auxiliary`，`Gelfond/CoordinateArithmetic`）．
2. **Siegel の適用：** 未知数 $(a,b)$ を `product-Fin (L+1) (L+1)` で `Fin ((L+1)(L+1))` に，
   方程式 $(m,(t,h))$ を `product-Fin d (T·H)` と `product-Fin T H` で `Fin (d·(T·H))` に並べ，
   Siegel の補題（`siegel-lemma`）を $A = A_0$，$B = nA_0$ で使う．
   条件 $(B^2+1)^{m} < (B+1)^n$ は $n \ge 2m$，$B \ge 1$ から（`siegel-condition-auxiliary`）．
   $A_0 \ge 1$ は $w(0,0,a,b)$ の値が $D_{0,0} \ne 0$ 倍の $1$ であることから（$T, H \ge 1$）．
   座標が全部 $0$ なら $D_{t,h}F_t(h) = 0$，$D_{t,h} \ge 1$ で $F_t(h) = 0$．
3. **$A_0$ の上界：** `Gelfond/Siegel/Bound`．

```agda
module GelfondSchneider.Gelfond.Siegel where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.action-on-identifications-binary-functions
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.equivalences
open import foundation.transport-along-identifications
open import foundation.function-extensionality
open import foundation.disjunction

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.invertible-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.rational-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.nonzero-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.nonzero-complex-numbers
open import complex-numbers.multiplicative-inverses-nonzero-complex-numbers

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.cartesian-product-types
open import univalent-combinatorics.classical-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
open import GelfondSchneider.Sums
open import GelfondSchneider.Combinatorics.Siegel using (siegel-lemma)
open import GelfondSchneider.Gelfond.Liouville
  using (ev-zero-vector-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Liouville.Norms
open import GelfondSchneider.Gelfond.Parameters.Inequalities
open import GelfondSchneider.Gelfond.Siegel.Bound
```

</details>

## $A_0$ の上界

$U$ = `size-coordinate-system-ℂ S` とすると

$$
A_0(L,T,H) \le U^5 \cdot \bigl(2(L+1)U^3\bigr)^{T} \cdot U^{4LH}.
$$

**導出**（$\lVert v\rVert_1 = \sum_l \lvert v_l\rvert$，$\max_l\lvert v_l\rvert \le \lVert v\rVert_1$）：

1. $S_0 := \max_{j,l}\sum_m \lvert s_{jlm}\rvert \le U$ とすると $\lVert vw\rVert_1 \le S_0\lVert v\rVert_1\lVert w\rVert_1$．
   また $\lVert u\rVert_1, \lVert g_i\rVert_1, c_i \le U$，$U \ge 1$．
2. 冪：$\lVert v^n\rVert_1 \le \lVert u\rVert_1 (S_0\lVert v\rVert_1)^n$（$v^0 = u$，$v^{n+1} = v^n v$ の帰納法）．
3. $v_{ab} = ac_\beta u + bg_\beta$：$\lVert v_{ab}\rVert_1 \le LU^2 + LU \le 2(L+1)U^2$，よって $S_0\lVert v_{ab}\rVert_1 \le 2(L+1)U^3$．
4. $\lVert v_{ab}^t\rVert_1 \le U(2(L+1)U^3)^t$，$\lVert g_\alpha^{ah}\rVert_1 \le U \cdot U^{2ah}$，$\lVert g_\gamma^{bh}\rVert_1 \le U \cdot U^{2bh}$．
5. 二回の積で $S_0^2 \le U^2$ が掛かり，スカラー $c_\alpha^{(L-a)h}c_\gamma^{(L-b)h} \le U^{(2L-a-b)h}$．
   合わせて $\lVert w(t,h,a,b)\rVert_1 \le U^5 (2(L+1)U^3)^t U^{(2L+a+b)h} \le U^5(2(L+1)U^3)^t U^{4Lh}$．
6. $t < T$，$h < H$ で底が $1$ 以上なので，$U^5(2(L+1)U^3)^T U^{4LH}$ で抑えられる．範囲が空なら $A_0 = 0$．

計算の本体は `Gelfond.Siegel.Bound` にある．

```agda
opaque
  leq-bound-coefficient-auxiliary :
    (α β γ : ℂ lzero) (S : coordinate-system-ℂ 3 (triple-ℂ α β γ)) →
    (L T H : ℕ) →
    leq-ℕ
      ( max-coefficient-auxiliary S L T H)
      ( bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T H)
  leq-bound-coefficient-auxiliary α β γ S = leq-max-coefficient-auxiliary S
```

## 小さな補題

### Siegel の条件

$B \ge 1$，$n \ge 1$，$2m \le n$ なら $(B^2+1)^m < (B+1)^n$．

```agda
abstract
  le-succ-square-exp-two-ℕ :
    (B : ℕ) → 1 ≤-ℕ B → le-ℕ (succ-ℕ (B *ℕ B)) (exp-ℕ (succ-ℕ B) 2)
  le-succ-square-exp-two-ℕ (succ-ℕ b) H =
    concatenate-le-leq-ℕ
      { succ-ℕ (B *ℕ B)}
      { succ-ℕ B *ℕ succ-ℕ B}
      { exp-ℕ (succ-ℕ B) 2}
      ( le-leq-succ-ℕ (B *ℕ B) (B *ℕ succ-ℕ B +ℕ B)
        ( transitive-leq-ℕ
          ( B *ℕ B)
          ( B *ℕ succ-ℕ B)
          ( B *ℕ succ-ℕ B +ℕ b)
          ( leq-add-ℕ (B *ℕ succ-ℕ B) b)
          ( preserves-leq-right-mul-ℕ B B (succ-ℕ B) (succ-leq-ℕ B))))
      ( leq-eq-ℕ
        ( succ-ℕ B *ℕ succ-ℕ B)
        ( exp-ℕ (succ-ℕ B) 2)
        ( inv (square-exp-ℕ (succ-ℕ B))))
    where
    B : ℕ
    B = succ-ℕ b

  siegel-condition-auxiliary :
    (B m n : ℕ) → 1 ≤-ℕ B → 1 ≤-ℕ n → 2 *ℕ m ≤-ℕ n →
    le-ℕ (exp-ℕ (succ-ℕ (B *ℕ B)) m) (exp-ℕ (succ-ℕ B) n)
  siegel-condition-auxiliary (succ-ℕ b) zero-ℕ n H K L =
    concatenate-leq-le-ℕ
      { 1}
      { exp-ℕ 1 n}
      { exp-ℕ (succ-ℕ (succ-ℕ b)) n}
      ( leq-eq-ℕ 1 (exp-ℕ 1 n) (inv (annihilation-law-exp-ℕ n)))
      ( preserves-le-exp-base-ℕ n 1 (succ-ℕ (succ-ℕ b)) K star)
  siegel-condition-auxiliary B@(succ-ℕ _) (succ-ℕ m) n H K L =
    concatenate-le-leq-ℕ
      { exp-ℕ (succ-ℕ (B *ℕ B)) (succ-ℕ m)}
      { exp-ℕ (exp-ℕ (succ-ℕ B) 2) (succ-ℕ m)}
      { exp-ℕ (succ-ℕ B) n}
      ( preserves-le-exp-base-ℕ (succ-ℕ m)
        ( succ-ℕ (B *ℕ B))
        ( exp-ℕ (succ-ℕ B) 2)
        ( star)
        ( le-succ-square-exp-two-ℕ B H))
      ( concatenate-eq-leq-ℕ
        ( exp-ℕ (succ-ℕ B) n)
        ( inv (exp-mul-ℕ (succ-ℕ B) 2 (succ-ℕ m)))
        ( preserves-leq-exp-exponent-ℕ (succ-ℕ B) (2 *ℕ succ-ℕ m) n star L))
```

### $D \ne 0$ による消去

```agda
abstract
  is-zero-right-factor-mul-complex-ℕ :
    (D : ℕ) → 1 ≤-ℕ D → (z : ℂ lzero) →
    mul-ℂ (complex-ℕ D) z ＝ zero-ℂ → z ＝ zero-ℂ
  is-zero-right-factor-mul-complex-ℕ D H z p =
    ( inv (left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ z)) ∙
    ( ap (λ u → mul-ℂ u z) (inv (pr2 (pr2 I)))) ∙
    ( associative-mul-ℂ (pr1 I) (complex-ℕ D) z) ∙
    ( ap (mul-ℂ (pr1 I)) (p ∙ inv eq-zero-commutative-ring-ℂ₀)) ∙
    ( right-zero-law-mul-Commutative-Ring commutative-ring-ℂ₀ (pr1 I)) ∙
    ( eq-zero-commutative-ring-ℂ₀)
    where
    I : is-invertible-element-Commutative-Ring commutative-ring-ℂ₀ (complex-ℕ D)
    I =
      is-invertible-is-nonzero-ℂ
        ( complex-ℕ D)
        ( inl-disjunction
          ( is-nonzero-is-positive-ℝ
            ( is-positive-real-is-nonzero-ℕ (is-nonzero-leq-one-ℕ D H))))

  neq-one-zero-commutative-ring-ℂ₀ :
    one-Commutative-Ring commutative-ring-ℂ₀ ＝ zero-ℂ → empty
  neq-one-zero-commutative-ring-ℂ₀ p =
    neq-zero-one-ℝ (inv (ap re-ℂ (eq-one-commutative-ring-ℂ₀ ∙ p)))
```

## 座標系についての補題

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  where

  abstract
    leq-one-denominator-auxiliary :
      (L t h : ℕ) → 1 ≤-ℕ denominator-auxiliary S L t h
    leq-one-denominator-auxiliary L t h =
      preserves-leq-mul-ℕ 1 (exp-ℕ cβ t) 1 (exp-ℕ (cα *ℕ cγ) (L *ℕ h))
        ( leq-one-exp-ℕ cβ t
          ( is-positive-denominator-coordinate-system-ℂ S index-β-Fin-3))
        ( leq-one-exp-ℕ (cα *ℕ cγ) (L *ℕ h)
          ( preserves-leq-mul-ℕ 1 cα 1 cγ
            ( is-positive-denominator-coordinate-system-ℂ S index-α-Fin-3)
            ( is-positive-denominator-coordinate-system-ℂ S index-γ-Fin-3)))
      where
      cα cβ cγ : ℕ
      cα = denominator-α-coordinate-system-ℂ S
      cβ = denominator-β-coordinate-system-ℂ S
      cγ = denominator-γ-coordinate-system-ℂ S

    ev-is-zero-sup-norm-vector-coordinate-system-ℂ :
      (v : vector-coordinate-system-ℂ S) →
      sup-norm-vector-coordinate-system-ℂ S v ≤-ℕ 0 →
      ev-coordinate-system-ℂ S v ＝ zero-ℂ
    ev-is-zero-sup-norm-vector-coordinate-system-ℂ v H =
      ( ap
        ( ev-coordinate-system-ℂ S)
        ( eq-htpy
          ( λ l →
            eq-abs-ℤ (v l)
              ( is-zero-leq-zero-ℕ
                ( abs-ℤ (v l))
                ( transitive-leq-ℕ
                  ( abs-ℤ (v l))
                  ( sup-norm-vector-coordinate-system-ℂ S v)
                  ( 0)
                  ( H)
                  ( leq-coordinate-sup-norm-vector-coordinate-system-ℂ S v l)))))) ∙
      ( ev-zero-vector-coordinate-system-ℂ S)
```

### 項の座標の sup ノルムは $A_0$ 以下

```agda
  abstract
    leq-sup-norm-max-coefficient-auxiliary :
      (L T H : ℕ) (t : Fin T) (h : Fin H) (a b : Fin (succ-ℕ L)) →
      sup-norm-vector-coordinate-system-ℂ S
        ( coordinate-term-auxiliary S L (nat-Fin T t) (nat-Fin H h) a b) ≤-ℕ
      max-coefficient-auxiliary S L T H
    leq-sup-norm-max-coefficient-auxiliary L T H t h a b =
      transitive-leq-ℕ (f0 t h a b) (f3 t) (max-coefficient-auxiliary S L T H)
        ( leq-max-Fin-ℕ T f3 t)
        ( transitive-leq-ℕ (f0 t h a b) (f2 t h) (f3 t)
          ( leq-max-Fin-ℕ H (f2 t) h)
          ( transitive-leq-ℕ (f0 t h a b) (f1 t h a) (f2 t h)
            ( leq-max-Fin-ℕ (succ-ℕ L) (f1 t h) a)
            ( leq-max-Fin-ℕ (succ-ℕ L) (f0 t h a) b)))
      where
      f0 : Fin T → Fin H → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℕ
      f0 t h a b =
        sup-norm-vector-coordinate-system-ℂ S
          ( coordinate-term-auxiliary S L (nat-Fin T t) (nat-Fin H h) a b)
      f1 : Fin T → Fin H → Fin (succ-ℕ L) → ℕ
      f1 t h a = max-Fin-ℕ (succ-ℕ L) (f0 t h a)
      f2 : Fin T → Fin H → ℕ
      f2 t h = max-Fin-ℕ (succ-ℕ L) (f1 t h)
      f3 : Fin T → ℕ
      f3 t = max-Fin-ℕ H (f2 t)
```

### $A_0 \ge 1$

$w(0,0,a,b)$ の値は $D_{0,0} \cdot 1$ で，$D_{0,0} \ne 0$ なので $0$ でない．
よって $w(0,0,a,b)$ の成分の一つは $0$ でなく，$A_0 \ge 1$．

```agda
  abstract
    leq-one-max-coefficient-auxiliary :
      (L T H : ℕ) → 1 ≤-ℕ T → 1 ≤-ℕ H →
      1 ≤-ℕ max-coefficient-auxiliary S L T H
    leq-one-max-coefficient-auxiliary L (succ-ℕ T) (succ-ℕ H) _ _ =
      leq-one-is-nonzero-ℕ
        ( max-coefficient-auxiliary S L (succ-ℕ T) (succ-ℕ H))
        ( λ p →
          neq-one-zero-commutative-ring-ℂ₀
            ( ( inv eq-value) ∙
              ( is-zero-right-factor-mul-complex-ℕ
                ( denominator-auxiliary S L 0 0)
                ( leq-one-denominator-auxiliary L 0 0)
                ( value)
                ( ( inv (ev-coordinate-term-auxiliary S L 0 0 a0 a0)) ∙
                  ( ev-is-zero-sup-norm-vector-coordinate-system-ℂ w0
                    ( concatenate-leq-eq-ℕ
                      ( sup-norm-vector-coordinate-system-ℂ S w0)
                      ( leq-w0)
                      ( p)))))))
      where
      a0 : Fin (succ-ℕ L)
      a0 = zero-Fin L
      a' : ℕ
      a' = nat-Fin (succ-ℕ L) a0
      w0 : vector-coordinate-system-ℂ S
      w0 = coordinate-term-auxiliary S L 0 0 a0 a0
      leq-w0 :
        sup-norm-vector-coordinate-system-ℂ S w0 ≤-ℕ
        max-coefficient-auxiliary S L (succ-ℕ T) (succ-ℕ H)
      leq-w0 =
        tr
          ( λ t →
            sup-norm-vector-coordinate-system-ℂ S
              ( coordinate-term-auxiliary S L t 0 a0 a0) ≤-ℕ
            max-coefficient-auxiliary S L (succ-ℕ T) (succ-ℕ H))
          ( is-zero-nat-zero-Fin {T})
          ( tr
            ( λ h →
              sup-norm-vector-coordinate-system-ℂ S
                ( coordinate-term-auxiliary S L
                  ( nat-Fin (succ-ℕ T) (zero-Fin T))
                  ( h)
                  ( a0)
                  ( a0)) ≤-ℕ
              max-coefficient-auxiliary S L (succ-ℕ T) (succ-ℕ H))
            ( is-zero-nat-zero-Fin {H})
            ( leq-sup-norm-max-coefficient-auxiliary L (succ-ℕ T) (succ-ℕ H)
              ( zero-Fin T)
              ( zero-Fin H)
              ( a0)
              ( a0)))
      value : ℂ lzero
      value =
        mul-ℂ
          ( power-ℂ₀ 0 (node-auxiliary-ℂ L β a0 a0))
          ( mul-ℂ (power-ℂ₀ (a' *ℕ 0) α) (power-ℂ₀ (a' *ℕ 0) γ))
      eq-value : value ＝ one-Commutative-Ring commutative-ring-ℂ₀
      eq-value =
        ( ap
          ( mul-ℂ (power-ℂ₀ 0 (node-auxiliary-ℂ L β a0 a0)))
          ( ap-mul-ℂ
            ( ap (λ k → power-ℂ₀ k α) (right-zero-law-mul-ℕ a'))
            ( ap (λ k → power-ℂ₀ k γ) (right-zero-law-mul-ℕ a')))) ∙
        ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _) ∙
        ( left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ _)
```

## Siegel の補題の適用

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  (L T H : ℕ)
  where

  private
    d n' m : ℕ
    d = dim-coordinate-system-ℂ S
    n' = succ-ℕ L *ℕ succ-ℕ L
    m = d *ℕ (T *ℕ H)

    e-unk : (Fin (succ-ℕ L) × Fin (succ-ℕ L)) ≃ Fin n'
    e-unk = product-Fin (succ-ℕ L) (succ-ℕ L)

    e-th : (Fin T × Fin H) ≃ Fin (T *ℕ H)
    e-th = product-Fin T H

    e-eq : (Fin d × Fin (T *ℕ H)) ≃ Fin m
    e-eq = product-Fin d (T *ℕ H)

    decode : Fin m → Fin d × (Fin T × Fin H)
    decode i =
      ( pr1 (map-inv-equiv e-eq i) ,
        map-inv-equiv e-th (pr2 (map-inv-equiv e-eq i)))

    encode : Fin d × (Fin T × Fin H) → Fin m
    encode (l , th) = map-equiv e-eq (l , map-equiv e-th th)

    is-retraction-decode : (q : Fin d × (Fin T × Fin H)) → decode (encode q) ＝ q
    is-retraction-decode (l , th) =
      ( ap
        ( λ z → (pr1 z , map-inv-equiv e-th (pr2 z)))
        ( is-retraction-map-inv-equiv e-eq (l , map-equiv e-th th))) ∙
      ( ap (pair l) (is-retraction-map-inv-equiv e-th th))

    unk-a unk-b : Fin n' → Fin (succ-ℕ L)
    unk-a j = pr1 (map-inv-equiv e-unk j)
    unk-b j = pr2 (map-inv-equiv e-unk j)

    coef-q : Fin d × (Fin T × Fin H) → Fin n' → ℤ
    coef-q (l , (t , h)) j =
      coordinate-term-auxiliary S L (nat-Fin T t) (nat-Fin H h) (unk-a j) (unk-b j) l

    coef : Fin m → Fin n' → ℤ
    coef i = coef-q (decode i)

    A₀ : ℕ
    A₀ = max-coefficient-auxiliary S L T H

  abstract
    leq-coef : (i : Fin m) (j : Fin n') → abs-ℤ (coef i j) ≤-ℕ A₀
    leq-coef i j =
      transitive-leq-ℕ
        ( abs-ℤ (coef i j))
        ( sup-norm-vector-coordinate-system-ℂ S
          ( coordinate-term-auxiliary S L (nat-Fin T t) (nat-Fin H h)
            ( unk-a j)
            ( unk-b j)))
        ( A₀)
        ( leq-sup-norm-max-coefficient-auxiliary S L T H t h (unk-a j) (unk-b j))
        ( leq-coordinate-sup-norm-vector-coordinate-system-ℂ S
          ( coordinate-term-auxiliary S L (nat-Fin T t) (nat-Fin H h)
            ( unk-a j)
            ( unk-b j))
          ( pr1 (decode i)))
      where
      t : Fin T
      t = pr1 (pr2 (decode i))
      h : Fin H
      h = pr2 (pr2 (decode i))
```

### 座標が $0$ なら $F_t(h) = 0$

```agda
  module _
    (x : Fin n' → ℤ)
    (E :
      (i : Fin m) →
      sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
        ( λ j → mul-ℤ (coef i j) (x j)) ＝
      zero-ℤ)
    where

    coefficient-solution-siegel-auxiliary : coefficient-auxiliary L
    coefficient-solution-siegel-auxiliary a b = x (map-equiv e-unk (a , b))

    abstract
      vanishes-fin-solution-siegel-auxiliary :
        (t : Fin T) (h : Fin H) →
        auxiliary-value-ℂ L coefficient-solution-siegel-auxiliary α β γ
          ( nat-Fin T t)
          ( nat-Fin H h) ＝
        zero-ℂ
      vanishes-fin-solution-siegel-auxiliary t h =
        is-zero-right-factor-mul-complex-ℕ
          ( denominator-auxiliary S L tv hv)
          ( leq-one-denominator-auxiliary S L tv hv)
          ( auxiliary-value-ℂ L p α β γ tv hv)
          ( inv eq-ev-W ∙ eq-zero-W)
        where
        p : coefficient-auxiliary L
        p = coefficient-solution-siegel-auxiliary
        tv hv : ℕ
        tv = nat-Fin T t
        hv = nat-Fin H h
        w : Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-system-ℂ S
        w = coordinate-term-auxiliary S L tv hv
        W : vector-coordinate-system-ℂ S
        W l =
          sum-ℤ n' (λ j → mul-ℤ (coef-q (l , (t , h)) j) (x j))
        eq-zero-W : ev-coordinate-system-ℂ S W ＝ zero-ℂ
        eq-zero-W =
          ( ap
            ( ev-coordinate-system-ℂ S)
            ( eq-htpy
              ( λ l →
                tr
                  ( λ q →
                    sum-ℤ n' (λ j → mul-ℤ (coef-q q j) (x j)) ＝ zero-ℤ)
                  ( is-retraction-decode (l , (t , h)))
                  ( E (encode (l , (t , h))))))) ∙
          ( ev-zero-vector-coordinate-system-ℂ S)
        term' : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
        term' a b =
          mul-ℂ
            ( power-ℂ₀ tv (node-auxiliary-ℂ L β a b))
            ( mul-ℂ
              ( power-ℂ₀ (nat-Fin (succ-ℕ L) a *ℕ hv) α)
              ( power-ℂ₀ (nat-Fin (succ-ℕ L) b *ℕ hv) γ))
        cD : ℂ lzero
        cD = complex-ℕ (denominator-auxiliary S L tv hv)
        eq-ev-W :
          ev-coordinate-system-ℂ S W ＝
          mul-ℂ cD (auxiliary-value-ℂ L p α β γ tv hv)
        eq-ev-W =
          ( ap
            ( ev-coordinate-system-ℂ S)
            ( eq-htpy
              ( λ l →
                htpy-sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
                  ( λ j → commutative-mul-ℤ (coef-q (l , (t , h)) j) (x j))))) ∙
          ( ev-linear-combination-vector-coordinate-system-ℂ S n' x
            ( λ j → w (unk-a j) (unk-b j))) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀ n'
            ( λ j →
              ap
                ( λ z →
                  mul-ℂ
                    ( complex-ℤ z)
                    ( ev-coordinate-system-ℂ S (w (unk-a j) (unk-b j))))
                ( inv (ap x (is-section-map-inv-equiv e-unk j))))) ∙
          ( fubini-sum-fin-sequence-type-Commutative-Ring' commutative-ring-ℂ₀
            ( succ-ℕ L)
            ( succ-ℕ L)
            ( λ a b →
              mul-ℂ (complex-ℤ (p a b)) (ev-coordinate-system-ℂ S (w a b)))) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ L)
            ( λ a →
              ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
                ( succ-ℕ L)
                ( λ b →
                  ( ap
                    ( mul-ℂ (complex-ℤ (p a b)))
                    ( ev-coordinate-term-auxiliary S L tv hv a b)) ∙
                  ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
                    ( complex-ℤ (p a b))
                    ( cD)
                    ( term' a b)))) ∙
              ( inv
                ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
                  ( commutative-ring-ℂ₀)
                  ( succ-ℕ L)
                  ( cD)
                  ( λ b → term-auxiliary-ℂ L p α β γ tv hv a b))))) ∙
          ( inv
            ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( succ-ℕ L)
              ( cD)
              ( λ a →
                sum-ℂ₀ (succ-ℕ L) (λ b → term-auxiliary-ℂ L p α β γ tv hv a b))))

      vanishes-solution-siegel-auxiliary :
        vanishes-range-auxiliary-ℂ L coefficient-solution-siegel-auxiliary α β γ T H
      vanishes-solution-siegel-auxiliary t h Ht Hh =
        ( inv
          ( ap-binary
            ( auxiliary-value-ℂ L coefficient-solution-siegel-auxiliary α β γ)
            ( ap pr1 (is-retraction-classical-standard-Fin {T} (t , Ht)))
            ( ap pr1 (is-retraction-classical-standard-Fin {H} (h , Hh))))) ∙
        ( vanishes-fin-solution-siegel-auxiliary
          ( standard-classical-Fin T (t , Ht))
          ( standard-classical-Fin H (h , Hh)))
```

### Siegel の補題による係数

```agda
  opaque
    siegel-auxiliary-coordinate-system-ℂ :
      1 ≤-ℕ T → 1 ≤-ℕ H →
      2 *ℕ (d *ℕ (T *ℕ H)) ≤-ℕ number-of-unknowns-auxiliary L →
      Σ ( coefficient-auxiliary L)
        ( λ p →
          ( Σ ( Fin (succ-ℕ L))
              ( λ a → Σ (Fin (succ-ℕ L)) (λ b → is-nonzero-ℤ (p a b)))) ×
          ( ( (a b : Fin (succ-ℕ L)) →
              abs-ℤ (p a b) ≤-ℕ number-of-unknowns-auxiliary L *ℕ A₀) ×
            ( vanishes-range-auxiliary-ℂ L p α β γ T H)))
    siegel-auxiliary-coordinate-system-ℂ HT HH Hm =
      ( coefficient-solution-siegel-auxiliary x E ,
        ( ( pr1 (map-inv-equiv e-unk j0) ,
            pr2 (map-inv-equiv e-unk j0) ,
            tr is-nonzero-ℤ (inv (ap x (is-section-map-inv-equiv e-unk j0))) nz) ,
          ( ( λ a b → bound-x (map-equiv e-unk (a , b))) ,
            ( vanishes-solution-siegel-auxiliary x E))))
      where
      n B : ℕ
      n = number-of-unknowns-auxiliary L
      B = n *ℕ A₀
      leq-one-n : 1 ≤-ℕ n
      leq-one-n = leq-one-exp-ℕ (succ-ℕ L) 2 star
      leq-one-B : 1 ≤-ℕ B
      leq-one-B =
        preserves-leq-mul-ℕ 1 n 1 A₀ leq-one-n
          ( leq-one-max-coefficient-auxiliary S L T H HT HH)
      condition :
        le-ℕ
          ( exp-ℕ (succ-ℕ (n' *ℕ A₀ *ℕ B)) m)
          ( exp-ℕ (succ-ℕ B) n')
      condition =
        tr
          ( λ N → le-ℕ (exp-ℕ (succ-ℕ (N *ℕ A₀ *ℕ B)) m) (exp-ℕ (succ-ℕ B) N))
          ( square-exp-ℕ (succ-ℕ L))
          ( siegel-condition-auxiliary B m n leq-one-B leq-one-n Hm)
      solution :
        Σ ( Fin n' → ℤ)
          ( λ x →
            ( Σ (Fin n') (λ j → is-nonzero-ℤ (x j))) ×
            ( ((j : Fin n') → abs-ℤ (x j) ≤-ℕ B) ×
              ( (i : Fin m) →
                sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
                  ( λ j → mul-ℤ (coef i j) (x j)) ＝
                zero-ℤ)))
      solution =
        siegel-lemma m n' A₀ B coef leq-coef condition
      x : Fin n' → ℤ
      x = pr1 solution
      j0 : Fin n'
      j0 = pr1 (pr1 (pr2 solution))
      nz : is-nonzero-ℤ (x j0)
      nz = pr2 (pr1 (pr2 solution))
      bound-x : (j : Fin n') → abs-ℤ (x j) ≤-ℕ B
      bound-x = pr1 (pr2 (pr2 solution))
      E :
        (i : Fin m) →
        sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
          ( λ j → mul-ℤ (coef i j) (x j)) ＝
        zero-ℤ
      E = pr2 (pr2 (pr2 solution))

```

## Siegel の補題の適用

$1 \le T$，$1 \le H$，$2dTH \le (L+1)^2$ なら，$p \ne 0$，$\lvert p\rvert \le (L+1)^2 A_0(L,T,H)$ で，
$t < T$，$h < H$ のすべてで $F_t(h) = 0$ となるものがある．

未知数は $p(a,b)$（$n = (L+1)^2$ 個），方程式は各 $(t, h, m)$ について $\sum_{a,b} p(a,b)\,w(t,h,a,b)_m = 0$
（$m_0 = dTH$ 個，係数は $A_0$ 以下）．$B = nA_0$ とすると，Siegel の条件 $(nA_0B+1)^{m_0} < (B+1)^n$ は
$(B^2+1)^{m_0} < (B+1)^{2m_0} \le (B+1)^n$ から出る（$B \ge 1$，$m_0 \ge 1$ が要る）．
座標が全部 $0$ なら $D_{t,h}F_t(h) = \mathrm{ev}(\sum p\,w) = 0$，$D_{t,h} \ge 1$ なので $F_t(h) = 0$．

$1 \le T$，$1 \le H$ を仮定に入れている．
$T = 0$ または $H = 0$ だと $A_0 = 0$（空の範囲の最大値）になり，$p \ne 0$ と $\lvert p \rvert \le nA_0 = 0$ が両立しない．
$T, H \ge 1$ なら $w(0,0,0,0) = u\,u\,u$ の値が $1$ なので $A_0 \ge 1$，$d \ge 1$ となり，主張は正しい．

```agda
opaque
  siegel-auxiliary-ℂ :
    (α β γ : ℂ lzero) (S : coordinate-system-ℂ 3 (triple-ℂ α β γ)) →
    (L T H : ℕ) → leq-ℕ 1 T → leq-ℕ 1 H →
    leq-ℕ
      ( 2 *ℕ (dim-coordinate-system-ℂ S *ℕ (T *ℕ H)))
      ( number-of-unknowns-auxiliary L) →
    Σ ( coefficient-auxiliary L)
      ( λ p →
        ( Σ ( Fin (succ-ℕ L))
            ( λ a → Σ (Fin (succ-ℕ L)) (λ b → is-nonzero-ℤ (p a b)))) ×
        ( ( (a b : Fin (succ-ℕ L)) →
            leq-ℕ
              ( abs-ℤ (p a b))
              ( number-of-unknowns-auxiliary L *ℕ
                max-coefficient-auxiliary S L T H)) ×
          ( vanishes-range-auxiliary-ℂ L p α β γ T H)))
  siegel-auxiliary-ℂ α β γ S L T H =
    siegel-auxiliary-coordinate-system-ℂ S L T H
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers 52 (1979),
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf,
  Lemma 1.2.1 pp. 1.6–1.7，p. 1.8 **（未確認）**
  — Siegel の補題を，座標の整数方程式 $m = d\cdot T\cdot H$ 個・未知数 $n = (L+1)^2$ 個に適用する形（`siegel-auxiliary-ℂ`）．
- $A_0$ の上界の導出（`leq-bound-coefficient-auxiliary`，`Gelfond/Siegel/Bound`）は自前の計算．
- Siegel の条件 $(B^2+1)^m < (B+1)^n$（$n \ge 2m$），$A_0 \ge 1$，$D \ne 0$ による消去は自前の構成．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `univalent-combinatorics/cartesian-product-types`（`product-Fin`），
  `univalent-combinatorics/classical-finite-types`（`standard-classical-Fin`，`is-retraction-classical-standard-Fin`），
  `complex-numbers/multiplicative-inverses-nonzero-complex-numbers`（`is-invertible-is-nonzero-ℂ`），
  `real-numbers/positive-real-numbers`（`is-positive-real-is-nonzero-ℕ`）．
