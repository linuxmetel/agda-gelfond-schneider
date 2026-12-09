# $A_0$ の上界

`leq-bound-coefficient-auxiliary`（`Gelfond.Siegel`）の証明の本体．
導出は `Gelfond.Siegel` の `leq-bound-coefficient-auxiliary` の前に書いたものに従う：

1. $\lVert v_{ab}\rVert_1 \le 2(L+1)U^2$，よって $U\lVert v_{ab}\rVert_1 \le K := 2(L+1)U^3$
   （`leq-node-coordinate-term-auxiliary`）．
2. $\lVert w(t,h,a,b)\rVert_1 \le U^5 \cdot K^t \cdot U^{4Lh}$（`leq-l1-norm-coordinate-term-auxiliary`）．
   積の評価 $\lVert vw\rVert_1 \le U\lVert v\rVert_1\lVert w\rVert_1$ と冪の評価
   $\lVert v^n\rVert_1 \le U(U\lVert v\rVert_1)^n$（`Gelfond/CoordinateArithmetic`）を使い，
   $c_\alpha^{(L-a)h} \le U^{(L-a)h}$ と $U^{ah}$ をまとめて $U^{Lh}$ にする．
3. $t \le T$，$h \le H$ で単調に評価し，最大値の評価に持ち上げる．

```agda
module GelfondSchneider.Gelfond.Siegel.Bound where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import complex-numbers.complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
open import GelfondSchneider.Gelfond.Liouville.Norms
open import GelfondSchneider.Gelfond.Parameters.Inequalities
```

</details>

## 自然数の並べ替え

```agda
abstract
  exp-five-ℕ : (u : ℕ) → exp-ℕ u 5 ＝ u *ℕ ((u *ℕ (u *ℕ u)) *ℕ u)
  exp-five-ℕ u =
    ( ap
      ( λ z → (((z *ℕ u) *ℕ u) *ℕ u) *ℕ u)
      ( left-unit-law-mul-ℕ u)) ∙
    ( ap (λ z → (z *ℕ u) *ℕ u) (associative-mul-ℕ u u u)) ∙
    ( commutative-mul-ℕ ((u *ℕ (u *ℕ u)) *ℕ u) u)

  exp-four-ℕ : (w : ℕ) → exp-ℕ w 4 ＝ (w *ℕ w) *ℕ (w *ℕ w)
  exp-four-ℕ w =
    ( ap (λ z → ((z *ℕ w) *ℕ w) *ℕ w) (left-unit-law-mul-ℕ w)) ∙
    ( associative-mul-ℕ (w *ℕ w) w w)

  rearrange-bound-coefficient-auxiliary :
    (ua ub u k va vb : ℕ) →
    (ua *ℕ ub) *ℕ
    ( u *ℕ
      ( ( u *ℕ ((u *ℕ k) *ℕ (u *ℕ (va *ℕ va)))) *ℕ
        ( u *ℕ (vb *ℕ vb)))) ＝
    exp-ℕ u 5 *ℕ (k *ℕ (((ua *ℕ va) *ℕ (ub *ℕ vb)) *ℕ (va *ℕ vb)))
  rearrange-bound-coefficient-auxiliary ua ub u k va vb =
    ( ap
      ( (ua *ℕ ub) *ℕ_)
      ( ( ap
          ( λ z → u *ℕ ((u *ℕ z) *ℕ (u *ℕ Q)))
          ( interchange-law-mul-mul-ℕ u k u P)) ∙
        ( ap
          ( λ z → u *ℕ (z *ℕ (u *ℕ Q)))
          ( inv (associative-mul-ℕ u (u *ℕ u) (k *ℕ P)))) ∙
        ( ap
          ( u *ℕ_)
          ( interchange-law-mul-mul-ℕ (u *ℕ (u *ℕ u)) (k *ℕ P) u Q)) ∙
        ( inv
          ( associative-mul-ℕ u ((u *ℕ (u *ℕ u)) *ℕ u) ((k *ℕ P) *ℕ Q))))) ∙
    ( left-swap-mul-ℕ (ua *ℕ ub) U5 ((k *ℕ P) *ℕ Q)) ∙
    ( ap
      ( U5 *ℕ_)
      ( ( ap ((ua *ℕ ub) *ℕ_) (associative-mul-ℕ k P Q)) ∙
        ( left-swap-mul-ℕ (ua *ℕ ub) k (P *ℕ Q)) ∙
        ( ap
          ( k *ℕ_)
          ( ( ap ((ua *ℕ ub) *ℕ_) (interchange-law-mul-mul-ℕ va va vb vb)) ∙
            ( inv (associative-mul-ℕ (ua *ℕ ub) (va *ℕ vb) (va *ℕ vb))) ∙
            ( ap
              ( _*ℕ (va *ℕ vb))
              ( interchange-law-mul-mul-ℕ ua ub va vb)))))) ∙
    ( ap (_*ℕ _) (inv (exp-five-ℕ u)))
    where
    P Q U5 : ℕ
    P = va *ℕ va
    Q = vb *ℕ vb
    U5 = u *ℕ ((u *ℕ (u *ℕ u)) *ℕ u)
```

## 評価

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  where

  size-node-coordinate-term-auxiliary : ℕ → ℕ
  size-node-coordinate-term-auxiliary L =
    2 *ℕ (succ-ℕ L *ℕ exp-ℕ (size-coordinate-system-ℂ S) 3)

  abstract
    leq-one-size-node-coordinate-term-auxiliary :
      (L : ℕ) → 1 ≤-ℕ size-node-coordinate-term-auxiliary L
    leq-one-size-node-coordinate-term-auxiliary L =
      preserves-leq-mul-ℕ 1 2 1 (succ-ℕ L *ℕ exp-ℕ U 3) star
        ( preserves-leq-mul-ℕ 1 (succ-ℕ L) 1 (exp-ℕ U 3) star
          ( leq-one-exp-ℕ U 3 star))
      where
      U : ℕ
      U = size-coordinate-system-ℂ S

    leq-node-coordinate-term-auxiliary :
      (L : ℕ) (a b : Fin (succ-ℕ L)) →
      size-coordinate-system-ℂ S *ℕ
      l1-norm-vector-coordinate-system-ℂ S (coordinate-node-auxiliary S L a b) ≤-ℕ
      size-node-coordinate-term-auxiliary L
    leq-node-coordinate-term-auxiliary L a b =
      concatenate-leq-eq-ℕ
        ( U *ℕ l1-norm-vector-coordinate-system-ℂ S V)
        ( preserves-leq-right-mul-ℕ U
          ( l1-norm-vector-coordinate-system-ℂ S V)
          ( Y +ℕ Y)
          ( transitive-leq-ℕ
            ( l1-norm-vector-coordinate-system-ℂ S V)
            ( l1-norm-vector-coordinate-system-ℂ S V1 +ℕ
              l1-norm-vector-coordinate-system-ℂ S V2)
            ( Y +ℕ Y)
            ( preserves-leq-add-ℕ
              { l1-norm-vector-coordinate-system-ℂ S V1}
              { Y}
              { l1-norm-vector-coordinate-system-ℂ S V2}
              { Y}
              ( concatenate-eq-leq-ℕ Y
                ( ( l1-norm-scalar-mul-vector-coordinate-system-ℂ S
                    ( int-ℕ (a' *ℕ cβ))
                    ( unit-coordinate-system-ℂ S)) ∙
                  ( ap (_*ℕ ‖u‖) (abs-int-ℕ (a' *ℕ cβ))))
                ( preserves-leq-mul-ℕ (a' *ℕ cβ) (succ-ℕ L *ℕ U) ‖u‖ U
                  ( preserves-leq-mul-ℕ a' (succ-ℕ L) cβ U
                    ( leq-a')
                    ( leq-denominator-size-coordinate-system-ℂ S index-β-Fin-3))
                  ( leq-l1-norm-unit-size-coordinate-system-ℂ S)))
              ( concatenate-eq-leq-ℕ Y
                ( ( l1-norm-scalar-mul-vector-coordinate-system-ℂ S
                    ( int-ℕ b')
                    ( numerator-coordinate-system-ℂ S index-β-Fin-3)) ∙
                  ( ap (_*ℕ ‖gβ‖) (abs-int-ℕ b')))
                ( preserves-leq-mul-ℕ b' (succ-ℕ L *ℕ U) ‖gβ‖ U
                  ( transitive-leq-ℕ b' (succ-ℕ L) (succ-ℕ L *ℕ U)
                    ( leq-mul-ℕ (size-ABCD-coordinate-system-ℂ S) (succ-ℕ L))
                    ( leq-b'))
                  ( leq-l1-norm-numerator-size-coordinate-system-ℂ S
                    ( index-β-Fin-3)))))
            ( leq-l1-norm-add-vector-coordinate-system-ℂ S V1 V2)))
        ( ( ap (U *ℕ_) (inv (left-two-law-mul-ℕ Y))) ∙
          ( left-swap-mul-ℕ U 2 Y) ∙
          ( ap
            ( 2 *ℕ_)
            ( ( commutative-mul-ℕ U Y) ∙
              ( ap (_*ℕ U) (associative-mul-ℕ (succ-ℕ L) U U)) ∙
              ( associative-mul-ℕ (succ-ℕ L) (U *ℕ U) U) ∙
              ( ap
                ( succ-ℕ L *ℕ_)
                ( ap (λ z → (z *ℕ U) *ℕ U) (inv (left-unit-law-mul-ℕ U)))))))
      where
      U cβ a' b' ‖u‖ ‖gβ‖ Y : ℕ
      U = size-coordinate-system-ℂ S
      cβ = denominator-β-coordinate-system-ℂ S
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      ‖u‖ = l1-norm-vector-coordinate-system-ℂ S (unit-coordinate-system-ℂ S)
      ‖gβ‖ =
        l1-norm-vector-coordinate-system-ℂ S
          ( numerator-coordinate-system-ℂ S index-β-Fin-3)
      Y = (succ-ℕ L *ℕ U) *ℕ U
      V V1 V2 : vector-coordinate-system-ℂ S
      V = coordinate-node-auxiliary S L a b
      V1 =
        scalar-mul-vector-coordinate-system-ℂ S
          ( int-ℕ (a' *ℕ cβ))
          ( unit-coordinate-system-ℂ S)
      V2 =
        scalar-mul-vector-coordinate-system-ℂ S
          ( int-ℕ b')
          ( numerator-coordinate-system-ℂ S index-β-Fin-3)
      leq-a' : a' ≤-ℕ succ-ℕ L
      leq-a' =
        leq-le-ℕ a' (succ-ℕ L) (strict-upper-bound-nat-Fin (succ-ℕ L) a)
      leq-b' : b' ≤-ℕ succ-ℕ L
      leq-b' =
        leq-le-ℕ b' (succ-ℕ L) (strict-upper-bound-nat-Fin (succ-ℕ L) b)
```

### 生成元の冪

$\lVert g_i^n\rVert_1 \le U(U \cdot U)^n = U \cdot (U^n U^n)$．

```agda
  abstract
    leq-l1-norm-power-numerator-coordinate-term-auxiliary :
      (n : ℕ) (i : Fin 3) →
      l1-norm-vector-coordinate-system-ℂ S
        ( power-vector-coordinate-system-ℂ S n
          ( numerator-coordinate-system-ℂ S i)) ≤-ℕ
      size-coordinate-system-ℂ S *ℕ
      ( exp-ℕ (size-coordinate-system-ℂ S) n *ℕ
        exp-ℕ (size-coordinate-system-ℂ S) n)
    leq-l1-norm-power-numerator-coordinate-term-auxiliary n i =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ S
          ( power-vector-coordinate-system-ℂ S n g))
        ( U *ℕ exp-ℕ (U *ℕ l1-norm-vector-coordinate-system-ℂ S g) n)
        ( U *ℕ (exp-ℕ U n *ℕ exp-ℕ U n))
        ( concatenate-leq-eq-ℕ
          ( U *ℕ exp-ℕ (U *ℕ l1-norm-vector-coordinate-system-ℂ S g) n)
          ( preserves-leq-right-mul-ℕ U
            ( exp-ℕ (U *ℕ l1-norm-vector-coordinate-system-ℂ S g) n)
            ( exp-ℕ (U *ℕ U) n)
            ( preserves-leq-exp-base-ℕ n
              ( U *ℕ l1-norm-vector-coordinate-system-ℂ S g)
              ( U *ℕ U)
              ( preserves-leq-right-mul-ℕ U
                ( l1-norm-vector-coordinate-system-ℂ S g)
                ( U)
                ( leq-l1-norm-numerator-size-coordinate-system-ℂ S i))))
          ( ap (U *ℕ_) (right-distributive-exp-mul-ℕ U U n)))
        ( leq-l1-norm-power-vector-coordinate-system-ℂ S n g)
      where
      U : ℕ
      U = size-coordinate-system-ℂ S
      g : vector-coordinate-system-ℂ S
      g = numerator-coordinate-system-ℂ S i
```

### 項の座標の ℓ¹ ノルム

```agda
  abstract
    leq-l1-norm-coordinate-term-auxiliary :
      (L t h : ℕ) (a b : Fin (succ-ℕ L)) →
      l1-norm-vector-coordinate-system-ℂ S
        ( coordinate-term-auxiliary S L t h a b) ≤-ℕ
      exp-ℕ (size-coordinate-system-ℂ S) 5 *ℕ
      ( exp-ℕ (size-node-coordinate-term-auxiliary L) t *ℕ
        exp-ℕ (size-coordinate-system-ℂ S) (4 *ℕ (L *ℕ h)))
    leq-l1-norm-coordinate-term-auxiliary L t h a b =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-system-ℂ S
          ( coordinate-term-auxiliary S L t h a b))
        ( exp-ℕ U 5 *ℕ (Kt *ℕ ((W *ℕ W) *ℕ (Va *ℕ Vb))))
        ( exp-ℕ U 5 *ℕ (Kt *ℕ exp-ℕ U (4 *ℕ (L *ℕ h))))
        ( concatenate-leq-eq-ℕ
          ( exp-ℕ U 5 *ℕ (Kt *ℕ ((W *ℕ W) *ℕ (Va *ℕ Vb))))
          ( preserves-leq-right-mul-ℕ (exp-ℕ U 5)
            ( Kt *ℕ ((W *ℕ W) *ℕ (Va *ℕ Vb)))
            ( Kt *ℕ ((W *ℕ W) *ℕ (W *ℕ W)))
            ( preserves-leq-right-mul-ℕ Kt
              ( (W *ℕ W) *ℕ (Va *ℕ Vb))
              ( (W *ℕ W) *ℕ (W *ℕ W))
              ( preserves-leq-right-mul-ℕ (W *ℕ W) (Va *ℕ Vb) (W *ℕ W)
                ( preserves-leq-mul-ℕ Va W Vb W leq-Va leq-Vb))))
          ( ap
            ( λ z → exp-ℕ U 5 *ℕ (Kt *ℕ z))
            ( ( inv (exp-four-ℕ W)) ∙
              ( inv (exp-mul-ℕ U (L *ℕ h) 4)) ∙
              ( ap (exp-ℕ U) (commutative-mul-ℕ (L *ℕ h) 4)))))
        ( concatenate-leq-eq-ℕ
          ( l1-norm-vector-coordinate-system-ℂ S
            ( coordinate-term-auxiliary S L t h a b))
          ( concatenate-eq-leq-ℕ
            ( (Ua *ℕ Ub) *ℕ Mb)
            ( ( l1-norm-scalar-mul-vector-coordinate-system-ℂ S (int-ℕ E) M) ∙
              ( ap (_*ℕ ‖M‖) (abs-int-ℕ E)))
            ( preserves-leq-mul-ℕ E (Ua *ℕ Ub) ‖M‖ Mb
              ( preserves-leq-mul-ℕ
                ( exp-ℕ cα (dist-ℕ L a' *ℕ h))
                ( Ua)
                ( exp-ℕ cγ (dist-ℕ L b' *ℕ h))
                ( Ub)
                ( preserves-leq-exp-base-ℕ (dist-ℕ L a' *ℕ h) cα U
                  ( leq-denominator-size-coordinate-system-ℂ S index-α-Fin-3))
                ( preserves-leq-exp-base-ℕ (dist-ℕ L b' *ℕ h) cγ U
                  ( leq-denominator-size-coordinate-system-ℂ S index-γ-Fin-3)))
              ( leq-M)))
          ( ( rearrange-bound-coefficient-auxiliary Ua Ub U Kt Va Vb) ∙
            ( ap
              ( λ z → exp-ℕ U 5 *ℕ (Kt *ℕ (z *ℕ (Va *ℕ Vb))))
              ( ap-mul-ℕ
                ( eq-Ua-Va a' (leq-a-L a))
                ( eq-Ua-Va b' (leq-a-L b))))))
      where
      U K cα cγ a' b' Kt W Ua Ub Va Vb E : ℕ
      U = size-coordinate-system-ℂ S
      K = size-node-coordinate-term-auxiliary L
      cα = denominator-α-coordinate-system-ℂ S
      cγ = denominator-γ-coordinate-system-ℂ S
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      Kt = exp-ℕ K t
      X : ℕ
      X =
        U *ℕ
        l1-norm-vector-coordinate-system-ℂ S (coordinate-node-auxiliary S L a b)
      W = exp-ℕ U (L *ℕ h)
      Ua = exp-ℕ U (dist-ℕ L a' *ℕ h)
      Ub = exp-ℕ U (dist-ℕ L b' *ℕ h)
      Va = exp-ℕ U (a' *ℕ h)
      Vb = exp-ℕ U (b' *ℕ h)
      E = exp-ℕ cα (dist-ℕ L a' *ℕ h) *ℕ exp-ℕ cγ (dist-ℕ L b' *ℕ h)
      P GA GG M : vector-coordinate-system-ℂ S
      P =
        power-vector-coordinate-system-ℂ S t (coordinate-node-auxiliary S L a b)
      GA =
        power-vector-coordinate-system-ℂ S (a' *ℕ h)
          ( numerator-coordinate-system-ℂ S index-α-Fin-3)
      GG =
        power-vector-coordinate-system-ℂ S (b' *ℕ h)
          ( numerator-coordinate-system-ℂ S index-γ-Fin-3)
      M =
        mul-vector-coordinate-system-ℂ S (mul-vector-coordinate-system-ℂ S P GA) GG
      ‖M‖ ‖P‖ ‖GA‖ ‖GG‖ ‖PGA‖ Mb : ℕ
      ‖M‖ = l1-norm-vector-coordinate-system-ℂ S M
      ‖P‖ = l1-norm-vector-coordinate-system-ℂ S P
      ‖GA‖ = l1-norm-vector-coordinate-system-ℂ S GA
      ‖GG‖ = l1-norm-vector-coordinate-system-ℂ S GG
      ‖PGA‖ =
        l1-norm-vector-coordinate-system-ℂ S
          ( mul-vector-coordinate-system-ℂ S P GA)
      Mb =
        U *ℕ
        ( ( U *ℕ ((U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va)))) *ℕ
          ( U *ℕ (Vb *ℕ Vb)))
      leq-a-L : (x : Fin (succ-ℕ L)) → nat-Fin (succ-ℕ L) x ≤-ℕ L
      leq-a-L = upper-bound-nat-Fin L
      eq-Ua-Va :
        (x : ℕ) → x ≤-ℕ L →
        exp-ℕ U (dist-ℕ L x *ℕ h) *ℕ exp-ℕ U (x *ℕ h) ＝ W
      eq-Ua-Va x H =
        ( inv (left-distributive-exp-add-ℕ U (dist-ℕ L x *ℕ h) (x *ℕ h))) ∙
        ( ap (exp-ℕ U) (split-exponent-coordinate-term-auxiliary L x h H))
      leq-Va : Va ≤-ℕ W
      leq-Va =
        preserves-leq-exp-exponent-ℕ U (a' *ℕ h) (L *ℕ h) star
          ( preserves-leq-left-mul-ℕ h a' L (leq-a-L a))
      leq-Vb : Vb ≤-ℕ W
      leq-Vb =
        preserves-leq-exp-exponent-ℕ U (b' *ℕ h) (L *ℕ h) star
          ( preserves-leq-left-mul-ℕ h b' L (leq-a-L b))
      leq-P : ‖P‖ ≤-ℕ U *ℕ Kt
      leq-P =
        transitive-leq-ℕ ‖P‖
          ( U *ℕ exp-ℕ X t)
          ( U *ℕ Kt)
          ( preserves-leq-right-mul-ℕ U (exp-ℕ X t) Kt
            ( preserves-leq-exp-base-ℕ t X K
              ( leq-node-coordinate-term-auxiliary L a b)))
          ( leq-l1-norm-power-vector-coordinate-system-ℂ S t
            ( coordinate-node-auxiliary S L a b))
      leq-PGA : ‖PGA‖ ≤-ℕ U *ℕ ((U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va)))
      leq-PGA =
        transitive-leq-ℕ ‖PGA‖
          ( U *ℕ (‖P‖ *ℕ ‖GA‖))
          ( U *ℕ ((U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va))))
          ( preserves-leq-right-mul-ℕ U
            ( ‖P‖ *ℕ ‖GA‖)
            ( (U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va)))
            ( preserves-leq-mul-ℕ ‖P‖ (U *ℕ Kt) ‖GA‖ (U *ℕ (Va *ℕ Va))
              ( leq-P)
              ( leq-l1-norm-power-numerator-coordinate-term-auxiliary
                ( a' *ℕ h)
                ( index-α-Fin-3))))
          ( leq-l1-norm-mul-vector-coordinate-system-ℂ S P GA)
      leq-M : ‖M‖ ≤-ℕ Mb
      leq-M =
        transitive-leq-ℕ ‖M‖
          ( U *ℕ (‖PGA‖ *ℕ ‖GG‖))
          ( Mb)
          ( preserves-leq-right-mul-ℕ U
            ( ‖PGA‖ *ℕ ‖GG‖)
            ( ( U *ℕ ((U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va)))) *ℕ
              ( U *ℕ (Vb *ℕ Vb)))
            ( preserves-leq-mul-ℕ ‖PGA‖
              ( U *ℕ ((U *ℕ Kt) *ℕ (U *ℕ (Va *ℕ Va))))
              ( ‖GG‖)
              ( U *ℕ (Vb *ℕ Vb))
              ( leq-PGA)
              ( leq-l1-norm-power-numerator-coordinate-term-auxiliary
                ( b' *ℕ h)
                ( index-γ-Fin-3))))
          ( leq-l1-norm-mul-vector-coordinate-system-ℂ S
            ( mul-vector-coordinate-system-ℂ S P GA)
            ( GG))
```

### $A_0$ の上界

```agda
  abstract
    leq-sup-norm-coordinate-term-auxiliary :
      (L T H t h : ℕ) → t ≤-ℕ T → h ≤-ℕ H → (a b : Fin (succ-ℕ L)) →
      sup-norm-vector-coordinate-system-ℂ S
        ( coordinate-term-auxiliary S L t h a b) ≤-ℕ
      bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T H
    leq-sup-norm-coordinate-term-auxiliary L T H t h Ht Hh a b =
      transitive-leq-ℕ
        ( sup-norm-vector-coordinate-system-ℂ S w)
        ( l1-norm-vector-coordinate-system-ℂ S w)
        ( bound-coefficient-auxiliary U L T H)
        ( transitive-leq-ℕ
          ( l1-norm-vector-coordinate-system-ℂ S w)
          ( exp-ℕ U 5 *ℕ (exp-ℕ K t *ℕ exp-ℕ U (4 *ℕ (L *ℕ h))))
          ( bound-coefficient-auxiliary U L T H)
          ( preserves-leq-right-mul-ℕ (exp-ℕ U 5)
            ( exp-ℕ K t *ℕ exp-ℕ U (4 *ℕ (L *ℕ h)))
            ( exp-ℕ K T *ℕ exp-ℕ U (4 *ℕ (L *ℕ H)))
            ( preserves-leq-mul-ℕ
              ( exp-ℕ K t)
              ( exp-ℕ K T)
              ( exp-ℕ U (4 *ℕ (L *ℕ h)))
              ( exp-ℕ U (4 *ℕ (L *ℕ H)))
              ( preserves-leq-exp-exponent-ℕ K t T
                ( leq-one-size-node-coordinate-term-auxiliary L)
                ( Ht))
              ( preserves-leq-exp-exponent-ℕ U
                ( 4 *ℕ (L *ℕ h))
                ( 4 *ℕ (L *ℕ H))
                ( star)
                ( preserves-leq-right-mul-ℕ 4 (L *ℕ h) (L *ℕ H)
                  ( preserves-leq-right-mul-ℕ L h H Hh)))))
          ( leq-l1-norm-coordinate-term-auxiliary L t h a b))
        ( leq-sup-norm-l1-norm-vector-coordinate-system-ℂ S w)
      where
      U K : ℕ
      U = size-coordinate-system-ℂ S
      K = size-node-coordinate-term-auxiliary L
      w : vector-coordinate-system-ℂ S
      w = coordinate-term-auxiliary S L t h a b

    leq-max-coefficient-auxiliary :
      (L T H : ℕ) →
      max-coefficient-auxiliary S L T H ≤-ℕ
      bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T H
    leq-max-coefficient-auxiliary L T H =
      leq-bound-max-Fin-ℕ T _ B
        ( λ t →
          leq-bound-max-Fin-ℕ H _ B
            ( λ h →
              leq-bound-max-Fin-ℕ (succ-ℕ L)
                ( λ a →
                  max-Fin-ℕ (succ-ℕ L)
                    ( λ b →
                      sup-norm-vector-coordinate-system-ℂ S
                        ( coordinate-term-auxiliary S L
                          ( nat-Fin T t)
                          ( nat-Fin H h)
                          ( a)
                          ( b))))
                ( B)
                ( λ a →
                  leq-bound-max-Fin-ℕ (succ-ℕ L)
                    ( λ b →
                      sup-norm-vector-coordinate-system-ℂ S
                        ( coordinate-term-auxiliary S L
                          ( nat-Fin T t)
                          ( nat-Fin H h)
                          ( a)
                          ( b)))
                    ( B)
                    ( λ b →
                      leq-sup-norm-coordinate-term-auxiliary L T H
                        ( nat-Fin T t)
                        ( nat-Fin H h)
                        ( upper-bound-nat-Fin' T t)
                        ( upper-bound-nat-Fin' H h)
                        ( a)
                        ( b)))))
      where
      B : ℕ
      B = bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T H
```

## 参考文献

- 自前の計算．`Gelfond.Siegel` の `leq-bound-coefficient-auxiliary` の前に書いた導出（手順 1–6）に従った．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`（`exp-mul-ℕ`，`left-distributive-exp-add-ℕ`，
  `right-distributive-exp-mul-ℕ`），`elementary-number-theory/multiplication-natural-numbers`
  （`interchange-law-mul-mul-ℕ`，`left-two-law-mul-ℕ`）．
