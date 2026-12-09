# データの上の $A_0$ の上界と $W$ の sup ノルム

段階 A の `Gelfond/Siegel/Bound`（$A_0$ の上界）と，
`Gelfond/Extrapolation/LowerBound` の「$W$ の成分の大きさ」「成分は $A_0$ 以下」の節を，
三つ組のデータ $\mathcal D$（`coordinate-data 3`）の上に移す．字面は段階 A と同じ．

1. $U\lVert v_{ab}\rVert_1 \le K := 2(L+1)U^3$（`leq-node-coordinate-term-auxiliary-coordinate-data`）．
2. $\lVert w(t,h,a,b)\rVert_1 \le U^5 K^t U^{4Lh}$（`leq-l1-norm-coordinate-term-auxiliary-coordinate-data`）．
3. $A_0(L,T,H) \le \mathrm{bound}(U,L,T,H)$（`leq-max-coefficient-auxiliary-coordinate-data`）．
4. $t<T$，$h<H$ なら $\lvert w(t,h,a,b)_l\rvert \le A_0(L,T,H)$
   （`leq-coordinate-term-max-coefficient-auxiliary-coordinate-data`）．
5. $\lvert p\rvert \le B$，$\lvert w_l\rvert \le A$ なら $\lVert W\rVert_\infty \le nBA$
   （`leq-sup-norm-vector-auxiliary-coordinate-data'`）．

```agda
module GelfondSchneider.Gelfond.Approximate.CoordinateData.Bound where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.binary-transport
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
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
  using
    ( sum-ℤ
    ; index-α-Fin-3
    ; index-β-Fin-3
    ; index-γ-Fin-3
    ; bound-coefficient-auxiliary
    ; coefficient-auxiliary
    ; number-of-unknowns-auxiliary)
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using (split-exponent-coordinate-term-auxiliary)
open import GelfondSchneider.Sums.Inequalities
  using (leq-abs-sum-fin-sequence-ℤ ; leq-bound-sum-fin-sequence-ℕ)
open import GelfondSchneider.Transcendence.Complex.FiniteSequences
  using (fin-le-ℕ)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using (leq-max-Fin-ℕ ; leq-bound-max-Fin-ℕ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using
    ( left-swap-mul-ℕ
    ; leq-one-exp-ℕ
    ; preserves-leq-exp-base-ℕ
    ; preserves-leq-exp-exponent-ℕ)
open import GelfondSchneider.Gelfond.Siegel.Bound
  using (exp-four-ℕ ; rearrange-bound-coefficient-auxiliary)
open import GelfondSchneider.Gelfond.Approximate.CoordinateData.Norms
```

</details>

## 評価

```agda
module _
  (𝒟 : coordinate-data 3)
  where

  size-node-coordinate-term-auxiliary-coordinate-data : ℕ → ℕ
  size-node-coordinate-term-auxiliary-coordinate-data L =
    2 *ℕ (succ-ℕ L *ℕ exp-ℕ (size-coordinate-data 𝒟) 3)

  abstract
    leq-one-size-node-coordinate-term-auxiliary-coordinate-data :
      (L : ℕ) → 1 ≤-ℕ size-node-coordinate-term-auxiliary-coordinate-data L
    leq-one-size-node-coordinate-term-auxiliary-coordinate-data L =
      preserves-leq-mul-ℕ 1 2 1 (succ-ℕ L *ℕ exp-ℕ U 3) star
        ( preserves-leq-mul-ℕ 1 (succ-ℕ L) 1 (exp-ℕ U 3) star
          ( leq-one-exp-ℕ U 3 star))
      where
      U : ℕ
      U = size-coordinate-data 𝒟

    leq-node-coordinate-term-auxiliary-coordinate-data :
      (L : ℕ) (a b : Fin (succ-ℕ L)) →
      size-coordinate-data 𝒟 *ℕ
      l1-norm-vector-coordinate-data 𝒟
        ( coordinate-node-auxiliary-coordinate-data 𝒟 L a b) ≤-ℕ
      size-node-coordinate-term-auxiliary-coordinate-data L
    leq-node-coordinate-term-auxiliary-coordinate-data L a b =
      concatenate-leq-eq-ℕ
        ( U *ℕ l1-norm-vector-coordinate-data 𝒟 V)
        ( preserves-leq-right-mul-ℕ U
          ( l1-norm-vector-coordinate-data 𝒟 V)
          ( Y +ℕ Y)
          ( transitive-leq-ℕ
            ( l1-norm-vector-coordinate-data 𝒟 V)
            ( l1-norm-vector-coordinate-data 𝒟 V1 +ℕ
              l1-norm-vector-coordinate-data 𝒟 V2)
            ( Y +ℕ Y)
            ( preserves-leq-add-ℕ
              { l1-norm-vector-coordinate-data 𝒟 V1}
              { Y}
              { l1-norm-vector-coordinate-data 𝒟 V2}
              { Y}
              ( concatenate-eq-leq-ℕ Y
                ( ( l1-norm-scalar-mul-vector-coordinate-data 𝒟
                    ( int-ℕ (a' *ℕ cβ))
                    ( unit-coordinate-data 𝒟)) ∙
                  ( ap (_*ℕ ‖u‖) (abs-int-ℕ (a' *ℕ cβ))))
                ( preserves-leq-mul-ℕ (a' *ℕ cβ) (succ-ℕ L *ℕ U) ‖u‖ U
                  ( preserves-leq-mul-ℕ a' (succ-ℕ L) cβ U
                    ( leq-a')
                    ( leq-denominator-size-coordinate-data 𝒟 index-β-Fin-3))
                  ( leq-l1-norm-unit-size-coordinate-data 𝒟)))
              ( concatenate-eq-leq-ℕ Y
                ( ( l1-norm-scalar-mul-vector-coordinate-data 𝒟
                    ( int-ℕ b')
                    ( numerator-coordinate-data 𝒟 index-β-Fin-3)) ∙
                  ( ap (_*ℕ ‖gβ‖) (abs-int-ℕ b')))
                ( preserves-leq-mul-ℕ b' (succ-ℕ L *ℕ U) ‖gβ‖ U
                  ( transitive-leq-ℕ b' (succ-ℕ L) (succ-ℕ L *ℕ U)
                    ( leq-mul-ℕ (size-ABCD-coordinate-data 𝒟) (succ-ℕ L))
                    ( leq-b'))
                  ( leq-l1-norm-numerator-size-coordinate-data 𝒟
                    ( index-β-Fin-3)))))
            ( leq-l1-norm-add-vector-coordinate-data 𝒟 V1 V2)))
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
      U = size-coordinate-data 𝒟
      cβ = denominator-β-coordinate-data 𝒟
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      ‖u‖ = l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟)
      ‖gβ‖ =
        l1-norm-vector-coordinate-data 𝒟
          ( numerator-coordinate-data 𝒟 index-β-Fin-3)
      Y = (succ-ℕ L *ℕ U) *ℕ U
      V V1 V2 : vector-coordinate-data 𝒟
      V = coordinate-node-auxiliary-coordinate-data 𝒟 L a b
      V1 =
        scalar-mul-vector-coordinate-data 𝒟
          ( int-ℕ (a' *ℕ cβ))
          ( unit-coordinate-data 𝒟)
      V2 =
        scalar-mul-vector-coordinate-data 𝒟
          ( int-ℕ b')
          ( numerator-coordinate-data 𝒟 index-β-Fin-3)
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
    leq-l1-norm-power-numerator-coordinate-data :
      (n : ℕ) (i : Fin 3) →
      l1-norm-vector-coordinate-data 𝒟
        ( power-vector-coordinate-data 𝒟 n (numerator-coordinate-data 𝒟 i)) ≤-ℕ
      size-coordinate-data 𝒟 *ℕ
      ( exp-ℕ (size-coordinate-data 𝒟) n *ℕ exp-ℕ (size-coordinate-data 𝒟) n)
    leq-l1-norm-power-numerator-coordinate-data n i =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (power-vector-coordinate-data 𝒟 n g))
        ( U *ℕ exp-ℕ (U *ℕ l1-norm-vector-coordinate-data 𝒟 g) n)
        ( U *ℕ (exp-ℕ U n *ℕ exp-ℕ U n))
        ( concatenate-leq-eq-ℕ
          ( U *ℕ exp-ℕ (U *ℕ l1-norm-vector-coordinate-data 𝒟 g) n)
          ( preserves-leq-right-mul-ℕ U
            ( exp-ℕ (U *ℕ l1-norm-vector-coordinate-data 𝒟 g) n)
            ( exp-ℕ (U *ℕ U) n)
            ( preserves-leq-exp-base-ℕ n
              ( U *ℕ l1-norm-vector-coordinate-data 𝒟 g)
              ( U *ℕ U)
              ( preserves-leq-right-mul-ℕ U
                ( l1-norm-vector-coordinate-data 𝒟 g)
                ( U)
                ( leq-l1-norm-numerator-size-coordinate-data 𝒟 i))))
          ( ap (U *ℕ_) (right-distributive-exp-mul-ℕ U U n)))
        ( leq-l1-norm-power-vector-coordinate-data' 𝒟 n g)
      where
      U : ℕ
      U = size-coordinate-data 𝒟
      g : vector-coordinate-data 𝒟
      g = numerator-coordinate-data 𝒟 i
```

### 項の座標の ℓ¹ ノルム

```agda
  abstract
    leq-l1-norm-coordinate-term-auxiliary-coordinate-data :
      (L t h : ℕ) (a b : Fin (succ-ℕ L)) →
      l1-norm-vector-coordinate-data 𝒟
        ( coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b) ≤-ℕ
      exp-ℕ (size-coordinate-data 𝒟) 5 *ℕ
      ( exp-ℕ (size-node-coordinate-term-auxiliary-coordinate-data L) t *ℕ
        exp-ℕ (size-coordinate-data 𝒟) (4 *ℕ (L *ℕ h)))
    leq-l1-norm-coordinate-term-auxiliary-coordinate-data L t h a b =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟
          ( coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b))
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
          ( l1-norm-vector-coordinate-data 𝒟
            ( coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b))
          ( concatenate-eq-leq-ℕ
            ( (Ua *ℕ Ub) *ℕ Mb)
            ( ( l1-norm-scalar-mul-vector-coordinate-data 𝒟 (int-ℕ E) M) ∙
              ( ap (_*ℕ ‖M‖) (abs-int-ℕ E)))
            ( preserves-leq-mul-ℕ E (Ua *ℕ Ub) ‖M‖ Mb
              ( preserves-leq-mul-ℕ
                ( exp-ℕ cα (dist-ℕ L a' *ℕ h))
                ( Ua)
                ( exp-ℕ cγ (dist-ℕ L b' *ℕ h))
                ( Ub)
                ( preserves-leq-exp-base-ℕ (dist-ℕ L a' *ℕ h) cα U
                  ( leq-denominator-size-coordinate-data 𝒟 index-α-Fin-3))
                ( preserves-leq-exp-base-ℕ (dist-ℕ L b' *ℕ h) cγ U
                  ( leq-denominator-size-coordinate-data 𝒟 index-γ-Fin-3)))
              ( leq-M)))
          ( ( rearrange-bound-coefficient-auxiliary Ua Ub U Kt Va Vb) ∙
            ( ap
              ( λ z → exp-ℕ U 5 *ℕ (Kt *ℕ (z *ℕ (Va *ℕ Vb))))
              ( ap-mul-ℕ
                ( eq-Ua-Va a' (leq-a-L a))
                ( eq-Ua-Va b' (leq-a-L b))))))
      where
      U K cα cγ a' b' Kt W Ua Ub Va Vb E : ℕ
      U = size-coordinate-data 𝒟
      K = size-node-coordinate-term-auxiliary-coordinate-data L
      cα = denominator-α-coordinate-data 𝒟
      cγ = denominator-γ-coordinate-data 𝒟
      a' = nat-Fin (succ-ℕ L) a
      b' = nat-Fin (succ-ℕ L) b
      Kt = exp-ℕ K t
      X : ℕ
      X =
        U *ℕ
        l1-norm-vector-coordinate-data 𝒟
          ( coordinate-node-auxiliary-coordinate-data 𝒟 L a b)
      W = exp-ℕ U (L *ℕ h)
      Ua = exp-ℕ U (dist-ℕ L a' *ℕ h)
      Ub = exp-ℕ U (dist-ℕ L b' *ℕ h)
      Va = exp-ℕ U (a' *ℕ h)
      Vb = exp-ℕ U (b' *ℕ h)
      E = exp-ℕ cα (dist-ℕ L a' *ℕ h) *ℕ exp-ℕ cγ (dist-ℕ L b' *ℕ h)
      P GA GG M : vector-coordinate-data 𝒟
      P =
        power-vector-coordinate-data 𝒟 t
          ( coordinate-node-auxiliary-coordinate-data 𝒟 L a b)
      GA =
        power-vector-coordinate-data 𝒟 (a' *ℕ h)
          ( numerator-coordinate-data 𝒟 index-α-Fin-3)
      GG =
        power-vector-coordinate-data 𝒟 (b' *ℕ h)
          ( numerator-coordinate-data 𝒟 index-γ-Fin-3)
      M = mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P GA) GG
      ‖M‖ ‖P‖ ‖GA‖ ‖GG‖ ‖PGA‖ Mb : ℕ
      ‖M‖ = l1-norm-vector-coordinate-data 𝒟 M
      ‖P‖ = l1-norm-vector-coordinate-data 𝒟 P
      ‖GA‖ = l1-norm-vector-coordinate-data 𝒟 GA
      ‖GG‖ = l1-norm-vector-coordinate-data 𝒟 GG
      ‖PGA‖ =
        l1-norm-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P GA)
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
              ( leq-node-coordinate-term-auxiliary-coordinate-data L a b)))
          ( leq-l1-norm-power-vector-coordinate-data' 𝒟 t
            ( coordinate-node-auxiliary-coordinate-data 𝒟 L a b))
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
              ( leq-l1-norm-power-numerator-coordinate-data
                ( a' *ℕ h)
                ( index-α-Fin-3))))
          ( leq-l1-norm-mul-vector-coordinate-data' 𝒟 P GA)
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
              ( leq-l1-norm-power-numerator-coordinate-data
                ( b' *ℕ h)
                ( index-γ-Fin-3))))
          ( leq-l1-norm-mul-vector-coordinate-data' 𝒟
            ( mul-vector-coordinate-data 𝒟 P GA)
            ( GG))
```

### $A_0$ の上界

```agda
  abstract
    leq-sup-norm-coordinate-term-auxiliary-coordinate-data :
      (L T H t h : ℕ) → t ≤-ℕ T → h ≤-ℕ H → (a b : Fin (succ-ℕ L)) →
      sup-norm-vector-coordinate-data 𝒟
        ( coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b) ≤-ℕ
      bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H
    leq-sup-norm-coordinate-term-auxiliary-coordinate-data
      L T H t h Ht Hh a b =
      transitive-leq-ℕ
        ( sup-norm-vector-coordinate-data 𝒟 w)
        ( l1-norm-vector-coordinate-data 𝒟 w)
        ( bound-coefficient-auxiliary U L T H)
        ( transitive-leq-ℕ
          ( l1-norm-vector-coordinate-data 𝒟 w)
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
                ( leq-one-size-node-coordinate-term-auxiliary-coordinate-data L)
                ( Ht))
              ( preserves-leq-exp-exponent-ℕ U
                ( 4 *ℕ (L *ℕ h))
                ( 4 *ℕ (L *ℕ H))
                ( star)
                ( preserves-leq-right-mul-ℕ 4 (L *ℕ h) (L *ℕ H)
                  ( preserves-leq-right-mul-ℕ L h H Hh)))))
          ( leq-l1-norm-coordinate-term-auxiliary-coordinate-data L t h a b))
        ( leq-sup-norm-l1-norm-vector-coordinate-data 𝒟 w)
      where
      U K : ℕ
      U = size-coordinate-data 𝒟
      K = size-node-coordinate-term-auxiliary-coordinate-data L
      w : vector-coordinate-data 𝒟
      w = coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b

    leq-max-coefficient-auxiliary-coordinate-data :
      (L T H : ℕ) →
      max-coefficient-auxiliary-coordinate-data 𝒟 L T H ≤-ℕ
      bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H
    leq-max-coefficient-auxiliary-coordinate-data L T H =
      leq-bound-max-Fin-ℕ T _ B
        ( λ t →
          leq-bound-max-Fin-ℕ H _ B
            ( λ h →
              leq-bound-max-Fin-ℕ (succ-ℕ L)
                ( λ a →
                  max-Fin-ℕ (succ-ℕ L)
                    ( λ b →
                      sup-norm-vector-coordinate-data 𝒟
                        ( coordinate-term-auxiliary-coordinate-data 𝒟 L
                          ( nat-Fin T t)
                          ( nat-Fin H h)
                          ( a)
                          ( b))))
                ( B)
                ( λ a →
                  leq-bound-max-Fin-ℕ (succ-ℕ L)
                    ( λ b →
                      sup-norm-vector-coordinate-data 𝒟
                        ( coordinate-term-auxiliary-coordinate-data 𝒟 L
                          ( nat-Fin T t)
                          ( nat-Fin H h)
                          ( a)
                          ( b)))
                    ( B)
                    ( λ b →
                      leq-sup-norm-coordinate-term-auxiliary-coordinate-data
                        L T H
                        ( nat-Fin T t)
                        ( nat-Fin H h)
                        ( upper-bound-nat-Fin' T t)
                        ( upper-bound-nat-Fin' H h)
                        ( a)
                        ( b)))))
      where
      B : ℕ
      B = bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H
```

## 成分は $A_0$ 以下

```agda
module _
  (𝒟 : coordinate-data 3) (L : ℕ)
  where

  abstract
    leq-coordinate-term-max-coefficient-auxiliary-Fin-coordinate-data :
      (T H : ℕ) (i : Fin T) (j : Fin H) (a b : Fin (succ-ℕ L))
      (l : Fin (dim-coordinate-data 𝒟)) →
      abs-ℤ
        ( coordinate-term-auxiliary-coordinate-data 𝒟 L
          ( nat-Fin T i)
          ( nat-Fin H j)
          ( a)
          ( b)
          ( l)) ≤-ℕ
      max-coefficient-auxiliary-coordinate-data 𝒟 L T H
    leq-coordinate-term-max-coefficient-auxiliary-Fin-coordinate-data
      T H i j a b l =
      transitive-leq-ℕ
        ( abs-ℤ (w a b l))
        ( sup-norm-vector-coordinate-data 𝒟 (w a b))
        ( A₀)
        ( transitive-leq-ℕ
          ( sup-norm-vector-coordinate-data 𝒟 (w a b))
          ( max-Fin-ℕ (succ-ℕ L)
            ( λ b' → sup-norm-vector-coordinate-data 𝒟 (w a b')))
          ( A₀)
          ( transitive-leq-ℕ
            ( max-Fin-ℕ (succ-ℕ L)
              ( λ b' → sup-norm-vector-coordinate-data 𝒟 (w a b')))
            ( m-h j)
            ( A₀)
            ( transitive-leq-ℕ
              ( m-h j)
              ( m-t i)
              ( A₀)
              ( leq-max-Fin-ℕ T m-t i)
              ( leq-max-Fin-ℕ H m-h j))
            ( leq-max-Fin-ℕ (succ-ℕ L)
              ( λ a' →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b' → sup-norm-vector-coordinate-data 𝒟 (w a' b')))
              ( a)))
          ( leq-max-Fin-ℕ (succ-ℕ L)
            ( λ b' → sup-norm-vector-coordinate-data 𝒟 (w a b'))
            ( b)))
        ( leq-max-Fin-ℕ (dim-coordinate-data 𝒟)
          ( λ l' → abs-ℤ (w a b l'))
          ( l))
      where
      A₀ : ℕ
      A₀ = max-coefficient-auxiliary-coordinate-data 𝒟 L T H
      w : Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-data 𝒟
      w =
        coordinate-term-auxiliary-coordinate-data 𝒟 L (nat-Fin T i) (nat-Fin H j)
      m-t : Fin T → ℕ
      m-t i' =
        max-Fin-ℕ H
          ( λ j' →
            max-Fin-ℕ (succ-ℕ L)
              ( λ a' →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b' →
                    sup-norm-vector-coordinate-data 𝒟
                      ( coordinate-term-auxiliary-coordinate-data 𝒟 L
                        ( nat-Fin T i')
                        ( nat-Fin H j')
                        ( a')
                        ( b')))))
      m-h : Fin H → ℕ
      m-h j' =
        max-Fin-ℕ (succ-ℕ L)
          ( λ a' →
            max-Fin-ℕ (succ-ℕ L)
              ( λ b' →
                sup-norm-vector-coordinate-data 𝒟
                  ( coordinate-term-auxiliary-coordinate-data 𝒟 L
                    ( nat-Fin T i)
                    ( nat-Fin H j')
                    ( a')
                    ( b'))))

    leq-coordinate-term-max-coefficient-auxiliary-coordinate-data :
      (T H t h : ℕ) → le-ℕ t T → le-ℕ h H → (a b : Fin (succ-ℕ L))
      (l : Fin (dim-coordinate-data 𝒟)) →
      abs-ℤ (coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b l) ≤-ℕ
      max-coefficient-auxiliary-coordinate-data 𝒟 L T H
    leq-coordinate-term-max-coefficient-auxiliary-coordinate-data
      T H t h Ht Hh a b l =
      binary-tr
        ( λ t' h' →
          abs-ℤ (coordinate-term-auxiliary-coordinate-data 𝒟 L t' h' a b l) ≤-ℕ
          max-coefficient-auxiliary-coordinate-data 𝒟 L T H)
        ( pr2 (fin-le-ℕ T t Ht))
        ( pr2 (fin-le-ℕ H h Hh))
        ( leq-coordinate-term-max-coefficient-auxiliary-Fin-coordinate-data T H
          ( pr1 (fin-le-ℕ T t Ht))
          ( pr1 (fin-le-ℕ H h Hh))
          ( a)
          ( b)
          ( l))
```

## $W$ の成分の大きさ

$\lvert W_l\rvert \le \sum_a \sum_b \lvert p(a,b)\rvert\lvert w_l\rvert \le (L+1)(L+1)BA = nBA$．

```agda
module _
  (𝒟 : coordinate-data 3)
  (L : ℕ) (p : coefficient-auxiliary L) (t h : ℕ)
  where

  abstract
    leq-sup-norm-vector-auxiliary-coordinate-data' :
      (B A : ℕ) →
      ((a b : Fin (succ-ℕ L)) → abs-ℤ (p a b) ≤-ℕ B) →
      ( (a b : Fin (succ-ℕ L)) (l : Fin (dim-coordinate-data 𝒟)) →
        abs-ℤ (coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b l) ≤-ℕ A) →
      sup-norm-vector-coordinate-data 𝒟
        ( vector-auxiliary-coordinate-data 𝒟 L p t h) ≤-ℕ
      (number-of-unknowns-auxiliary L *ℕ B) *ℕ A
    leq-sup-norm-vector-auxiliary-coordinate-data' B A HB HA =
      leq-bound-max-Fin-ℕ
        ( dim-coordinate-data 𝒟)
        ( λ l → abs-ℤ (W l))
        ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ A)
        ( λ l →
          concatenate-leq-eq-ℕ
            ( abs-ℤ (W l))
            ( transitive-leq-ℕ
              ( abs-ℤ (W l))
              ( sum-fin-sequence-ℕ (succ-ℕ L) (λ a → abs-ℤ (f l a)))
              ( s *ℕ (s *ℕ (B *ℕ A)))
              ( leq-bound-sum-fin-sequence-ℕ s
                ( λ a → abs-ℤ (f l a))
                ( s *ℕ (B *ℕ A))
                ( λ a →
                  transitive-leq-ℕ
                    ( abs-ℤ (f l a))
                    ( sum-fin-sequence-ℕ s (λ b → abs-ℤ (g l a b)))
                    ( s *ℕ (B *ℕ A))
                    ( leq-bound-sum-fin-sequence-ℕ s
                      ( λ b → abs-ℤ (g l a b))
                      ( B *ℕ A)
                      ( λ b →
                        concatenate-eq-leq-ℕ
                          ( B *ℕ A)
                          ( multiplicative-abs-ℤ (p a b) (w a b l))
                          ( preserves-leq-mul-ℕ
                            ( abs-ℤ (p a b))
                            ( B)
                            ( abs-ℤ (w a b l))
                            ( A)
                            ( HB a b)
                            ( HA a b l))))
                    ( leq-abs-sum-fin-sequence-ℤ s (g l a))))
              ( leq-abs-sum-fin-sequence-ℤ s (f l)))
            ( E))
      where
      s : ℕ
      s = succ-ℕ L
      W : vector-coordinate-data 𝒟
      W = vector-auxiliary-coordinate-data 𝒟 L p t h
      w : Fin s → Fin s → vector-coordinate-data 𝒟
      w = coordinate-term-auxiliary-coordinate-data 𝒟 L t h
      g : Fin (dim-coordinate-data 𝒟) → Fin s → Fin s → ℤ
      g l a b = mul-ℤ (p a b) (w a b l)
      f : Fin (dim-coordinate-data 𝒟) → Fin s → ℤ
      f l a = sum-ℤ s (g l a)
      E :
        s *ℕ (s *ℕ (B *ℕ A)) ＝ (number-of-unknowns-auxiliary L *ℕ B) *ℕ A
      E =
        ( inv (associative-mul-ℕ s s (B *ℕ A))) ∙
        ( inv (associative-mul-ℕ (s *ℕ s) B A)) ∙
        ( ap
          ( λ m → (m *ℕ s *ℕ B) *ℕ A)
          ( inv (left-unit-law-mul-ℕ s)))
```

## 参考文献

- 自前の計算で，特定の文献には依っていない．段階 A の `Gelfond/Siegel/Bound`（$A_0$ の上界．
  `leq-bound-coefficient-auxiliary` の前の導出による）と，
  `Gelfond/Extrapolation/LowerBound`（`leq-sup-norm-vector-auxiliary`，
  `leq-coordinate-term-max-coefficient-auxiliary`）の証明を `coordinate-data` の上に移したもの．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `univalent-combinatorics/standard-finite-types`（`upper-bound-nat-Fin'`），
  `elementary-number-theory/inequality-natural-numbers`（`leq-mul-ℕ`）．
