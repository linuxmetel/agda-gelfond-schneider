# Siegel の補題の適用（データだけ）：補助

段階 A の `Gelfond/Siegel`（`siegel-auxiliary-ℂ`）の整数の部分を，座標系の整数のデータ $\mathcal D$（`coordinate-data 3`）の上でやり直す．
複素数も値 $\mathrm{ev}$ も使わない．

| 名前 | 内容 |
|---|---|
| `leq-coordinate-term-max-coefficient-auxiliary-coordinate-data` | $t<T$，$h<H$ で $\lvert w(t,h,a,b)_l\rvert \le A_0(L,T,H)$（`Fin` の添字） |
| `siegel-auxiliary-bound-coordinate-data` | $A_0 \le A$，$1 \le A$ なら，$\lvert p\rvert \le nA$ の `siegel-auxiliary-coordinate-data` の結論 |

係数の上界 $A$ を引数にしたので，$A_0$ の上界（`bound-coefficient-auxiliary-coordinate-data`）には依らない．
`siegel-auxiliary-coordinate-data`（`Gelfond.Approximate.Siegel`）が $A = \mathrm{bound}(U,L,T,H)$ として使う．

```agda
module GelfondSchneider.Gelfond.Approximate.Siegel.Data where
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
open import foundation.equivalences
open import foundation.transport-along-identifications
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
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

open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.cartesian-product-types
open import univalent-combinatorics.classical-finite-types

open import GelfondSchneider.Gelfond.Definitions
  using (sum-ℤ ; coefficient-auxiliary ; number-of-unknowns-auxiliary)
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Sums using (fubini-sum-fin-sequence-type-Commutative-Ring')
open import GelfondSchneider.Combinatorics.Siegel using (siegel-lemma)
open import GelfondSchneider.Gelfond.Liouville.Norms using (leq-max-Fin-ℕ)
open import GelfondSchneider.Gelfond.Siegel using (siegel-condition-auxiliary)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (leq-one-exp-ℕ ; square-exp-ℕ)
```

</details>

## 項の座標は $A_0$ 以下

```agda
module _
  (𝒟 : coordinate-data 3)
  where

  abstract
    leq-coordinate-term-max-coefficient-auxiliary-coordinate-data :
      (L T H : ℕ) (t : Fin T) (h : Fin H) (a b : Fin (succ-ℕ L))
      (l : Fin (dim-coordinate-data 𝒟)) →
      abs-ℤ
        ( coordinate-term-auxiliary-coordinate-data 𝒟 L
          ( nat-Fin T t)
          ( nat-Fin H h)
          ( a)
          ( b)
          ( l)) ≤-ℕ
      max-coefficient-auxiliary-coordinate-data 𝒟 L T H
    leq-coordinate-term-max-coefficient-auxiliary-coordinate-data
      L T H t h a b l =
      transitive-leq-ℕ (f l) (f0 t h a b) (max-coefficient-auxiliary-coordinate-data 𝒟 L T H)
        ( transitive-leq-ℕ (f0 t h a b) (f3 t)
          ( max-coefficient-auxiliary-coordinate-data 𝒟 L T H)
          ( leq-max-Fin-ℕ T f3 t)
          ( transitive-leq-ℕ (f0 t h a b) (f2 t h) (f3 t)
            ( leq-max-Fin-ℕ H (f2 t) h)
            ( transitive-leq-ℕ (f0 t h a b) (f1 t h a) (f2 t h)
              ( leq-max-Fin-ℕ (succ-ℕ L) (f1 t h) a)
              ( leq-max-Fin-ℕ (succ-ℕ L) (f0 t h a) b))))
        ( leq-max-Fin-ℕ (dim-coordinate-data 𝒟) f l)
      where
      f : Fin (dim-coordinate-data 𝒟) → ℕ
      f l' =
        abs-ℤ
          ( coordinate-term-auxiliary-coordinate-data 𝒟 L
            ( nat-Fin T t)
            ( nat-Fin H h)
            ( a)
            ( b)
            ( l'))
      f0 : Fin T → Fin H → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℕ
      f0 t' h' a' b' =
        sup-norm-vector-coordinate-data 𝒟
          ( coordinate-term-auxiliary-coordinate-data 𝒟 L
            ( nat-Fin T t')
            ( nat-Fin H h')
            ( a')
            ( b'))
      f1 : Fin T → Fin H → Fin (succ-ℕ L) → ℕ
      f1 t' h' a' = max-Fin-ℕ (succ-ℕ L) (f0 t' h' a')
      f2 : Fin T → Fin H → ℕ
      f2 t' h' = max-Fin-ℕ (succ-ℕ L) (f1 t' h')
      f3 : Fin T → ℕ
      f3 t' = max-Fin-ℕ H (f2 t')
```

## Siegel の補題の適用

未知数 $(a,b)$ を `product-Fin (L+1) (L+1)` で，方程式 $(l,(t,h))$ を `product-Fin d (T·H)` と `product-Fin T H` で並べ，
Siegel の補題（`siegel-lemma`）を係数の上界 $A$，解の上界 $B = nA$ で使う（段階 A の `siegel-auxiliary-ℂ` と同じ）．

```agda
module _
  (𝒟 : coordinate-data 3) (L T H : ℕ)
  where

  private
    d n' m : ℕ
    d = dim-coordinate-data 𝒟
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
      coordinate-term-auxiliary-coordinate-data 𝒟 L
        ( nat-Fin T t)
        ( nat-Fin H h)
        ( unk-a j)
        ( unk-b j)
        ( l)

    coef : Fin m → Fin n' → ℤ
    coef i = coef-q (decode i)

    A₀ : ℕ
    A₀ = max-coefficient-auxiliary-coordinate-data 𝒟 L T H

  abstract
    leq-coef-siegel-auxiliary-coordinate-data :
      (i : Fin m) (j : Fin n') → abs-ℤ (coef i j) ≤-ℕ A₀
    leq-coef-siegel-auxiliary-coordinate-data i j =
      leq-coordinate-term-max-coefficient-auxiliary-coordinate-data 𝒟 L T H
        ( pr1 (pr2 (decode i)))
        ( pr2 (pr2 (decode i)))
        ( unk-a j)
        ( unk-b j)
        ( pr1 (decode i))
```

### 座標が $0$ なら $W(t,h) = 0$

```agda
  module _
    (x : Fin n' → ℤ)
    (E :
      (i : Fin m) →
      sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
        ( λ j → mul-ℤ (coef i j) (x j)) ＝
      zero-ℤ)
    where

    coefficient-solution-siegel-auxiliary-coordinate-data :
      coefficient-auxiliary L
    coefficient-solution-siegel-auxiliary-coordinate-data a b =
      x (map-equiv e-unk (a , b))

    abstract
      vanishes-fin-solution-siegel-auxiliary-coordinate-data :
        (t : Fin T) (h : Fin H) (l : Fin d) →
        vector-auxiliary-coordinate-data 𝒟 L
          ( coefficient-solution-siegel-auxiliary-coordinate-data)
          ( nat-Fin T t)
          ( nat-Fin H h)
          ( l) ＝
        zero-ℤ
      vanishes-fin-solution-siegel-auxiliary-coordinate-data t h l =
        ( inv
          ( fubini-sum-fin-sequence-type-Commutative-Ring' ℤ-Commutative-Ring
            ( succ-ℕ L)
            ( succ-ℕ L)
            ( λ a b → mul-ℤ (x (map-equiv e-unk (a , b))) (w a b)))) ∙
        ( htpy-sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n'
          ( λ j →
            ( ap
              ( λ z → mul-ℤ z (w (unk-a j) (unk-b j)))
              ( ap x (is-section-map-inv-equiv e-unk j))) ∙
            ( commutative-mul-ℤ (x j) (w (unk-a j) (unk-b j))))) ∙
        ( tr
          ( λ q → sum-ℤ n' (λ j → mul-ℤ (coef-q q j) (x j)) ＝ zero-ℤ)
          ( is-retraction-decode (l , (t , h)))
          ( E (encode (l , (t , h)))))
        where
        w : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℤ
        w a b =
          coordinate-term-auxiliary-coordinate-data 𝒟 L
            ( nat-Fin T t)
            ( nat-Fin H h)
            ( a)
            ( b)
            ( l)

      vanishes-solution-siegel-auxiliary-coordinate-data :
        (t h : ℕ) → le-ℕ t T → le-ℕ h H → (l : Fin d) →
        vector-auxiliary-coordinate-data 𝒟 L
          ( coefficient-solution-siegel-auxiliary-coordinate-data)
          ( t)
          ( h)
          ( l) ＝
        zero-ℤ
      vanishes-solution-siegel-auxiliary-coordinate-data t h Ht Hh l =
        ( inv
          ( ap-binary
            ( λ t' h' →
              vector-auxiliary-coordinate-data 𝒟 L
                ( coefficient-solution-siegel-auxiliary-coordinate-data)
                ( t')
                ( h')
                ( l))
            ( ap pr1 (is-retraction-classical-standard-Fin {T} (t , Ht)))
            ( ap pr1 (is-retraction-classical-standard-Fin {H} (h , Hh))))) ∙
        ( vanishes-fin-solution-siegel-auxiliary-coordinate-data
          ( standard-classical-Fin T (t , Ht))
          ( standard-classical-Fin H (h , Hh))
          ( l))
```

### 主張

```agda
  opaque
    siegel-auxiliary-bound-coordinate-data :
      (A : ℕ) → 1 ≤-ℕ A → A₀ ≤-ℕ A →
      2 *ℕ (d *ℕ (T *ℕ H)) ≤-ℕ number-of-unknowns-auxiliary L →
      Σ ( coefficient-auxiliary L)
        ( λ p →
          ( Σ ( Fin (succ-ℕ L))
              ( λ a → Σ (Fin (succ-ℕ L)) (λ b → is-nonzero-ℤ (p a b)))) ×
          ( ( (a b : Fin (succ-ℕ L)) →
              abs-ℤ (p a b) ≤-ℕ number-of-unknowns-auxiliary L *ℕ A) ×
            ( (t h : ℕ) → le-ℕ t T → le-ℕ h H → (l : Fin d) →
              vector-auxiliary-coordinate-data 𝒟 L p t h l ＝ zero-ℤ)))
    siegel-auxiliary-bound-coordinate-data A HA KA Hm =
      ( coefficient-solution-siegel-auxiliary-coordinate-data x E ,
        ( ( pr1 (map-inv-equiv e-unk j0) ,
            pr2 (map-inv-equiv e-unk j0) ,
            tr is-nonzero-ℤ (inv (ap x (is-section-map-inv-equiv e-unk j0))) nz) ,
          ( ( λ a b → bound-x (map-equiv e-unk (a , b))) ,
            ( vanishes-solution-siegel-auxiliary-coordinate-data x E))))
      where
      n B : ℕ
      n = number-of-unknowns-auxiliary L
      B = n *ℕ A
      leq-one-n : 1 ≤-ℕ n
      leq-one-n = leq-one-exp-ℕ (succ-ℕ L) 2 star
      leq-one-B : 1 ≤-ℕ B
      leq-one-B = preserves-leq-mul-ℕ 1 n 1 A leq-one-n HA
      leq-coef : (i : Fin m) (j : Fin n') → abs-ℤ (coef i j) ≤-ℕ A
      leq-coef i j =
        transitive-leq-ℕ (abs-ℤ (coef i j)) A₀ A
          ( KA)
          ( leq-coef-siegel-auxiliary-coordinate-data i j)
      condition :
        le-ℕ
          ( exp-ℕ (succ-ℕ (n' *ℕ A *ℕ B)) m)
          ( exp-ℕ (succ-ℕ B) n')
      condition =
        tr
          ( λ N → le-ℕ (exp-ℕ (succ-ℕ (N *ℕ A *ℕ B)) m) (exp-ℕ (succ-ℕ B) N))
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
        siegel-lemma m n' A B coef leq-coef condition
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

## 参考文献

- 段階 A の `Gelfond/Siegel`（`siegel-auxiliary-ℂ`）— 添字の同値，Siegel の条件 `siegel-condition-auxiliary`，解から $p$ を作る手順をそのまま移した．
  そのファイルの記述によれば Waldschmidt, *Transcendence Methods*, Lemma 1.2.1 pp. 1.6–1.7 に対応する（未確認）．
- 係数の上界を引数 $A$（$A_0 \le A$，$1 \le A$）にしたことと，$W(t,h) = 0$ を整数の和の等式（Fubini）で直接示したことは自前の構成．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `univalent-combinatorics/cartesian-product-types`（`product-Fin`），
  `univalent-combinatorics/classical-finite-types`（`standard-classical-Fin`，`is-retraction-classical-standard-Fin`）．
