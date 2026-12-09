# 結論（Vandermonde）：節点が等しくないこと

$\beta$ が有理数でなければ，節点 $a + b\beta$（$0 \le a, b \le L$）は $(a, b)$ が違えば等しくない．

1. $\mathbb{Z} \to \mathbb{C}$（`complex-ℤ`）は単射（実部を取り，`real-ℚ` と `rational-ℤ` の単射性）．
2. $x + y\beta = 0$（$x, y \in \mathbb{Z}$）なら $x = y = 0$：$y \ne 0$ なら
   $\beta = (-x) \cdot y^{-1}$（$y^{-1}$ は $\mathbb{Q}$ での逆元）が有理数になり矛盾．$y = 0$ なら $x = 0$．
3. 節点の差は $(A - A') + (B - B')\beta$ の形なので 2. に帰着する．

```agda
module GelfondSchneider.Gelfond.Conclusion.Nodes where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.equality-cartesian-product-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.equality-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.ring-of-rational-numbers
open import elementary-number-theory.multiplicative-group-of-rational-numbers

open import group-theory.abelian-groups

open import ring-theory.rings
open import ring-theory.homomorphisms-rings
open import ring-theory.invertible-elements-rings

open import commutative-algebra.commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Transcendence.Complex.Evaluation
```

</details>

## 有理数・整数の像

```agda
private
  R : Commutative-Ring (lsuc lzero)
  R = commutative-ring-ℂ₀

  ring-ℂ₀ : Ring (lsuc lzero)
  ring-ℂ₀ = ring-Commutative-Ring R

hom-ring-complex-ℚ : hom-Ring ring-ℚ ring-ℂ₀
hom-ring-complex-ℚ =
  comp-hom-Ring ring-ℚ
    ( ring-Commutative-Ring (commutative-ring-ℝ lzero))
    ( ring-ℂ₀)
    ( hom-ring-complex-ℝ lzero)
    ( hom-ring-real-ℚ)

complex-ℚ : ℚ → ℂ lzero
complex-ℚ = map-hom-Ring ring-ℚ ring-ℂ₀ hom-ring-complex-ℚ

map-complex-ℤ : ℤ → ℂ lzero
map-complex-ℤ = map-hom-Ring ℤ-Ring ring-ℂ₀ hom-ring-complex-ℤ

is-injective-complex-ℤ : {x y : ℤ} → complex-ℤ x ＝ complex-ℤ y → x ＝ y
is-injective-complex-ℤ e = ap numerator-ℚ (is-injective-real-ℚ (ap re-ℂ e))

is-zero-is-zero-complex-ℤ :
  (x : ℤ) → complex-ℤ x ＝ zero-Commutative-Ring R → x ＝ zero-ℤ
is-zero-is-zero-complex-ℤ x e =
  is-injective-complex-ℤ
    ( e ∙ inv (preserves-zero-hom-Ring ℤ-Ring ring-ℂ₀ hom-ring-complex-ℤ))

preserves-right-subtraction-complex-ℤ :
  (x y : ℤ) →
  complex-ℤ (right-subtraction-Commutative-Ring ℤ-Commutative-Ring x y) ＝
  right-subtraction-Commutative-Ring R (complex-ℤ x) (complex-ℤ y)
preserves-right-subtraction-complex-ℤ x y =
  ( preserves-add-hom-Ring ℤ-Ring ring-ℂ₀ hom-ring-complex-ℤ) ∙
  ( ap
    ( add-Commutative-Ring R (complex-ℤ x))
    ( preserves-neg-hom-Ring ℤ-Ring ring-ℂ₀ hom-ring-complex-ℤ))
```

## 有理数でない $\beta$ についての一次式

```agda
module _
  (β : ℂ lzero) (H : (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q)))
  where

  is-zero-linear-form-irrational-ℂ :
    (x y : ℤ) →
    add-Commutative-Ring R
      ( complex-ℤ x)
      ( mul-Commutative-Ring R (complex-ℤ y) β) ＝
    zero-Commutative-Ring R →
    (x ＝ zero-ℤ) × (y ＝ zero-ℤ)
  is-zero-linear-form-irrational-ℂ x y e =
    rec-coproduct case-zero case-nonzero (has-decidable-equality-ℤ y zero-ℤ)
    where
    case-zero : y ＝ zero-ℤ → (x ＝ zero-ℤ) × (y ＝ zero-ℤ)
    case-zero p =
      ( is-zero-is-zero-complex-ℤ x
        ( ( inv (right-unit-law-add-Commutative-Ring R (complex-ℤ x))) ∙
          ( ( ap
              ( add-Commutative-Ring R (complex-ℤ x))
              ( ( inv (left-zero-law-mul-Commutative-Ring R β)) ∙
                ( ap
                  ( λ z → mul-Commutative-Ring R z β)
                  ( ( inv
                      ( preserves-zero-hom-Ring ℤ-Ring ring-ℂ₀
                        ( hom-ring-complex-ℤ))) ∙
                    ( ap complex-ℤ (inv p)))))) ∙
            ( e)))) ,
      ( p)

    case-nonzero : ¬ (y ＝ zero-ℤ) → (x ＝ zero-ℤ) × (y ＝ zero-ℤ)
    case-nonzero ne = ex-falso (H q eq-β)
      where
      is-invertible-y : is-invertible-element-Ring ring-ℚ (rational-ℤ y)
      is-invertible-y =
        is-invertible-element-ring-is-nonzero-ℚ
          ( rational-ℤ y)
          ( λ e' → ne (ap numerator-ℚ e'))

      r : ℚ
      r = inv-is-invertible-element-Ring ring-ℚ is-invertible-y

      q : ℚ
      q = mul-Ring ring-ℚ (rational-ℤ (neg-ℤ x)) r

      eq-mul-y : mul-Commutative-Ring R (complex-ℤ y) β ＝
        neg-Commutative-Ring R (complex-ℤ x)
      eq-mul-y =
        unique-right-neg-Ab (ab-Commutative-Ring R) (complex-ℤ x) _ e

      eq-β : β ＝ complex-ℚ q
      eq-β =
        equational-reasoning
          β
          ＝ mul-Commutative-Ring R β (one-Commutative-Ring R)
            by inv (right-unit-law-mul-Commutative-Ring R β)
          ＝ mul-Commutative-Ring R β 
              ( complex-ℚ (mul-Ring ring-ℚ (rational-ℤ y) r))
            by
              ap
                ( mul-Commutative-Ring R β)
                ( inv
                  ( ( ap complex-ℚ
                      ( is-right-inverse-inv-is-invertible-element-Ring
                        ( ring-ℚ)
                        ( is-invertible-y))) ∙
                    ( preserves-one-hom-Ring ring-ℚ ring-ℂ₀
                      ( hom-ring-complex-ℚ))))
          ＝ mul-Commutative-Ring R β
              ( mul-Commutative-Ring R (complex-ℤ y) (complex-ℚ r))
            by
              ap
                ( mul-Commutative-Ring R β)
                ( preserves-mul-hom-Ring ring-ℚ ring-ℂ₀ hom-ring-complex-ℚ)
          ＝ mul-Commutative-Ring R
              ( mul-Commutative-Ring R (complex-ℤ y) β)
              ( complex-ℚ r)
            by
              ( inv (associative-mul-Commutative-Ring R β _ _)) ∙
              ( ap
                ( λ z → mul-Commutative-Ring R z (complex-ℚ r))
                ( commutative-mul-Commutative-Ring R β (complex-ℤ y)))
          ＝ mul-Commutative-Ring R
              ( complex-ℤ (neg-ℤ x))
              ( complex-ℚ r)
            by
              ap
                ( λ z → mul-Commutative-Ring R z (complex-ℚ r))
                ( eq-mul-y ∙
                  inv
                    ( preserves-neg-hom-Ring ℤ-Ring ring-ℂ₀
                      ( hom-ring-complex-ℤ)))
          ＝ complex-ℚ q
            by
              inv (preserves-mul-hom-Ring ring-ℚ ring-ℂ₀ hom-ring-complex-ℚ)
```

## 節点

```agda
  eq-eq-node-auxiliary-ℂ :
    (L : ℕ) (a b a' b' : Fin (succ-ℕ L)) →
    node-auxiliary-ℂ L β a b ＝ node-auxiliary-ℂ L β a' b' →
    (a ＝ a') × (b ＝ b')
  eq-eq-node-auxiliary-ℂ L a b a' b' e =
    ( eq-coordinate a a' (pr1 K)) , (eq-coordinate b b' (pr2 K))
    where
    A : Fin (succ-ℕ L) → ℤ
    A a = int-ℕ (nat-Fin (succ-ℕ L) a)

    sub-ℤ : ℤ → ℤ → ℤ
    sub-ℤ = right-subtraction-Commutative-Ring ℤ-Commutative-Ring

    sub-ℂ : ℂ lzero → ℂ lzero → ℂ lzero
    sub-ℂ = right-subtraction-Commutative-Ring R

    eq-coordinate :
      (u v : Fin (succ-ℕ L)) → sub-ℤ (A u) (A v) ＝ zero-ℤ → u ＝ v
    eq-coordinate u v p =
      is-injective-nat-Fin (succ-ℕ L)
        ( is-injective-int-ℕ
          ( eq-is-zero-right-subtraction-Ab
            ( ab-Commutative-Ring ℤ-Commutative-Ring)
            ( p)))

    eq-zero :
      add-Commutative-Ring R
        ( complex-ℤ (sub-ℤ (A a) (A a')))
        ( mul-Commutative-Ring R (complex-ℤ (sub-ℤ (A b) (A b'))) β) ＝
      zero-Commutative-Ring R
    eq-zero =
      equational-reasoning
        add-Commutative-Ring R
          ( complex-ℤ (sub-ℤ (A a) (A a')))
          ( mul-Commutative-Ring R (complex-ℤ (sub-ℤ (A b) (A b'))) β)
        ＝ add-Commutative-Ring R
            ( sub-ℂ (complex-ℤ (A a)) (complex-ℤ (A a')))
            ( mul-Commutative-Ring R
              ( sub-ℂ (complex-ℤ (A b)) (complex-ℤ (A b')))
              ( β))
          by
            ap-add-Commutative-Ring R
              ( preserves-right-subtraction-complex-ℤ (A a) (A a'))
              ( ap
                ( λ z → mul-Commutative-Ring R z β)
                ( preserves-right-subtraction-complex-ℤ (A b) (A b')))
        ＝ add-Commutative-Ring R
            ( sub-ℂ (complex-ℤ (A a)) (complex-ℤ (A a')))
            ( sub-ℂ
              ( mul-Commutative-Ring R (complex-ℤ (A b)) β)
              ( mul-Commutative-Ring R (complex-ℤ (A b')) β))
          by
            ap
              ( add-Commutative-Ring R _)
              ( right-distributive-mul-right-subtraction-Commutative-Ring R
                ( _)
                ( _)
                ( β))
        ＝ sub-ℂ
            ( node-auxiliary-ℂ L β a b)
            ( node-auxiliary-ℂ L β a' b')
          by inv (interchange-add-right-subtraction-Commutative-Ring R _ _ _ _)
        ＝ zero-Commutative-Ring R
          by
            is-zero-right-subtraction-eq-Ab (ab-Commutative-Ring R) e

    K :
      ( sub-ℤ (A a) (A a') ＝ zero-ℤ) × (sub-ℤ (A b) (A b') ＝ zero-ℤ)
    K = is-zero-linear-form-irrational-ℂ _ _ eq-zero

  neq-node-auxiliary-ℂ :
    (L : ℕ) (a b a' b' : Fin (succ-ℕ L)) →
    ¬ ((a , b) ＝ (a' , b')) →
    ¬ (node-auxiliary-ℂ L β a b ＝ node-auxiliary-ℂ L β a' b')
  neq-node-auxiliary-ℂ L a b a' b' n e =
    n (eq-pair (pr1 K) (pr2 K))
    where
    K = eq-eq-node-auxiliary-ℂ L a b a' b' e
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（$x + y\beta = 0$ と $\beta \notin \mathbb{Q}$ から $x = y = 0$ という初等的な議論）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/multiplicative-group-of-rational-numbers`（`is-invertible-element-ring-is-nonzero-ℚ`），
  `elementary-number-theory/rational-numbers`（`rational-ℤ`，`numerator-ℚ`），
  `real-numbers/rational-real-numbers`（`is-injective-real-ℚ`，`real-ℤ`），
  `ring-theory/homomorphisms-rings`（`preserves-…-hom-Ring`），
  `commutative-algebra/commutative-rings`（`interchange-add-right-subtraction-Commutative-Ring`，
  `right-distributive-mul-right-subtraction-Commutative-Ring`），
  `group-theory/abelian-groups`（`unique-right-neg-Ab`，`eq-is-zero-right-subtraction-Ab`）．
- `GelfondSchneider.Transcendence.Complex.Evaluation`（`hom-ring-complex-ℤ`）．
