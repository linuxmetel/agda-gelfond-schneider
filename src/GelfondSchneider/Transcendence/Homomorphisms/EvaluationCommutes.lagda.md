# 環準同型と多項式の値の可換性

可換環の準同型 $\varphi : R \to S$ と整数係数多項式 $f \in \mathbb{Z}[x_1, \ldots, x_n]$，点 $a : \mathrm{Fin}\,n \to R$ について

$$
\varphi(f(a)) = f(\varphi \circ a)
$$

を示す（`preserves-ev-integer-polynomial-hom-Commutative-Ring`）．

途中で次を示す．

- 環準同型は有限和を保つ（`preserves-sum-hom-Commutative-Ring`）．
- 一変数の場合：係数写像 $f : T \to R$，$g : T \to S$ が $\varphi \circ f \sim g$ を満たすなら，
  $\varphi(\mathrm{ev}(f_* p, x)) = \mathrm{ev}(g_* p, \varphi(x))$（`preserves-ev-map-polynomial-hom-Commutative-Ring`）．

```agda
module
  GelfondSchneider.Transcendence.Homomorphisms.EvaluationCommutes
  where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.propositional-truncations
open import foundation.sets

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.ring-of-integers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.polynomials-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.MapCoefficients
open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Sums.Homomorphisms
```

</details>

## 環準同型は有限和を保つ

証明は共通の層の `preserves-sum-fin-sequence-hom-Commutative-Ring`（`GelfondSchneider.Sums.Homomorphisms`）にある．
ここでは，これまでの名前で参照できるようにしておく．

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (φ : hom-Commutative-Ring R S)
  where

  preserves-sum-hom-Commutative-Ring :
    (n : ℕ) (u : Fin n → type-Commutative-Ring R) →
    map-hom-Commutative-Ring R S φ (sum-fin-sequence-type-Commutative-Ring R n u) ＝
    sum-fin-sequence-type-Commutative-Ring S n (map-hom-Commutative-Ring R S φ ∘ u)
  preserves-sum-hom-Commutative-Ring =
    preserves-sum-fin-sequence-hom-Commutative-Ring R S φ
```

## 一変数の場合：係数写像と値

```agda
module _
  {l0 l1 l2 : Level}
  (T : Commutative-Ring l0) (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (φ : hom-Commutative-Ring R S)
  (f : type-Commutative-Ring T → type-Commutative-Ring R)
  (f0 : f (zero-Commutative-Ring T) ＝ zero-Commutative-Ring R)
  (g : type-Commutative-Ring T → type-Commutative-Ring S)
  (g0 : g (zero-Commutative-Ring T) ＝ zero-Commutative-Ring S)
  (H : (t : type-Commutative-Ring T) → map-hom-Commutative-Ring R S φ (f t) ＝ g t)
  where

  preserves-ev-map-polynomial-hom-Commutative-Ring :
    (p : polynomial-Commutative-Ring T) (x : type-Commutative-Ring R) →
    map-hom-Commutative-Ring R S φ
      ( ev-polynomial-Commutative-Ring R
        ( map-polynomial-Commutative-Ring T R f f0 p)
        ( x)) ＝
    ev-polynomial-Commutative-Ring S
      ( map-polynomial-Commutative-Ring T S g g0 p)
      ( map-hom-Commutative-Ring R S φ x)
  preserves-ev-map-polynomial-hom-Commutative-Ring
    p@(formal-power-series-coefficients-Commutative-Semiring c , K) x =
    apply-universal-property-trunc-Prop K
      ( Id-Prop (set-Commutative-Ring S) _ _)
      ( λ (N , B) →
        ( ap
          ( map-hom-Commutative-Ring R S φ)
          ( eq-ev-polynomial-degree-bound-Commutative-Semiring
            ( map-polynomial-Commutative-Ring T R f f0 p)
            ( x)
            ( N)
            ( preserves-degree-bound-map-formal-power-series-Commutative-Ring
              T R f f0 (formal-power-series-coefficients-Commutative-Semiring c)
              N B))) ∙
        ( ( preserves-sum-hom-Commutative-Ring R S φ N _) ∙
          ( ( htpy-sum-fin-sequence-type-Commutative-Ring S N
              ( λ k →
                ( preserves-mul-hom-Commutative-Ring R S φ) ∙
                ( ap-mul-Commutative-Ring S
                  ( H (c (nat-Fin N k)))
                  ( preserves-powers-hom-Commutative-Ring R S φ
                    ( nat-Fin N k)
                    ( x))))) ∙
            ( inv
              ( eq-ev-polynomial-degree-bound-Commutative-Semiring
                ( map-polynomial-Commutative-Ring T S g g0 p)
                ( map-hom-Commutative-Ring R S φ x)
                ( N)
                ( preserves-degree-bound-map-formal-power-series-Commutative-Ring
                  T S g g0
                  ( formal-power-series-coefficients-Commutative-Semiring c)
                  N B))))))
```

## 多変数の場合

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (φ : hom-Commutative-Ring R S)
  where

  preserves-ev-integer-polynomial-hom-Commutative-Ring :
    (n : ℕ) (a : Fin n → type-Commutative-Ring R) (f : integer-polynomial n) →
    map-hom-Commutative-Ring R S φ (ev-integer-polynomial R n a f) ＝
    ev-integer-polynomial S n (map-hom-Commutative-Ring R S φ ∘ a) f
  preserves-ev-integer-polynomial-hom-Commutative-Ring zero-ℕ a k =
    inv
      ( htpy-initial-hom-Ring
        ( ring-Commutative-Ring S)
        ( comp-hom-Ring ℤ-Ring
          ( ring-Commutative-Ring R)
          ( ring-Commutative-Ring S)
          ( φ)
          ( initial-hom-Ring (ring-Commutative-Ring R)))
        ( k))
  preserves-ev-integer-polynomial-hom-Commutative-Ring (succ-ℕ n) a p =
    preserves-ev-map-polynomial-hom-Commutative-Ring
      ( integer-polynomial-Commutative-Ring n) R S φ
      ( ev-integer-polynomial R n (a ∘ inl))
      ( ev-zero-integer-polynomial R n (a ∘ inl))
      ( ev-integer-polynomial S n (map-hom-Commutative-Ring R S φ ∘ (a ∘ inl)))
      ( ev-zero-integer-polynomial S n
        ( map-hom-Commutative-Ring R S φ ∘ (a ∘ inl)))
      ( preserves-ev-integer-polynomial-hom-Commutative-Ring n (a ∘ inl))
      ( p)
      ( a (inr star))
```

## 参考文献

- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  （ソース `commutative-algebra/polynomials-commutative-semirings.lagda.md` の「Evaluation of polynomials」節を読んだ）
  — `ev-polynomial-Commutative-Semiring` は次数の上界 $N$ での有限和として定義され，
  `eq-ev-polynomial-degree-bound-Commutative-Semiring` で有限和に書き換えられる．
  `preserves-ev-map-polynomial-hom-Commutative-Ring` で使用．
- agda-unimath, *Products of finite sequences of elements in monoids*,
  https://unimath.github.io/agda-unimath/group-theory.products-of-finite-sequences-of-elements-monoids.html
  （ソースの定義部を読んだ）— 有限和が `Fin (n+1) = Fin n + 1` に沿った再帰で定義されていること．
  `preserves-sum-hom-Commutative-Ring` の帰納法で使用（帰納法の証明は `GelfondSchneider.Sums.Homomorphisms` に移した）．
- agda-unimath, *The ring of integers*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.ring-of-integers.html
  （ソースを読んだ）— `htpy-initial-hom-Ring`（ℤ からの環準同型の一意性）．$n = 0$ の場合に使用．
- agda-unimath, *Homomorphisms of commutative rings* / *Powers of elements in commutative rings*
  （ソースを読んだ）— `preserves-add-…`，`preserves-mul-…`，`preserves-powers-hom-Commutative-Ring`．
- 補題の組み立て（係数写像と準同型の可換性，変数の数についての帰納法）は自前の構成で，特定の文献には依っていない．
