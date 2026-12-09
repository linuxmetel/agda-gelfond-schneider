# Heyting field の準同型と超越性

Heyting field の準同型は単射であり，代数的独立を保ち，かつ反映する．強い代数的独立も保つ．

方針：準同型 $\varphi$ について $\varphi(f(a)) = f(\varphi \circ a)$（値の写像との可換性）を補題として示し，単射性と組み合わせる．
可換性の補題は `GelfondSchneider.Transcendence.Homomorphisms.EvaluationCommutes` にある．

```agda
module GelfondSchneider.Transcendence.Homomorphisms where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.action-on-identifications-binary-functions
open import foundation.transport-along-identifications
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.injective-maps
open import foundation.logical-equivalences
open import foundation.propositions

open import elementary-number-theory.natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.homomorphisms-heyting-fields

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Transcendence.Homomorphisms.EvaluationCommutes
```

</details>

## 準同型の写像

`hom-Heyting-Field` は可換環の準同型として定義されている．その下の写像を取り出す．

```agda
module _
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2)
  where

  map-hom-Heyting-Field' :
    hom-Heyting-Field F G → type-Heyting-Field F → type-Heyting-Field G
  map-hom-Heyting-Field' =
    map-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
```

## 準同型は差を保つ

```agda
module _
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2)
  (φ : hom-Heyting-Field F G)
  where

  preserves-diff-hom-Heyting-Field :
    (x y : type-Heyting-Field F) →
    map-hom-Heyting-Field' F G φ (diff-Heyting-Field F x y) ＝
    diff-Heyting-Field G
      ( map-hom-Heyting-Field' F G φ x)
      ( map-hom-Heyting-Field' F G φ y)
  preserves-diff-hom-Heyting-Field x y =
    ( preserves-add-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
      ( φ)) ∙
    ( ap
      ( add-Heyting-Field G (map-hom-Heyting-Field' F G φ x))
      ( preserves-neg-hom-Commutative-Ring
        ( commutative-ring-Heyting-Field F)
        ( commutative-ring-Heyting-Field G)
        ( φ)))

  preserves-apart-hom-Heyting-Field :
    (x y : type-Heyting-Field F) →
    apart-Heyting-Field F x y →
    apart-Heyting-Field G
      ( map-hom-Heyting-Field' F G φ x)
      ( map-hom-Heyting-Field' F G φ y)
  preserves-apart-hom-Heyting-Field x y H =
    tr
      ( is-invertible-element-Heyting-Field G)
      ( preserves-diff-hom-Heyting-Field x y)
      ( preserves-invertible-elements-hom-Commutative-Ring
        ( commutative-ring-Heyting-Field F)
        ( commutative-ring-Heyting-Field G)
        ( φ)
        ( H))
```

## 単射性

$\varphi(x) = \varphi(y)$ とする．$x - y$ が可逆なら $\varphi(x) \mathrel{\#} \varphi(y) = \varphi(x)$ となり，アパートネスの非反射性に反する．
よって $x - y$ は可逆でなく，Heyting field の公理から $x - y = 0$．

```agda
  abstract
    is-injective-map-hom-Heyting-Field :
      is-injective (map-hom-Heyting-Field' F G φ)
    is-injective-map-hom-Heyting-Field {x} {y} p =
      eq-is-zero-diff-Heyting-Field F x y
        ( is-zero-is-not-invertible-element-Heyting-Field F
          ( diff-Heyting-Field F x y)
          ( λ H →
            antirefl-apart-Heyting-Field G
              ( map-hom-Heyting-Field' F G φ x)
              ( tr
                ( apart-Heyting-Field G (map-hom-Heyting-Field' F G φ x))
                ( inv p)
                ( preserves-apart-hom-Heyting-Field x y H))))

is-injective-hom-Heyting-Field :
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2) →
  (φ : hom-Heyting-Field F G) → is-injective (map-hom-Heyting-Field' F G φ)
is-injective-hom-Heyting-Field F G φ =
  is-injective-map-hom-Heyting-Field F G φ
```

## 多項式の値との可換性（Heyting field の場合）

```agda
module _
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2)
  (φ : hom-Heyting-Field F G)
  where

  preserves-ev-integer-polynomial-hom-Heyting-Field :
    (n : ℕ) (a : Fin n → type-Heyting-Field F) (f : integer-polynomial n) →
    map-hom-Heyting-Field' F G φ (ev-integer-polynomial-Heyting-Field F n a f) ＝
    ev-integer-polynomial-Heyting-Field G n (map-hom-Heyting-Field' F G φ ∘ a) f
  preserves-ev-integer-polynomial-hom-Heyting-Field =
    preserves-ev-integer-polynomial-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
      ( φ)

  preserves-zero-hom-Heyting-Field :
    map-hom-Heyting-Field' F G φ (zero-Heyting-Field F) ＝ zero-Heyting-Field G
  preserves-zero-hom-Heyting-Field =
    preserves-zero-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
      ( φ)
```

## 代数的独立の保存と反映

```agda
preserves-reflects-algebraic-independence-hom-Heyting-Field :
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2) →
  (φ : hom-Heyting-Field F G) (n : ℕ) (a : Fin n → type-Heyting-Field F) →
  type-Prop (is-algebraically-independent-prop-Heyting-Field F n a) ↔
  type-Prop
    ( is-algebraically-independent-prop-Heyting-Field G n
      ( map-hom-Heyting-Field' F G φ ∘ a))
pr1 (preserves-reflects-algebraic-independence-hom-Heyting-Field F G φ n a)
  I f p =
  I f
    ( is-injective-hom-Heyting-Field F G φ
      ( ( preserves-ev-integer-polynomial-hom-Heyting-Field F G φ n a f) ∙
        ( p ∙ inv (preserves-zero-hom-Heyting-Field F G φ))))
pr2 (preserves-reflects-algebraic-independence-hom-Heyting-Field F G φ n a)
  I f p =
  I f
    ( ( inv (preserves-ev-integer-polynomial-hom-Heyting-Field F G φ n a f)) ∙
      ( ( ap (map-hom-Heyting-Field' F G φ) p) ∙
        ( preserves-zero-hom-Heyting-Field F G φ)))
```

## 強い代数的独立の保存

```agda
preserves-strong-algebraic-independence-hom-Heyting-Field :
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2) →
  (φ : hom-Heyting-Field F G) (n : ℕ) (a : Fin n → type-Heyting-Field F) →
  type-Prop (is-strongly-algebraically-independent-prop-Heyting-Field F n a) →
  type-Prop
    ( is-strongly-algebraically-independent-prop-Heyting-Field G n
      ( map-hom-Heyting-Field' F G φ ∘ a))
preserves-strong-algebraic-independence-hom-Heyting-Field F G φ n a I f K =
  tr
    ( λ z → apart-Heyting-Field G z (zero-Heyting-Field G))
    ( preserves-ev-integer-polynomial-hom-Heyting-Field F G φ n a f)
    ( tr
      ( apart-Heyting-Field G
        ( map-hom-Heyting-Field' F G φ
          ( ev-integer-polynomial-Heyting-Field F n a f)))
      ( preserves-zero-hom-Heyting-Field F G φ)
      ( preserves-apart-hom-Heyting-Field F G φ _ _ (I f K)))
```

## 参考文献

- agda-unimath, *Homomorphisms of Heyting fields*,
  https://unimath.github.io/agda-unimath/commutative-algebra.homomorphisms-heyting-fields.html
  — `hom-Heyting-Field` は可換環の準同型として定義されている（`map-hom-Heyting-Field'`）．

- agda-unimath, *Heyting fields*,
  https://unimath.github.io/agda-unimath/commutative-algebra.heyting-fields.html
  （ソースを読んだ）— `is-zero-is-not-invertible-element-Heyting-Field`（可逆でない元は 0），
  `eq-is-zero-diff-Heyting-Field`，`antirefl-apart-Heyting-Field`（アパートネスは差の可逆性で，非反射的）．
  `is-injective-map-hom-Heyting-Field` で使用．
- agda-unimath, *Homomorphisms of commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.homomorphisms-commutative-rings.html
  （ソースを読んだ）— `preserves-invertible-elements-hom-Commutative-Ring`，`preserves-add-…`，`preserves-neg-…`．
  `preserves-apart-hom-Heyting-Field` で使用．
- 単射性・独立性の保存の議論の組み立ては自前の構成で，特定の文献には依っていない．
  体の準同型が単射であることの構成的な版の一般論：R. Mines, F. Richman, W. Ruitenburg,
  *A Course in Constructive Algebra*（未確認）．
