# 和と準同型の交換

単位元と積を保つ写像 $f : M \to N$（モノイドの間）は，有限列の積を保つ：

$$
f\Big(\prod_{i < n} g(i)\Big) = \prod_{i < n} f(g(i))
$$

unimath の有限和（`sum-fin-sequence-type-Ab`，`sum-fin-sequence-type-Commutative-Ring`，
`sum-fin-sequence-ℝ`，`sum-fin-sequence-ℕ` など）は，すべて加法のモノイドでの
`product-fin-sequence-type-Monoid` に定義的に帰着する．
そこで，交換の補題は一度だけ（`preserves-product-fin-sequence-map-Monoid`）示し，
次のものはその特別な場合として得る．

- 可換モノイドの準同型，アーベル群の準同型
- 0 と和を保つ写像（可換半環・可換環の間），環準同型，Heyting 体の準同型
- 複素数の実部・虚部（`re-ℂ`，`im-ℂ`）
- 自然数から整数への埋め込み `int-ℕ`

```agda
module GelfondSchneider.Sums.Homomorphisms where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.equivalences
open import foundation.unit-type
open import foundation.coproduct-types
open import foundation.propositional-truncations
open import foundation.sets

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.monoid-of-natural-numbers-with-addition
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import group-theory.monoids
open import group-theory.commutative-monoids
open import group-theory.homomorphisms-commutative-monoids
open import group-theory.abelian-groups
open import group-theory.homomorphisms-abelian-groups
open import group-theory.products-of-finite-sequences-of-elements-monoids
open import group-theory.products-of-finite-sequences-of-elements-commutative-monoids
open import group-theory.sums-of-finite-sequences-of-elements-abelian-groups

open import ring-theory.rings
open import ring-theory.semirings

open import commutative-algebra.commutative-semirings
open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.homomorphisms-heyting-fields
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-semirings
open import commutative-algebra.sums-of-finite-families-of-elements-commutative-semirings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.large-additive-group-of-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import univalent-combinatorics.standard-finite-types
open import univalent-combinatorics.counting
open import univalent-combinatorics.finite-types
```

</details>

## 一般の場合：単位元と積を保つ写像

```agda
module _
  {l1 l2 : Level} (M : Monoid l1) (N : Monoid l2)
  (f : type-Monoid M → type-Monoid N)
  (f1 : f (unit-Monoid M) ＝ unit-Monoid N)
  (f* :
    (x y : type-Monoid M) → f (mul-Monoid M x y) ＝ mul-Monoid N (f x) (f y))
  where

  preserves-product-fin-sequence-map-Monoid :
    (n : ℕ) (g : Fin n → type-Monoid M) →
    f (product-fin-sequence-type-Monoid M n g) ＝
    product-fin-sequence-type-Monoid N n (f ∘ g)
  preserves-product-fin-sequence-map-Monoid zero-ℕ g = f1
  preserves-product-fin-sequence-map-Monoid (succ-ℕ n) g =
    ( f* _ _) ∙
    ( ap
      ( λ y → mul-Monoid N y (f (g (inr star))))
      ( preserves-product-fin-sequence-map-Monoid n (g ∘ inl-Fin n)))
```

## 可換モノイドとアーベル群の準同型

```agda
module _
  {l1 l2 : Level} (M : Commutative-Monoid l1) (N : Commutative-Monoid l2)
  (f : hom-Commutative-Monoid M N)
  where

  preserves-product-fin-sequence-hom-Commutative-Monoid :
    (n : ℕ) (g : Fin n → type-Commutative-Monoid M) →
    map-hom-Commutative-Monoid M N f
      ( product-fin-sequence-type-Commutative-Monoid M n g) ＝
    product-fin-sequence-type-Commutative-Monoid N n
      ( map-hom-Commutative-Monoid M N f ∘ g)
  preserves-product-fin-sequence-hom-Commutative-Monoid =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid M)
      ( monoid-Commutative-Monoid N)
      ( map-hom-Commutative-Monoid M N f)
      ( preserves-unit-hom-Commutative-Monoid M N f)
      ( λ x y → preserves-mul-hom-Commutative-Monoid M N f)

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2)
  (f : type-Ab A → type-Ab B)
  (f0 : f (zero-Ab A) ＝ zero-Ab B)
  (f+ : (x y : type-Ab A) → f (add-Ab A x y) ＝ add-Ab B (f x) (f y))
  where

  preserves-sum-fin-sequence-additive-map-Ab :
    (n : ℕ) (g : Fin n → type-Ab A) →
    f (sum-fin-sequence-type-Ab A n g) ＝ sum-fin-sequence-type-Ab B n (f ∘ g)
  preserves-sum-fin-sequence-additive-map-Ab =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid (commutative-monoid-Ab A))
      ( monoid-Commutative-Monoid (commutative-monoid-Ab B))
      ( f)
      ( f0)
      ( f+)

module _
  {l1 l2 : Level} (A : Ab l1) (B : Ab l2) (f : hom-Ab A B)
  where

  preserves-sum-fin-sequence-hom-Ab :
    (n : ℕ) (g : Fin n → type-Ab A) →
    map-hom-Ab A B f (sum-fin-sequence-type-Ab A n g) ＝
    sum-fin-sequence-type-Ab B n (map-hom-Ab A B f ∘ g)
  preserves-sum-fin-sequence-hom-Ab =
    preserves-sum-fin-sequence-additive-map-Ab A B
      ( map-hom-Ab A B f)
      ( preserves-zero-hom-Ab A B f)
      ( λ x y → preserves-add-hom-Ab A B f)
```

## 可換半環・可換環の間の，0 と和を保つ写像

$f$ が環準同型である必要はない（$0$ と和を保てばよい）．
有限型で添字付けた和（`sum-count-…`，`sum-finite-…`）についても示す．

```agda
module _
  {l1 l2 : Level}
  (R : Commutative-Semiring l1) (S : Commutative-Semiring l2)
  (f : type-Commutative-Semiring R → type-Commutative-Semiring S)
  (f0 : f (zero-Commutative-Semiring R) ＝ zero-Commutative-Semiring S)
  (f+ :
    (x y : type-Commutative-Semiring R) →
    f (add-Commutative-Semiring R x y) ＝
    add-Commutative-Semiring S (f x) (f y))
  where

  preserves-sum-fin-sequence-additive-map-Commutative-Semiring :
    (n : ℕ) (g : Fin n → type-Commutative-Semiring R) →
    f (sum-fin-sequence-type-Commutative-Semiring R n g) ＝
    sum-fin-sequence-type-Commutative-Semiring S n (f ∘ g)
  preserves-sum-fin-sequence-additive-map-Commutative-Semiring =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Commutative-Semiring R)))
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Commutative-Semiring S)))
      ( f)
      ( f0)
      ( f+)

  preserves-sum-count-additive-map-Commutative-Semiring :
    {l3 : Level} (A : UU l3) (c : count A)
    (g : A → type-Commutative-Semiring R) →
    f (sum-count-Commutative-Semiring R A c g) ＝
    sum-count-Commutative-Semiring S A c (f ∘ g)
  preserves-sum-count-additive-map-Commutative-Semiring A (n , e) g =
    preserves-sum-fin-sequence-additive-map-Commutative-Semiring n
      ( g ∘ map-equiv e)

  preserves-sum-finite-additive-map-Commutative-Semiring :
    {l3 : Level} (A : Finite-Type l3)
    (g : type-Finite-Type A → type-Commutative-Semiring R) →
    f (sum-finite-Commutative-Semiring R A g) ＝
    sum-finite-Commutative-Semiring S A (f ∘ g)
  preserves-sum-finite-additive-map-Commutative-Semiring A g =
    apply-universal-property-trunc-Prop
      ( is-finite-type-Finite-Type A)
      ( Id-Prop
        ( set-Commutative-Semiring S)
        ( f (sum-finite-Commutative-Semiring R A g))
        ( sum-finite-Commutative-Semiring S A (f ∘ g)))
      ( λ c →
        ( ap f (eq-sum-finite-sum-count-Commutative-Semiring R A c g)) ∙
        ( preserves-sum-count-additive-map-Commutative-Semiring
          ( type-Finite-Type A)
          ( c)
          ( g)) ∙
        ( inv (eq-sum-finite-sum-count-Commutative-Semiring S A c (f ∘ g))))

module _
  {l1 l2 : Level}
  (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (f : type-Commutative-Ring R → type-Commutative-Ring S)
  (f0 : f (zero-Commutative-Ring R) ＝ zero-Commutative-Ring S)
  (f+ :
    (x y : type-Commutative-Ring R) →
    f (add-Commutative-Ring R x y) ＝ add-Commutative-Ring S (f x) (f y))
  where

  preserves-sum-fin-sequence-additive-map-Commutative-Ring :
    (n : ℕ) (g : Fin n → type-Commutative-Ring R) →
    f (sum-fin-sequence-type-Commutative-Ring R n g) ＝
    sum-fin-sequence-type-Commutative-Ring S n (f ∘ g)
  preserves-sum-fin-sequence-additive-map-Commutative-Ring =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Ring (ring-Commutative-Ring R))))
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Ring (ring-Commutative-Ring S))))
      ( f)
      ( f0)
      ( f+)
```

## 環準同型と Heyting 体の準同型

```agda
module _
  {l1 l2 : Level} (R : Commutative-Ring l1) (S : Commutative-Ring l2)
  (φ : hom-Commutative-Ring R S)
  where

  preserves-sum-fin-sequence-hom-Commutative-Ring :
    (n : ℕ) (g : Fin n → type-Commutative-Ring R) →
    map-hom-Commutative-Ring R S φ
      ( sum-fin-sequence-type-Commutative-Ring R n g) ＝
    sum-fin-sequence-type-Commutative-Ring S n
      ( map-hom-Commutative-Ring R S φ ∘ g)
  preserves-sum-fin-sequence-hom-Commutative-Ring =
    preserves-sum-fin-sequence-additive-map-Commutative-Ring R S
      ( map-hom-Commutative-Ring R S φ)
      ( preserves-zero-hom-Commutative-Ring R S φ)
      ( λ x y → preserves-add-hom-Commutative-Ring R S φ)

module _
  {l1 l2 : Level} (F : Heyting-Field l1) (G : Heyting-Field l2)
  (φ : hom-Heyting-Field F G)
  where

  preserves-sum-fin-sequence-hom-Heyting-Field :
    (n : ℕ) (g : Fin n → type-Heyting-Field F) →
    map-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
      ( φ)
      ( sum-fin-sequence-type-Commutative-Ring
        ( commutative-ring-Heyting-Field F) n g) ＝
    sum-fin-sequence-type-Commutative-Ring
      ( commutative-ring-Heyting-Field G)
      ( n)
      ( map-hom-Commutative-Ring
        ( commutative-ring-Heyting-Field F)
        ( commutative-ring-Heyting-Field G)
        ( φ) ∘
        g)
  preserves-sum-fin-sequence-hom-Heyting-Field =
    preserves-sum-fin-sequence-hom-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( commutative-ring-Heyting-Field G)
      ( φ)
```

## 複素数の実部・虚部

$\operatorname{Re}$ と $\operatorname{Im}$ は，$\mathbb{C}$ の和から $\mathbb{R}$ の和（`sum-fin-sequence-ℝ`）への
写像として，定義的に $0$ と和を保つ．

```agda
module _
  {l : Level}
  where

  re-sum-fin-sequence-ℂ :
    (n : ℕ) (f : Fin n → ℂ l) →
    re-ℂ (sum-fin-sequence-type-Commutative-Ring (commutative-ring-ℂ l) n f) ＝
    sum-fin-sequence-ℝ n (re-ℂ ∘ f)
  re-sum-fin-sequence-ℂ =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Ring (ring-Commutative-Ring (commutative-ring-ℂ l)))))
      ( monoid-Commutative-Monoid (commutative-monoid-Ab (ab-add-ℝ l)))
      ( re-ℂ)
      ( refl)
      ( λ x y → refl)

  im-sum-fin-sequence-ℂ :
    (n : ℕ) (f : Fin n → ℂ l) →
    im-ℂ (sum-fin-sequence-type-Commutative-Ring (commutative-ring-ℂ l) n f) ＝
    sum-fin-sequence-ℝ n (im-ℂ ∘ f)
  im-sum-fin-sequence-ℂ =
    preserves-product-fin-sequence-map-Monoid
      ( monoid-Commutative-Monoid
        ( additive-commutative-monoid-Semiring
          ( semiring-Ring (ring-Commutative-Ring (commutative-ring-ℂ l)))))
      ( monoid-Commutative-Monoid (commutative-monoid-Ab (ab-add-ℝ l)))
      ( im-ℂ)
      ( refl)
      ( λ x y → refl)
```

## 自然数の和を整数に埋め込む

```agda
int-sum-fin-sequence-ℕ-ℤ :
  (n : ℕ) (f : Fin n → ℕ) →
  int-ℕ (sum-fin-sequence-ℕ n f) ＝
  sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring n (int-ℕ ∘ f)
int-sum-fin-sequence-ℕ-ℤ =
  preserves-product-fin-sequence-map-Monoid
    ( ℕ-Monoid)
    ( monoid-Commutative-Monoid
      ( additive-commutative-monoid-Semiring
        ( semiring-Ring (ring-Commutative-Ring ℤ-Commutative-Ring))))
    ( int-ℕ)
    ( refl)
    ( λ x y → inv (add-int-ℕ x y))
```

## 参考文献

- agda-unimath, *Products of finite sequences of elements in monoids*,
  https://unimath.github.io/agda-unimath/group-theory.products-of-finite-sequences-of-elements-monoids.html
  （ソース `group-theory/products-of-finite-sequences-of-elements-monoids.lagda.md`）
  — `product-fin-sequence-type-Monoid` が `Fin (n+1) = Fin n + 1` に沿った再帰で定義されていること．
  `preserves-product-fin-sequence-map-Monoid` の帰納法で使った．
- agda-unimath, *Sums of finite sequences of elements in abelian groups* / *… in semirings* / *… in rings* /
  *… in commutative rings* / *Sums of finite sequences of natural numbers* / *Sums of finite sequences of real numbers*
  — それぞれの和が，加法の可換モノイドでの
  `product-fin-sequence-type-Commutative-Monoid` として定義されていること．各インスタンスを一般の場合に帰着させるのに使った．
- agda-unimath, *Sums of finite families of elements in commutative semirings*
  — `eq-sum-finite-sum-count-Commutative-Semiring`
  （`preserves-sum-finite-additive-map-Commutative-Semiring`）．
- agda-unimath, *Homomorphisms of abelian groups* / *… of commutative monoids* / *… of Heyting fields*
  — 準同型の成分（`preserves-add-hom-Ab` など）と，
  Heyting 体の準同型が下にある可換環の準同型であること．
- agda-unimath, *Addition on the integers* — `add-int-ℕ`（`int-sum-fin-sequence-ℕ-ℤ`）．
- 証明そのもの（項数についての帰納法）は自前の構成で，特定の文献には依っていない．
  `Polynomials.Evaluation`，`Transcendence.Homomorphisms`，`Analysis.Exponential.Existence`，`Combinatorics.Siegel`
  で使う補題をここにまとめた．
