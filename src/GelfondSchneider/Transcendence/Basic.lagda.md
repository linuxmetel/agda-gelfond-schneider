# 独立と従属，肯定形

`GelfondSchneider.Transcendence.Definitions` の代数的独立・従属・強い独立のあいだの関係を示す．
多項式の等号の決定可能性（`GelfondSchneider.Polynomials.DecidableEquality`）を使う．

```agda
module GelfondSchneider.Transcendence.Basic where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation
open import foundation.propositions
open import foundation.propositional-truncations
open import foundation.existential-quantification
open import foundation.logical-equivalences

open import elementary-number-theory.natural-numbers

open import commutative-algebra.heyting-fields

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Polynomials.DecidableEquality
```

</details>

## 独立と従属

- 独立 ⇒ ¬従属：従属の証拠 $(f, f \neq 0, f(a) = 0)$ があれば，独立性から $f = 0$ となり矛盾．
  目標が命題（空型）なので ∃ を外してよい．
- ¬従属 ⇒ 独立：$f(a) = 0$ とする．$f = 0$ かどうかは決定可能
  （`has-decidable-equality-integer-polynomial`）．$f \neq 0$ なら $f$ が従属の証拠になり矛盾．

```agda
module _
  {l : Level} (F : Heyting-Field l)
  where

  not-dependent-is-algebraically-independent-Heyting-Field :
    (n : ℕ) (a : Fin n → type-Heyting-Field F) →
    type-Prop (is-algebraically-independent-prop-Heyting-Field F n a) →
    ¬ (type-Prop (is-algebraically-dependent-prop-Heyting-Field F n a))
  not-dependent-is-algebraically-independent-Heyting-Field n a H =
    map-universal-property-trunc-Prop empty-Prop
      ( λ (f , f≠0 , f[a]=0) → f≠0 (H f f[a]=0))

  is-algebraically-independent-not-dependent-Heyting-Field :
    (n : ℕ) (a : Fin n → type-Heyting-Field F) →
    ¬ (type-Prop (is-algebraically-dependent-prop-Heyting-Field F n a)) →
    type-Prop (is-algebraically-independent-prop-Heyting-Field F n a)
  is-algebraically-independent-not-dependent-Heyting-Field n a nD f f[a]=0
    with has-decidable-equality-integer-polynomial n f (zero-integer-polynomial n)
  ... | inl f=0 = f=0
  ... | inr f≠0 = ex-falso (nD (intro-exists f (f≠0 , f[a]=0)))

  is-algebraically-independent-iff-not-dependent :
    (n : ℕ) (a : Fin n → type-Heyting-Field F) →
    type-Prop (is-algebraically-independent-prop-Heyting-Field F n a) ↔
    ¬ (type-Prop (is-algebraically-dependent-prop-Heyting-Field F n a))
  pr1 (is-algebraically-independent-iff-not-dependent n a) =
    not-dependent-is-algebraically-independent-Heyting-Field n a
  pr2 (is-algebraically-independent-iff-not-dependent n a) =
    is-algebraically-independent-not-dependent-Heyting-Field n a
```

## 強い独立 ⇒ 独立

$f(a) = 0$ とする．$f = 0$ かどうかを決定し，$f \neq 0$ なら強い独立性から $f(a) \mathrel{\#} 0$，
つまり $0 \mathrel{\#} 0$ となり，アパートネスの反反射性（`antirefl-apart-Heyting-Field`）に反する．

```agda
  is-algebraically-independent-is-strongly-independent :
    (n : ℕ) (a : Fin n → type-Heyting-Field F) →
    type-Prop (is-strongly-algebraically-independent-prop-Heyting-Field F n a) →
    type-Prop (is-algebraically-independent-prop-Heyting-Field F n a)
  is-algebraically-independent-is-strongly-independent n a S f f[a]=0
    with has-decidable-equality-integer-polynomial n f (zero-integer-polynomial n)
  ... | inl f=0 = f=0
  ... | inr f≠0 =
    ex-falso
      ( antirefl-apart-Heyting-Field F
        ( zero-Heyting-Field F)
        ( tr
          ( λ x → apart-Heyting-Field F x (zero-Heyting-Field F))
          ( f[a]=0)
          ( S f f≠0)))
```

## 参考文献

- agda-unimath, *Heyting fields*,
  https://unimath.github.io/agda-unimath/commutative-algebra.heyting-fields.html
  （ソース `commutative-algebra/heyting-fields.lagda.md` の
  「Invertibility of `x - y` is a tight apartness relation」節を読んだ）
  — `apart-Heyting-Field` と `antirefl-apart-Heyting-Field`．
  `is-algebraically-independent-is-strongly-independent` で使用．
- 証明そのもの（決定可能な等号による場合分け，∃ の除去）は自前の構成で，特定の文献には依っていない．
