# 複素数の絶対値の性質

unimath の `magnitude-ℂ`（$\lvert a + bi \rvert = \sqrt{a^2 + b^2}$）について，
unimath にまだない性質をまとめる．

- $\lvert \operatorname{Re} u \rvert \leq \lvert u \rvert$，$\lvert \operatorname{Im} u \rvert \leq \lvert u \rvert$，
  $\lvert u \rvert \leq \lvert \operatorname{Re} u \rvert + \lvert \operatorname{Im} u \rvert$
- 共役の絶対値，$\operatorname{Re}(u \bar v) \leq \lvert u \rvert \lvert v \rvert$
- 三角不等式 $\lvert u + v \rvert \leq \lvert u \rvert + \lvert v \rvert$

三角不等式は，$\lvert u + v \rvert^2 = \lvert u \rvert^2 + 2 \operatorname{Re}(u \bar{v}) + \lvert v \rvert^2$
と $\operatorname{Re}(u \bar{v}) \leq \lvert u \bar{v} \rvert = \lvert u \rvert \lvert v \rvert$ から示す．

`Analysis/Exponential/Existence`，`…/Uniqueness`，`…/Addition` で使う補題を，ここに一つにまとめてある．

```agda
module GelfondSchneider.Analysis.Magnitude where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.binary-transport
open import foundation.transport-along-identifications

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.negation-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.squares-real-numbers
open import real-numbers.square-roots-nonnegative-real-numbers
open import real-numbers.rational-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.conjugation-complex-numbers
open import complex-numbers.magnitude-complex-numbers
```

</details>

## 実部・虚部と絶対値

```agda
abstract
  leq-abs-re-magnitude-ℂ :
    {l : Level} (u : ℂ l) → leq-ℝ (abs-ℝ (re-ℂ u)) (magnitude-ℂ u)
  leq-abs-re-magnitude-ℂ (a , b) =
    tr
      ( λ x → leq-ℝ x (magnitude-ℂ (a , b)))
      ( inv (eq-abs-sqrt-square-ℝ a))
      ( preserves-leq-sqrt-ℝ⁰⁺
        ( nonnegative-square-ℝ a)
        ( nonnegative-squared-magnitude-ℂ (a , b))
        ( leq-left-add-real-ℝ⁰⁺ (square-ℝ a) (nonnegative-square-ℝ b)))

  leq-abs-im-magnitude-ℂ :
    {l : Level} (u : ℂ l) → leq-ℝ (abs-ℝ (im-ℂ u)) (magnitude-ℂ u)
  leq-abs-im-magnitude-ℂ (a , b) =
    tr
      ( λ x → leq-ℝ x (magnitude-ℂ (a , b)))
      ( inv (eq-abs-sqrt-square-ℝ b))
      ( preserves-leq-sqrt-ℝ⁰⁺
        ( nonnegative-square-ℝ b)
        ( nonnegative-squared-magnitude-ℂ (a , b))
        ( leq-right-add-real-ℝ⁰⁺ (square-ℝ b) (nonnegative-square-ℝ a)))

  leq-re-magnitude-ℂ :
    {l : Level} (u : ℂ l) → leq-ℝ (re-ℂ u) (magnitude-ℂ u)
  leq-re-magnitude-ℂ u =
    transitive-leq-ℝ
      ( re-ℂ u)
      ( abs-ℝ (re-ℂ u))
      ( magnitude-ℂ u)
      ( leq-abs-re-magnitude-ℂ u)
      ( leq-abs-ℝ (re-ℂ u))

  is-nonnegative-magnitude-ℂ :
    {l : Level} (u : ℂ l) → is-nonnegative-ℝ (magnitude-ℂ u)
  is-nonnegative-magnitude-ℂ u =
    is-nonnegative-real-ℝ⁰⁺ (nonnegative-magnitude-ℂ u)

  square-magnitude-ℂ :
    {l : Level} (u : ℂ l) →
    square-ℝ (magnitude-ℂ u) ＝ squared-magnitude-ℂ u
  square-magnitude-ℂ u =
    ap real-ℝ⁰⁺ (is-section-square-ℝ⁰⁺ (nonnegative-squared-magnitude-ℂ u))

  leq-magnitude-add-abs-re-im-ℂ :
    {l : Level} (w : ℂ l) →
    leq-ℝ (magnitude-ℂ w) (abs-ℝ (re-ℂ w) +ℝ abs-ℝ (im-ℂ w))
  leq-magnitude-add-abs-re-im-ℂ (a , b) =
    let
      s = add-ℝ⁰⁺ (nonnegative-abs-ℝ a) (nonnegative-abs-ℝ b)
      c =
        mul-ℝ⁰⁺
          ( nonnegative-real-ℕ 2)
          ( mul-ℝ⁰⁺ (nonnegative-abs-ℝ a) (nonnegative-abs-ℝ b))
    in
      transitive-leq-ℝ _ (real-sqrt-ℝ⁰⁺ (nonnegative-square-ℝ (real-ℝ⁰⁺ s))) _
        ( leq-eq-ℝ
          ( inv (eq-abs-sqrt-square-ℝ (real-ℝ⁰⁺ s)) ∙ abs-real-ℝ⁰⁺ s))
        ( preserves-leq-sqrt-ℝ⁰⁺ _ _
          ( transitive-leq-ℝ _ _ _
            ( leq-eq-ℝ
              ( inv
                ( ( square-add-ℝ (abs-ℝ a) (abs-ℝ b)) ∙
                  ( ap-add-ℝ
                    ( ap-add-ℝ (square-abs-ℝ a) refl)
                    ( square-abs-ℝ b)))))
            ( preserves-leq-add-ℝ
              ( leq-left-add-real-ℝ⁰⁺ (square-ℝ a) c)
              ( refl-leq-ℝ (square-ℝ b)))))
```

## 共役の絶対値

```agda
abstract
  magnitude-conjugate-ℂ :
    {l : Level} (u : ℂ l) → magnitude-ℂ (conjugate-ℂ u) ＝ magnitude-ℂ u
  magnitude-conjugate-ℂ (a , b) =
    ap real-sqrt-ℝ⁰⁺ (eq-ℝ⁰⁺ _ _ (ap-add-ℝ refl (square-neg-ℝ b)))

  re-mul-conjugate-ℂ :
    {l1 l2 : Level} (u : ℂ l1) (v : ℂ l2) →
    re-ℂ (u *ℂ conjugate-ℂ v) ＝
    (re-ℂ u *ℝ re-ℂ v) +ℝ (im-ℂ u *ℝ im-ℂ v)
  re-mul-conjugate-ℂ (a , b) (c , d) =
    ap-add-ℝ
      ( refl)
      ( ap neg-ℝ (right-negative-law-mul-ℝ b d) ∙ neg-neg-ℝ (b *ℝ d))

  leq-add-mul-magnitude-ℂ :
    {l1 l2 : Level} (u : ℂ l1) (v : ℂ l2) →
    leq-ℝ
      ( (re-ℂ u *ℝ re-ℂ v) +ℝ (im-ℂ u *ℝ im-ℂ v))
      ( magnitude-ℂ u *ℝ magnitude-ℂ v)
  leq-add-mul-magnitude-ℂ u v =
    binary-tr leq-ℝ
      ( re-mul-conjugate-ℂ u v)
      ( ( distributive-magnitude-mul-ℂ u (conjugate-ℂ v)) ∙
        ( ap-mul-ℝ refl (magnitude-conjugate-ℂ v)))
      ( leq-re-magnitude-ℂ (u *ℂ conjugate-ℂ v))
```

## 三角不等式

```agda
abstract
  triangle-inequality-magnitude-ℂ :
    {l : Level} (u v : ℂ l) →
    leq-ℝ (magnitude-ℂ (u +ℂ v)) (magnitude-ℂ u +ℝ magnitude-ℂ v)
  triangle-inequality-magnitude-ℂ u@(a , b) v@(c , d) =
    reflects-leq-square-ℝ⁰⁺
      ( nonnegative-magnitude-ℂ (u +ℂ v))
      ( nonnegative-magnitude-ℂ u +ℝ⁰⁺ nonnegative-magnitude-ℂ v)
      ( binary-tr leq-ℝ
        ( inv P)
        ( Q)
        ( preserves-leq-right-add-ℝ
          ( square-ℝ c +ℝ square-ℝ d)
          ( _)
          ( _)
          ( preserves-leq-left-add-ℝ
            ( square-ℝ a +ℝ square-ℝ b)
            ( _)
            ( _)
            ( preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ 2)
              ( leq-add-mul-magnitude-ℂ u v)))))
    where
    two : ℝ lzero
    two = real-ℕ 2
    P :
      square-ℝ (magnitude-ℂ (u +ℂ v)) ＝
      ( (square-ℝ a +ℝ square-ℝ b) +ℝ (two *ℝ ((a *ℝ c) +ℝ (b *ℝ d)))) +ℝ
      ( square-ℝ c +ℝ square-ℝ d)
    P =
      equational-reasoning
        square-ℝ (magnitude-ℂ (u +ℂ v))
        ＝ square-ℝ (a +ℝ c) +ℝ square-ℝ (b +ℝ d)
          by square-magnitude-ℂ (u +ℂ v)
        ＝ ( (square-ℝ a +ℝ two *ℝ (a *ℝ c)) +ℝ square-ℝ c) +ℝ
          ( (square-ℝ b +ℝ two *ℝ (b *ℝ d)) +ℝ square-ℝ d)
          by ap-add-ℝ (square-add-ℝ a c) (square-add-ℝ b d)
        ＝ ( (square-ℝ a +ℝ two *ℝ (a *ℝ c)) +ℝ
            ( square-ℝ b +ℝ two *ℝ (b *ℝ d))) +ℝ
          ( square-ℝ c +ℝ square-ℝ d)
          by interchange-law-add-add-ℝ _ _ _ _
        ＝ ( (square-ℝ a +ℝ square-ℝ b) +ℝ
            ( two *ℝ (a *ℝ c) +ℝ two *ℝ (b *ℝ d))) +ℝ
          ( square-ℝ c +ℝ square-ℝ d)
          by ap-add-ℝ (interchange-law-add-add-ℝ _ _ _ _) refl
        ＝ ( (square-ℝ a +ℝ square-ℝ b) +ℝ
            ( two *ℝ ((a *ℝ c) +ℝ (b *ℝ d)))) +ℝ
          ( square-ℝ c +ℝ square-ℝ d)
          by
            ap-add-ℝ
              ( ap-add-ℝ refl (inv (left-distributive-mul-add-ℝ _ _ _)))
              ( refl)
    Q :
      ( (square-ℝ a +ℝ square-ℝ b) +ℝ
        ( two *ℝ (magnitude-ℂ u *ℝ magnitude-ℂ v))) +ℝ
      ( square-ℝ c +ℝ square-ℝ d) ＝
      square-ℝ (magnitude-ℂ u +ℝ magnitude-ℂ v)
    Q =
      ( ap-add-ℝ
        ( ap-add-ℝ (inv (square-magnitude-ℂ u)) refl)
        ( inv (square-magnitude-ℂ v))) ∙
      ( inv (square-add-ℝ (magnitude-ℂ u) (magnitude-ℂ v)))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（三角不等式の標準的な証明：
  $\lvert u + v\rvert^2 = \lvert u\rvert^2 + 2\operatorname{Re}(u\bar v) + \lvert v\rvert^2$）．
- agda-unimath, *The magnitude of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.magnitude-complex-numbers.html
  （ソース `complex-numbers/magnitude-complex-numbers.lagda.md`）
  — 絶対値の定義（$\sqrt{a^2+b^2}$）と `distributive-magnitude-mul-ℂ`（積の絶対値）．
- agda-unimath, *The absolute value of real numbers*
  — `eq-abs-sqrt-square-ℝ`（$\lvert x\rvert = \sqrt{x^2}$）．`leq-abs-re-magnitude-ℂ` などで使った．
- agda-unimath, *Square roots of nonnegative real numbers* — `preserves-leq-sqrt-ℝ⁰⁺`．
