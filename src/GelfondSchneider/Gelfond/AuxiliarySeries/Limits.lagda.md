# 複素数列の極限と指数函数の性質

`GelfondSchneider.Gelfond.AuxiliarySeries` の補助．

- 極限（`is-limit-magnitude-sequence-ℂ`，`Analysis.Exponential.Uniqueness` と同じ $\varepsilon$–$N$ 形）について：
  各点で等しい列への移し替え，和，定数倍，有限和（`is-limit-sum-fin-sequence-ℂ`）．
- 指数函数 $E$（`is-exponential-function-ℂ E`）について：
  $E(0) = 1$（`eq-zero-exponential-function-ℂ`），$E(n x) = E(x)^n$（`power-exponential-function-ℂ`），
  $E((a + b\beta)(h\lambda)) = E(\lambda)^{ah} E(\beta\lambda)^{bh}$（`node-exponential-function-ℂ`）．
- 指数函数の項について：$(k+1)\,t_{k+1}(\rho) = \rho\, t_k(\rho)$（`derivative-term-exp-ℂ`）．
- $\mathbb{N} \to \mathbb{C}$（`complex-ℕ`）が和と積を保つこと．

```agda
module GelfondSchneider.Gelfond.AuxiliarySeries.Limits where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.function-extensionality
open import foundation.propositions
open import foundation.existential-quantification
open import foundation.dependent-products-propositions
open import foundation.empty-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.ring-of-rational-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.addition-positive-rational-numbers
open import elementary-number-theory.multiplication-positive-rational-numbers
open import elementary-number-theory.multiplicative-group-of-positive-rational-numbers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.raising-universe-levels-real-numbers
open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Analysis.Exponential.Uniqueness
open import GelfondSchneider.Analysis.Exponential.Addition
open import GelfondSchneider.Analysis.Exponential.Addition.Binomial
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
  using (ℂ₀ ; ℝ₀ ; magnitude-zero-ℂ₀)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
  using (mul-succ-inverse-factorial-ℚ ; inverse-factorial-zero-ℚ)
```

</details>

## 記法

```agda
zero-ℂ₀ : ℂ lzero
zero-ℂ₀ = zero-Commutative-Ring ℂ₀

one-ℂ₀ : ℂ lzero
one-ℂ₀ = one-Commutative-Ring ℂ₀

eventually-close-prop-sequence-ℂ :
  (ℕ → ℂ lzero) → ℂ lzero → ℚ⁺ → Prop lzero
eventually-close-prop-sequence-ℂ s w ε =
  ∃ ℕ
    ( λ N →
      Π-Prop ℕ
        ( λ n →
          hom-Prop
            ( leq-ℕ-Prop N n)
            ( leq-prop-ℝ
              ( magnitude-ℂ (add-ℂ w (neg-ℂ (s n))))
              ( real-ℚ⁺ ε))))

abstract
  leq-zero-real-ℚ⁺ :
    (ε : ℚ⁺) → leq-ℝ (zero-Commutative-Ring ℝ₀) (real-ℚ⁺ ε)
  leq-zero-real-ℚ⁺ ε =
    tr
      ( λ t → leq-ℝ t (real-ℚ⁺ ε))
      ( eq-raise-ℝ zero-ℝ)
      ( leq-le-ℝ (is-positive-real-ℚ⁺ ε))

  leq-magnitude-diff-self-ℂ :
    (w : ℂ lzero) (ε : ℚ⁺) →
    leq-ℝ (magnitude-ℂ (add-ℂ w (neg-ℂ w))) (real-ℚ⁺ ε)
  leq-magnitude-diff-self-ℂ w ε =
    tr
      ( λ t → leq-ℝ t (real-ℚ⁺ ε))
      ( inv
        ( ( ap magnitude-ℂ (right-inverse-law-add-Commutative-Ring ℂ₀ w)) ∙
          ( magnitude-zero-ℂ₀)))
      ( leq-zero-real-ℚ⁺ ε)
```

## 極限の基本的な性質

```agda
abstract
  is-limit-htpy-sequence-ℂ :
    (s t : ℕ → ℂ lzero) (w : ℂ lzero) → ((n : ℕ) → s n ＝ t n) →
    is-limit-magnitude-sequence-ℂ s w → is-limit-magnitude-sequence-ℂ t w
  is-limit-htpy-sequence-ℂ s t w H =
    tr (λ u → is-limit-magnitude-sequence-ℂ u w) (eq-htpy H)

  is-limit-constant-sequence-ℂ :
    (w : ℂ lzero) → is-limit-magnitude-sequence-ℂ (λ _ → w) w
  is-limit-constant-sequence-ℂ w ε =
    intro-exists 0 (λ n _ → leq-magnitude-diff-self-ℂ w ε)

  is-limit-add-sequence-ℂ :
    (s t : ℕ → ℂ lzero) (v w : ℂ lzero) →
    is-limit-magnitude-sequence-ℂ s v → is-limit-magnitude-sequence-ℂ t w →
    is-limit-magnitude-sequence-ℂ
      ( λ n → add-ℂ (s n) (t n))
      ( add-ℂ v w)
  is-limit-add-sequence-ℂ s t v w H K ε =
    elim-exists
      ( eventually-close-prop-sequence-ℂ _ _ ε)
      ( λ N HN →
        elim-exists
          ( eventually-close-prop-sequence-ℂ _ _ ε)
          ( λ M KM →
            intro-exists (N +ℕ M)
              ( λ n p →
                transitive-leq-ℝ _ _ _
                  ( leq-eq-ℝ eq-ε)
                  ( transitive-leq-ℝ _ _ _
                    ( preserves-leq-add-ℝ
                      ( HN n
                        ( transitive-leq-ℕ N (N +ℕ M) n p (leq-add-ℕ N M)))
                      ( KM n
                        ( transitive-leq-ℕ M (N +ℕ M) n p (leq-add-ℕ' M N))))
                    ( tr
                      ( λ u →
                        leq-ℝ (magnitude-ℂ u)
                          ( magnitude-ℂ (add-ℂ v (neg-ℂ (s n))) +ℝ
                            magnitude-ℂ (add-ℂ w (neg-ℂ (t n)))))
                      ( inv
                        ( ( ap
                            ( add-ℂ (add-ℂ v w))
                            ( distributive-neg-add-Commutative-Ring ℂ₀
                              ( s n)
                              ( t n))) ∙
                          ( interchange-add-add-Commutative-Ring ℂ₀
                            v w (neg-ℂ (s n)) (neg-ℂ (t n)))))
                      ( triangle-inequality-magnitude-ℂ
                        ( add-ℂ v (neg-ℂ (s n)))
                        ( add-ℂ w (neg-ℂ (t n))))))))
          ( K δ'))
      ( H δ)
    where
    δ δ' : ℚ⁺
    δ = left-summand-split-ℚ⁺ ε
    δ' = right-summand-split-ℚ⁺ ε
    eq-ε : real-ℚ⁺ δ +ℝ real-ℚ⁺ δ' ＝ real-ℚ⁺ ε
    eq-ε =
      ( add-real-ℚ _ _) ∙
      ( ap (λ q → real-ℚ (rational-ℚ⁺ q)) (eq-add-split-ℚ⁺ ε))

  is-limit-left-mul-sequence-ℂ :
    (c : ℂ lzero) (s : ℕ → ℂ lzero) (v : ℂ lzero) →
    is-limit-magnitude-sequence-ℂ s v →
    is-limit-magnitude-sequence-ℂ (λ n → mul-ℂ c (s n)) (mul-ℂ c v)
  is-limit-left-mul-sequence-ℂ c s v H ε =
    elim-exists
      ( eventually-close-prop-sequence-ℂ _ _ ε)
      ( λ q c<q →
        elim-exists
          ( eventually-close-prop-sequence-ℂ _ _ ε)
          ( λ N HN →
            intro-exists N
              ( λ n p →
                transitive-leq-ℝ _ _ _
                  ( tr
                    ( leq-ℝ (real-ℚ⁺ (δ q) *ℝ magnitude-ℂ c))
                    ( ( mul-real-ℚ _ _) ∙
                      ( ap real-ℚ (is-section-right-div-ℚ⁺ q (rational-ℚ⁺ ε))))
                    ( preserves-leq-left-mul-ℝ⁰⁺
                      ( nonnegative-real-ℚ⁺ (δ q))
                      ( leq-le-ℝ c<q)))
                  ( transitive-leq-ℝ _ _ _
                    ( leq-eq-ℝ (commutative-mul-ℝ _ _))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-left-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ c)
                        ( HN n p))
                      ( leq-eq-ℝ
                        ( ( ap magnitude-ℂ
                            ( inv
                              ( left-distributive-mul-right-subtraction-Commutative-Ring
                                ℂ₀ c v (s n)))) ∙
                          ( distributive-magnitude-mul-ℂ c _)))))))
          ( H (δ q)))
      ( exists-greater-positive-rational-ℝ (magnitude-ℂ c))
    where
    δ : ℚ⁺ → ℚ⁺
    δ q = ε *ℚ⁺ inv-ℚ⁺ q

  is-limit-sum-fin-sequence-ℂ :
    (m : ℕ) (s : Fin m → ℕ → ℂ lzero) (v : Fin m → ℂ lzero) →
    ((i : Fin m) → is-limit-magnitude-sequence-ℂ (s i) (v i)) →
    is-limit-magnitude-sequence-ℂ
      ( λ n → sum-fin-sequence-type-Commutative-Ring ℂ₀ m (λ i → s i n))
      ( sum-fin-sequence-type-Commutative-Ring ℂ₀ m v)
  is-limit-sum-fin-sequence-ℂ zero-ℕ s v H =
    is-limit-constant-sequence-ℂ zero-ℂ₀
  is-limit-sum-fin-sequence-ℂ (succ-ℕ m) s v H =
    is-limit-add-sequence-ℂ _ _ _ _
      ( is-limit-sum-fin-sequence-ℂ m
        ( λ i → s (inl-Fin m i))
        ( λ i → v (inl-Fin m i))
        ( λ i → H (inl-Fin m i)))
      ( H (neg-one-Fin m))
```

## $\mathbb{N} \to \mathbb{C}$

```agda
hom-ring-complex-ℤ' : hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀)
hom-ring-complex-ℤ' =
  comp-hom-Ring ℤ-Ring
    ( ring-Commutative-Ring ℝ₀)
    ( ring-Commutative-Ring ℂ₀)
    ( hom-ring-complex-ℝ lzero)
    ( comp-hom-Ring ℤ-Ring ring-ℚ
      ( ring-Commutative-Ring ℝ₀)
      ( hom-ring-real-ℚ)
      ( hom-ring-rational-ℤ))

abstract
  eq-zero-complex-ℕ : complex-ℕ 0 ＝ zero-ℂ₀
  eq-zero-complex-ℕ =
    preserves-zero-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀) hom-ring-complex-ℤ'

  eq-succ-complex-ℕ :
    (n : ℕ) → complex-ℕ (succ-ℕ n) ＝ add-ℂ (complex-ℕ n) one-ℂ₀
  eq-succ-complex-ℕ n =
    ( ap
      ( map-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀) hom-ring-complex-ℤ')
      ( inv (add-int-ℕ n 1))) ∙
    ( preserves-add-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀) hom-ring-complex-ℤ') ∙
    ( ap
      ( add-ℂ (complex-ℕ n))
      ( preserves-one-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀)
        hom-ring-complex-ℤ'))

  mul-complex-ℕ :
    (m n : ℕ) → complex-ℕ (m *ℕ n) ＝ mul-ℂ (complex-ℕ m) (complex-ℕ n)
  mul-complex-ℕ m n =
    ( ap
      ( map-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀) hom-ring-complex-ℤ')
      ( inv (mul-int-ℕ m n))) ∙
    ( preserves-mul-hom-Ring ℤ-Ring (ring-Commutative-Ring ℂ₀) hom-ring-complex-ℤ')
```

## 指数函数の項

```agda
abstract
  derivative-term-exp-ℂ :
    (ρ : ℂ lzero) (k : ℕ) →
    mul-ℂ (complex-ℕ (succ-ℕ k)) (term-exp-ℂ ρ (succ-ℕ k)) ＝
    mul-ℂ ρ (term-exp-ℂ ρ k)
  derivative-term-exp-ℂ ρ k =
    ( inv (associative-mul-Commutative-Ring ℂ₀ _ _ _)) ∙
    ( ap-mul-Commutative-Ring ℂ₀
      ( ( inv
          ( preserves-mul-hom-Commutative-Ring
            commutative-ring-ℚ ℂ₀ hom-complex-ℚ)) ∙
        ( ap map-complex-ℚ (mul-succ-inverse-factorial-ℚ k)))
      ( ( power-succ-Commutative-Ring ℂ₀ k ρ) ∙
        ( commutative-mul-Commutative-Ring ℂ₀ _ ρ))) ∙
    ( left-swap-mul-Commutative-Ring ℂ₀ _ ρ _)

  mul-power-term-exp-ℂ :
    (ρ z : ℂ lzero) (k : ℕ) →
    mul-ℂ (term-exp-ℂ ρ k) (power-Commutative-Ring ℂ₀ k z) ＝
    term-exp-ℂ (mul-ℂ ρ z) k
  mul-power-term-exp-ℂ ρ z k =
    ( associative-mul-Commutative-Ring ℂ₀ _ _ _) ∙
    ( ap
      ( mul-ℂ (inverse-factorial-ℂ k))
      ( inv (distributive-power-mul-Commutative-Ring ℂ₀ k ρ z)))

  term-exp-zero-ℂ : (k : ℕ) → term-exp-ℂ zero-ℂ₀ (succ-ℕ k) ＝ zero-ℂ₀
  term-exp-zero-ℂ k =
    ( ap
      ( mul-ℂ (inverse-factorial-ℂ (succ-ℕ k)))
      ( ( power-succ-Commutative-Ring ℂ₀ k zero-ℂ₀) ∙
        ( right-zero-law-mul-Commutative-Ring ℂ₀ _))) ∙
    ( right-zero-law-mul-Commutative-Ring ℂ₀ _)

  inverse-factorial-zero-ℂ : inverse-factorial-ℂ 0 ＝ one-ℂ₀
  inverse-factorial-zero-ℂ =
    ( ap map-complex-ℚ inverse-factorial-zero-ℚ) ∙
    ( preserves-one-hom-Commutative-Ring commutative-ring-ℚ ℂ₀ hom-complex-ℚ)

  sum-term-exp-zero-ℂ :
    (N : ℕ) →
    sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ N) (term-exp-ℂ zero-ℂ₀) ＝ one-ℂ₀
  sum-term-exp-zero-ℂ zero-ℕ =
    ( left-unit-law-add-Commutative-Ring ℂ₀ _) ∙
    ( right-unit-law-mul-Commutative-Ring ℂ₀ _) ∙
    ( inverse-factorial-zero-ℂ)
  sum-term-exp-zero-ℂ (succ-ℕ N) =
    ( ap-add-Commutative-Ring ℂ₀ (sum-term-exp-zero-ℂ N) (term-exp-zero-ℂ N)) ∙
    ( right-unit-law-add-Commutative-Ring ℂ₀ _)

  partial-sum-exp-zero-ℂ :
    (N : ℕ) → partial-sum-exp-ℂ zero-ℂ₀ (succ-ℕ N) ＝ one-ℂ₀
  partial-sum-exp-zero-ℂ N =
    ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ N)
      ( term-exp-ℂ zero-ℂ₀)) ∙
    ( sum-term-exp-zero-ℂ N)
```

## 指数函数の値

```agda
module _
  (E : ℂ lzero → ℂ lzero) (H : is-exponential-function-ℂ E)
  where

  abstract
    is-limit-partial-sum-exp-zero-ℂ :
      is-limit-magnitude-sequence-ℂ (partial-sum-exp-ℂ zero-ℂ₀) one-ℂ₀
    is-limit-partial-sum-exp-zero-ℂ ε =
      intro-exists 1 bound
      where
      bound :
        (n : ℕ) → leq-ℕ 1 n →
        leq-ℝ
          ( magnitude-ℂ (add-ℂ one-ℂ₀ (neg-ℂ (partial-sum-exp-ℂ zero-ℂ₀ n))))
          ( real-ℚ⁺ ε)
      bound zero-ℕ ()
      bound (succ-ℕ N) _ =
        tr
          ( λ u →
            leq-ℝ (magnitude-ℂ (add-ℂ one-ℂ₀ (neg-ℂ u))) (real-ℚ⁺ ε))
          ( inv (partial-sum-exp-zero-ℂ N))
          ( leq-magnitude-diff-self-ℂ one-ℂ₀ ε)

    eq-zero-exponential-function-ℂ : E zero-ℂ₀ ＝ one-ℂ₀
    eq-zero-exponential-function-ℂ =
      eq-limit-sequence-ℂ (partial-sum-exp-ℂ zero-ℂ₀) (E zero-ℂ₀) one-ℂ₀
        ( H zero-ℂ₀)
        ( is-limit-partial-sum-exp-zero-ℂ)

    power-exponential-function-ℂ :
      (n : ℕ) (x : ℂ lzero) →
      E (mul-ℂ (complex-ℕ n) x) ＝ power-Commutative-Ring ℂ₀ n (E x)
    power-exponential-function-ℂ zero-ℕ x =
      ( ap E
        ( ( ap (λ c → mul-ℂ c x) eq-zero-complex-ℕ) ∙
          ( left-zero-law-mul-Commutative-Ring ℂ₀ x))) ∙
      ( eq-zero-exponential-function-ℂ)
    power-exponential-function-ℂ (succ-ℕ n) x =
      ( ap E
        ( ( ap (λ c → mul-ℂ c x) (eq-succ-complex-ℕ n)) ∙
          ( right-distributive-mul-add-Commutative-Ring ℂ₀ _ _ x) ∙
          ( ap
            ( add-ℂ (mul-ℂ (complex-ℕ n) x))
            ( left-unit-law-mul-Commutative-Ring ℂ₀ x)))) ∙
      ( add-exponential-function-ℂ E H _ x) ∙
      ( ap (λ y → mul-ℂ y (E x)) (power-exponential-function-ℂ n x)) ∙
      ( inv (power-succ-Commutative-Ring ℂ₀ n (E x)))

    node-exponential-function-ℂ :
      (a b h : ℕ) (β λ' : ℂ lzero) →
      E ( mul-ℂ
          ( add-ℂ (complex-ℕ a) (mul-ℂ (complex-ℕ b) β))
          ( mul-ℂ (complex-ℕ h) λ')) ＝
      mul-ℂ
        ( power-Commutative-Ring ℂ₀ (a *ℕ h) (E λ'))
        ( power-Commutative-Ring ℂ₀ (b *ℕ h) (E (mul-ℂ β λ')))
    node-exponential-function-ℂ a b h β λ' =
      ( ap E
        ( ( right-distributive-mul-add-Commutative-Ring ℂ₀ _ _ _) ∙
          ( ap-add-Commutative-Ring ℂ₀
            ( ( inv (associative-mul-Commutative-Ring ℂ₀ _ _ _)) ∙
              ( ap (λ c → mul-ℂ c λ') (inv (mul-complex-ℕ a h))))
            ( ( interchange-mul-mul-Commutative-Ring ℂ₀ _ _ _ _) ∙
              ( ap
                ( λ c → mul-ℂ c (mul-ℂ β λ'))
                ( inv (mul-complex-ℕ b h))))))) ∙
      ( add-exponential-function-ℂ E H _ _) ∙
      ( ap-mul-Commutative-Ring ℂ₀
        ( power-exponential-function-ℂ (a *ℕ h) λ')
        ( power-exponential-function-ℂ (b *ℕ h) (mul-ℂ β λ')))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（極限の線形性，$E(0) = 1$，$E(nx) = E(x)^n$ は，
  $\varepsilon$–$N$ 形の定義と加法公式 `add-exponential-function-ℂ` からの標準的な議論）．
- 極限の一意性は `eq-limit-sequence-ℂ`（`GelfondSchneider.Analysis.Exponential.Uniqueness`）を，
  $\varepsilon$ の分け方は `GelfondSchneider.Analysis.Exponential.Addition` と同じく `exists-greater-positive-rational-ℝ` と `is-section-right-div-ℚ⁺` を使った．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/addition-positive-rational-numbers`（`split-ℚ⁺`，`eq-add-split-ℚ⁺`），
  `ring-theory/homomorphisms-rings`（`preserves-add-hom-Ring` など），
  `commutative-algebra/powers-of-elements-commutative-rings`（`distributive-power-mul-Commutative-Ring`）．
