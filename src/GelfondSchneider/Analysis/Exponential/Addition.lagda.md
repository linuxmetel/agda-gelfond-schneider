# 複素指数函数の加法公式

`is-exponential-function-ℂ` を満たす任意の $E$ について $E(z + w) = E(z)E(w)$ を示す．
一意性（`GelfondSchneider.Analysis.Exponential.Uniqueness`）は使わない．

方針：二項定理で部分和の積 $S_n(z) S_n(w)$ と $S_n(z + w)$ を比べ，差が $0$ に収束することを明示的な評価で示す（Cauchy 積）．

## 証明の流れ

$A = E(z)$，$B = E(w)$，$C = E(z+w)$，$\rho = \lvert z\rvert + \lvert w\rvert$，$D = E(\rho)$ とし，
$a_n, b_n, c_n, d_n$ をそれぞれの部分和とする．補助モジュール
`Addition.CauchyProduct` の評価 $\lvert a_n b_n - c_n\rvert \leq \lvert d_{2n} - d_n\rvert$ から，

$$
\lvert C - AB\rvert
\leq \lvert C - c_n\rvert + \lvert d_{2n} - d_n\rvert + \lvert a_n\rvert\lvert b_n - B\rvert + \lvert a_n - A\rvert\lvert B\rvert
\leq \delta K
$$

（$\lvert A - a_n\rvert \leq 1$ と，各誤差が $\delta$ 以下になる $n$ をとる．$K = 4 + \lvert A\rvert + \lvert B\rvert$）．
$K < q$ となる $q \in \mathbb{Q}^+$ をとり $\delta = \varepsilon / q$ とすれば $\lvert C - AB\rvert \leq \varepsilon$．
$\varepsilon$ は任意なので $C = AB$．

補助モジュール：

- `Addition.Sums`：$\mathbb{N}$ で添字づけた有限和と，二重和の並べ替え
- `Addition.Magnitude`：$\lvert\operatorname{Re} u\rvert \leq \lvert u\rvert$ と三角不等式
- `Addition.Binomial`：$t_k(u+v) = \sum_{i \leq k} t_i(u)\,t_{k-i}(v)$
- `Addition.CauchyProduct`：上の評価

```agda
module GelfondSchneider.Analysis.Exponential.Addition where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.propositional-truncations
open import foundation.existential-quantification

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.positive-rational-numbers
open import elementary-number-theory.multiplication-positive-rational-numbers
open import elementary-number-theory.multiplicative-group-of-positive-rational-numbers

open import commutative-algebra.commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.zero-real-numbers
open import real-numbers.saturation-inequality-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Exponential.Addition.Magnitude
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
```

</details>

## 距離 $\lvert u - v\rvert$ の性質

```agda
dist-ℂ : ℂ lzero → ℂ lzero → ℝ lzero
dist-ℂ u v = magnitude-ℂ (add-ℂ u (neg-ℂ v))

abstract
  symmetric-dist-ℂ : (u v : ℂ lzero) → dist-ℂ u v ＝ dist-ℂ v u
  symmetric-dist-ℂ u v =
    ( inv (magnitude-neg-ℂ (add-ℂ u (neg-ℂ v)))) ∙
    ( ap magnitude-ℂ
      ( ( distributive-neg-add-Commutative-Ring ℂ₀ u (neg-ℂ v)) ∙
        ( ap (add-ℂ (neg-ℂ u)) (neg-neg-Commutative-Ring ℂ₀ v)) ∙
        ( commutative-add-Commutative-Ring ℂ₀ (neg-ℂ u) v)))

  triangle-dist-ℂ :
    (u v x : ℂ lzero) →
    leq-ℝ (dist-ℂ u x) (dist-ℂ u v +ℝ dist-ℂ v x)
  triangle-dist-ℂ u v x =
    tr
      ( λ t → leq-ℝ (magnitude-ℂ t) (dist-ℂ u v +ℝ dist-ℂ v x))
      ( add-right-subtraction-Commutative-Ring ℂ₀ u v x)
      ( triangle-inequality-magnitude-ℂ
        ( add-ℂ u (neg-ℂ v))
        ( add-ℂ v (neg-ℂ x)))

  leq-magnitude-dist-ℂ :
    (a A : ℂ lzero) →
    leq-ℝ (magnitude-ℂ a) (magnitude-ℂ A +ℝ dist-ℂ a A)
  leq-magnitude-dist-ℂ a A =
    tr
      ( λ t → leq-ℝ (magnitude-ℂ t) (magnitude-ℂ A +ℝ dist-ℂ a A))
      ( ( left-swap-add-Commutative-Ring ℂ₀ A a (neg-ℂ A)) ∙
        ( ap (add-ℂ a) (right-inverse-law-add-Commutative-Ring ℂ₀ A)) ∙
        ( right-unit-law-add-Commutative-Ring ℂ₀ a))
      ( triangle-inequality-magnitude-ℂ A (add-ℂ a (neg-ℂ A)))

  dist-mul-ℂ :
    (a b A B : ℂ lzero) →
    leq-ℝ
      ( dist-ℂ (mul-ℂ a b) (mul-ℂ A B))
      ( magnitude-ℂ a *ℝ dist-ℂ b B +ℝ dist-ℂ a A *ℝ magnitude-ℂ B)
  dist-mul-ℂ a b A B =
    binary-tr leq-ℝ
      ( ap magnitude-ℂ
        ( ( ap-add-Commutative-Ring ℂ₀
            ( left-distributive-mul-right-subtraction-Commutative-Ring ℂ₀
              a b B)
            ( right-distributive-mul-right-subtraction-Commutative-Ring ℂ₀
              a A B)) ∙
          ( add-right-subtraction-Commutative-Ring ℂ₀
            ( mul-ℂ a b)
            ( mul-ℂ a B)
            ( mul-ℂ A B))))
      ( ap-add-ℝ
        ( distributive-magnitude-mul-ℂ a _)
        ( distributive-magnitude-mul-ℂ _ B))
      ( triangle-inequality-magnitude-ℂ
        ( mul-ℂ a (add-ℂ b (neg-ℂ B)))
        ( mul-ℂ (add-ℂ a (neg-ℂ A)) B))
```

### 距離が任意の $\varepsilon$ 以下なら等しい

```agda
abstract
  eq-leq-dist-ℂ :
    (u v : ℂ lzero) →
    ((ε : ℚ⁺) → leq-ℝ (dist-ℂ u v) (real-ℚ⁺ ε)) → u ＝ v
  eq-leq-dist-ℂ u v H =
    ( inv
      ( ( associative-add-Commutative-Ring ℂ₀ u (neg-ℂ v) v) ∙
        ( ap (add-ℂ u) (left-inverse-law-add-Commutative-Ring ℂ₀ v)) ∙
        ( right-unit-law-add-Commutative-Ring ℂ₀ u))) ∙
    ( ap (λ t → add-ℂ t v) eq-zero) ∙
    ( left-unit-law-add-Commutative-Ring ℂ₀ v)
    where
    d : ℂ lzero
    d = add-ℂ u (neg-ℂ v)
    leq-zero : leq-ℝ (magnitude-ℂ d) zero-ℝ
    leq-zero =
      saturated-leq-ℝ (magnitude-ℂ d) zero-ℝ
        ( λ ε →
          tr
            ( leq-ℝ (magnitude-ℂ d))
            ( inv (left-unit-law-add-ℝ (real-ℚ⁺ ε)))
            ( H ε))
    eq-zero : d ＝ zero-Commutative-Ring ℂ₀
    eq-zero =
      eq-ℂ
        ( eq-raise-zero-is-zero-ℝ
          ( is-zero-leq-zero-abs-ℝ (re-ℂ d)
            ( transitive-leq-ℝ
              ( abs-ℝ (re-ℂ d))
              ( magnitude-ℂ d)
              ( zero-ℝ)
              ( leq-zero)
              ( leq-abs-re-magnitude-ℂ d))))
        ( eq-raise-zero-is-zero-ℝ
          ( is-zero-leq-zero-abs-ℝ (im-ℂ d)
            ( transitive-leq-ℝ
              ( abs-ℝ (im-ℂ d))
              ( magnitude-ℂ d)
              ( zero-ℝ)
              ( leq-zero)
              ( leq-abs-im-magnitude-ℂ d))))
```

## 固定した $n$ での評価

```agda
module _
  (z w A B C D : ℂ lzero) (n : ℕ) (δ : ℚ⁺)
  where

  constant-add-exponential-function-ℂ : ℝ lzero
  constant-add-exponential-function-ℂ =
    one-ℝ +ℝ
    ( (one-ℝ +ℝ one-ℝ) +ℝ ((magnitude-ℂ A +ℝ one-ℝ) +ℝ magnitude-ℂ B))

  abstract
    bound-add-exponential-function-ℂ :
      leq-ℝ (dist-ℂ A (partial-sum-exp-ℂ z n)) one-ℝ →
      leq-ℝ (dist-ℂ A (partial-sum-exp-ℂ z n)) (real-ℚ⁺ δ) →
      leq-ℝ (dist-ℂ B (partial-sum-exp-ℂ w n)) (real-ℚ⁺ δ) →
      leq-ℝ (dist-ℂ C (partial-sum-exp-ℂ (add-ℂ z w) n)) (real-ℚ⁺ δ) →
      leq-ℝ
        ( dist-ℂ D (partial-sum-exp-ℂ (radius-cauchy-product-exp-ℂ z w) n))
        ( real-ℚ⁺ δ) →
      leq-ℝ
        ( dist-ℂ D
          ( partial-sum-exp-ℂ (radius-cauchy-product-exp-ℂ z w) (n +ℕ n)))
        ( real-ℚ⁺ δ) →
      leq-ℝ
        ( dist-ℂ C (mul-ℂ A B))
        ( real-ℚ⁺ δ *ℝ constant-add-exponential-function-ℂ)
    bound-add-exponential-function-ℂ hA1 hA hB hC hD1 hD2 =
      trans
        ( triangle-dist-ℂ C c (mul-ℂ A B))
        ( trans
          ( preserves-leq-left-add-ℝ
            ( dist-ℂ C c)
            ( _)
            ( _)
            ( triangle-dist-ℂ c (mul-ℂ a b) (mul-ℂ A B)))
          ( trans
            ( preserves-leq-add-ℝ
              ( hC)
              ( preserves-leq-add-ℝ
                ( trans
                  ( leq-eq-ℝ (symmetric-dist-ℂ c (mul-ℂ a b)))
                  ( trans
                    ( bound-cauchy-product-exp-ℂ z w n)
                    ( trans
                      ( triangle-dist-ℂ (d (n +ℕ n)) D (d n))
                      ( trans
                        ( leq-eq-ℝ
                          ( ap-add-ℝ (symmetric-dist-ℂ (d (n +ℕ n)) D) refl))
                        ( preserves-leq-add-ℝ hD2 hD1)))))
                ( trans
                  ( dist-mul-ℂ a b A B)
                  ( preserves-leq-add-ℝ
                    ( trans
                      ( preserves-leq-right-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ (add-ℂ b (neg-ℂ B)))
                        ( trans
                          ( leq-magnitude-dist-ℂ a A)
                          ( preserves-leq-left-add-ℝ
                            ( magnitude-ℂ A)
                            ( _)
                            ( _)
                            ( trans
                              ( leq-eq-ℝ (symmetric-dist-ℂ a A))
                              ( hA1)))))
                      ( preserves-leq-left-mul-ℝ⁰⁺
                        ( nonnegative-magnitude-ℂ A +ℝ⁰⁺ one-ℝ⁰⁺)
                        ( trans (leq-eq-ℝ (symmetric-dist-ℂ b B)) hB)))
                    ( preserves-leq-right-mul-ℝ⁰⁺
                      ( nonnegative-magnitude-ℂ B)
                      ( trans (leq-eq-ℝ (symmetric-dist-ℂ a A)) hA))))))
            ( leq-eq-ℝ eq-constant)))
      where
      a b c : ℂ lzero
      a = partial-sum-exp-ℂ z n
      b = partial-sum-exp-ℂ w n
      c = partial-sum-exp-ℂ (add-ℂ z w) n
      d : ℕ → ℂ lzero
      d = partial-sum-exp-ℂ (radius-cauchy-product-exp-ℂ z w)
      trans :
        {x y t : ℝ lzero} → leq-ℝ x y → leq-ℝ y t → leq-ℝ x t
      trans {x} {y} {t} p q = transitive-leq-ℝ x y t q p
      δℝ : ℝ lzero
      δℝ = real-ℚ⁺ δ
      eq-constant :
        δℝ +ℝ
        ( (δℝ +ℝ δℝ) +ℝ
          ( (magnitude-ℂ A +ℝ one-ℝ) *ℝ δℝ +ℝ δℝ *ℝ magnitude-ℂ B)) ＝
        δℝ *ℝ constant-add-exponential-function-ℂ
      eq-constant =
        inv
          ( ( left-distributive-mul-add-ℝ δℝ one-ℝ _) ∙
            ( ap-add-ℝ
              ( right-unit-law-mul-ℝ δℝ)
              ( ( left-distributive-mul-add-ℝ δℝ (one-ℝ +ℝ one-ℝ) _) ∙
                ( ap-add-ℝ
                  ( ( left-distributive-mul-add-ℝ δℝ one-ℝ one-ℝ) ∙
                    ( ap-add-ℝ
                      ( right-unit-law-mul-ℝ δℝ)
                      ( right-unit-law-mul-ℝ δℝ)))
                  ( ( left-distributive-mul-add-ℝ δℝ
                      ( magnitude-ℂ A +ℝ one-ℝ)
                      ( magnitude-ℂ B)) ∙
                    ( ap-add-ℝ (commutative-mul-ℝ δℝ _) refl))))))
```

## 加法公式

```agda
abstract
  add-exponential-function-ℂ :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (z w : ℂ lzero) → E (add-ℂ z w) ＝ mul-ℂ (E z) (E w)
  add-exponential-function-ℂ E H z w =
    eq-leq-dist-ℂ (E (add-ℂ z w)) (mul-ℂ (E z) (E w)) bound
    where
    ρ : ℂ lzero
    ρ = radius-cauchy-product-exp-ℂ z w
    K : ℝ lzero
    K = constant-add-exponential-function-ℂ z w (E z) (E w) (E (add-ℂ z w)) (E ρ) 0 one-ℚ⁺
    bound :
      (ε : ℚ⁺) →
      leq-ℝ (dist-ℂ (E (add-ℂ z w)) (mul-ℂ (E z) (E w))) (real-ℚ⁺ ε)
    bound ε =
      do
        (q , K<q) ← exists-greater-positive-rational-ℝ K
        let δ = ε *ℚ⁺ inv-ℚ⁺ q
        (NA1 , hA1) ← H z one-ℚ⁺
        (NA , hA) ← H z δ
        (NB , hB) ← H w δ
        (NC , hC) ← H (add-ℂ z w) δ
        (ND , hD) ← H ρ δ
        let n = NA1 +ℕ (NA +ℕ (NB +ℕ (NC +ℕ ND)))
        let
          m4 = NC +ℕ ND
          m3 = NB +ℕ m4
          m2 = NA +ℕ m3
          p2 : leq-ℕ m2 n
          p2 = leq-add-ℕ' m2 NA1
          p3 : leq-ℕ m3 n
          p3 = transitive-leq-ℕ m3 m2 n p2 (leq-add-ℕ' m3 NA)
          p4 : leq-ℕ m4 n
          p4 = transitive-leq-ℕ m4 m3 n p3 (leq-add-ℕ' m4 NB)
          p5 : leq-ℕ ND n
          p5 = transitive-leq-ℕ ND m4 n p4 (leq-add-ℕ' ND NC)
        transitive-leq-ℝ _
          ( real-ℚ⁺ δ *ℝ K)
          ( real-ℚ⁺ ε)
          ( tr
            ( leq-ℝ (real-ℚ⁺ δ *ℝ K))
            ( ( mul-real-ℚ _ _) ∙
              ( ap real-ℚ (is-section-right-div-ℚ⁺ q (rational-ℚ⁺ ε))))
            ( preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℚ⁺ δ)
              ( leq-le-ℝ K<q)))
          ( bound-add-exponential-function-ℂ
            z w (E z) (E w) (E (add-ℂ z w)) (E ρ) n δ
            ( hA1 n (leq-add-ℕ NA1 _))
            ( hA n (transitive-leq-ℕ NA m2 n p2 (leq-add-ℕ NA m3)))
            ( hB n (transitive-leq-ℕ NB m3 n p3 (leq-add-ℕ NB m4)))
            ( hC n (transitive-leq-ℕ NC m4 n p4 (leq-add-ℕ NC ND)))
            ( hD n p5)
            ( hD (n +ℕ n) (transitive-leq-ℕ ND n (n +ℕ n) (leq-add-ℕ n n) p5)))
      where
      open
        do-syntax-trunc-Prop
          ( leq-prop-ℝ
            ( dist-ℂ (E (add-ℂ z w)) (mul-ℂ (E z) (E w)))
            ( real-ℚ⁺ ε))
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（Cauchy 積による $e^{z+w} = e^z e^w$ の標準的な証明を，
  明示的な $\varepsilon$–$N$ の評価で書いたもの）．
- agda-unimath, `real-numbers.saturation-inequality-real-numbers`
  （ソース `real-numbers/saturation-inequality-real-numbers.lagda.md`）
  — `saturated-leq-ℝ`（任意の $\varepsilon$ で $x \leq y + \varepsilon$ なら $x \leq y$）を使った（`eq-leq-dist-ℂ`）．
