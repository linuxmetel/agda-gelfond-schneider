# 指数函数の項の二項展開（加法公式の補助）

指数函数の $k$ 番目の項 $t_k(z) = z^k / k!$ について，二項定理から

$$
t_k(u + v) = \sum_{i = 0}^{k} t_i(u)\, t_{k - i}(v)
$$

を示す（`term-exp-add-ℂ`）．係数の計算
$\frac{1}{k!}\binom{k}{i} = \frac{1}{i!}\cdot\frac{1}{(k-i)!}$ は $\mathbb{Q}$ で行い，
環準同型 $\mathbb{Q} \to \mathbb{R} \to \mathbb{C}$ で $\mathbb{C}$ に移す．

```agda
module GelfondSchneider.Analysis.Exponential.Addition.Binomial where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.action-on-identifications-binary-functions
open import foundation.dependent-pair-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.binomial-coefficients
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.addition-rational-numbers
open import elementary-number-theory.multiplication-rational-numbers
open import elementary-number-theory.unit-fractions-rational-numbers
open import elementary-number-theory.ring-of-rational-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.homomorphisms-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.multiples-of-elements-commutative-rings
open import commutative-algebra.binomial-theorem-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.large-ring-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.large-ring-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Analysis.Exponential.Addition.Sums
```

</details>

## $\mathbb{Q}$ での係数の計算

```agda
inverse-factorial-ℚ : ℕ → ℚ
inverse-factorial-ℚ k = reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ k)

abstract
  binomial-inverse-factorial-ℚ :
    (i d : ℕ) →
    inverse-factorial-ℚ (i +ℕ d) *ℚ
    rational-ℕ (binomial-coefficient-ℕ (i +ℕ d) i) ＝
    inverse-factorial-ℚ i *ℚ inverse-factorial-ℚ d
  binomial-inverse-factorial-ℚ i d =
    equational-reasoning
      E *ℚ B
      ＝ (E *ℚ B) *ℚ ((F *ℚ G) *ℚ (eᵢ *ℚ e_d))
        by inv (ap ((E *ℚ B) *ℚ_) one-eq ∙ right-unit-law-mul-ℚ _)
      ＝ (E *ℚ (B *ℚ (F *ℚ G))) *ℚ (eᵢ *ℚ e_d)
        by
          ( inv (associative-mul-ℚ (E *ℚ B) (F *ℚ G) (eᵢ *ℚ e_d))) ∙
          ( ap (_*ℚ (eᵢ *ℚ e_d)) (associative-mul-ℚ E B (F *ℚ G)))
      ＝ (E *ℚ rational-ℕ (factorial-ℕ (i +ℕ d))) *ℚ (eᵢ *ℚ e_d)
        by
          ap
            ( λ x → (E *ℚ x) *ℚ (eᵢ *ℚ e_d))
            ( ( ap (B *ℚ_) (mul-rational-ℕ _ _)) ∙
              ( mul-rational-ℕ _ _) ∙
              ( ap rational-ℕ (binomial-coefficient-factorial-formula-ℕ i d)))
      ＝ one-ℚ *ℚ (eᵢ *ℚ e_d)
        by
          ap
            ( _*ℚ (eᵢ *ℚ e_d))
            ( left-inverse-law-reciprocal-rational-ℕ⁺
              ( nonzero-factorial-ℕ (i +ℕ d)))
      ＝ eᵢ *ℚ e_d
        by left-unit-law-mul-ℚ _
    where
    E B F G eᵢ e_d : ℚ
    E = inverse-factorial-ℚ (i +ℕ d)
    B = rational-ℕ (binomial-coefficient-ℕ (i +ℕ d) i)
    F = rational-ℕ (factorial-ℕ i)
    G = rational-ℕ (factorial-ℕ d)
    eᵢ = inverse-factorial-ℚ i
    e_d = inverse-factorial-ℚ d
    one-eq : (F *ℚ G) *ℚ (eᵢ *ℚ e_d) ＝ one-ℚ
    one-eq =
      ( interchange-law-mul-mul-ℚ F G eᵢ e_d) ∙
      ( ap-binary mul-ℚ
        ( right-inverse-law-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ i))
        ( right-inverse-law-reciprocal-rational-ℕ⁺ (nonzero-factorial-ℕ d))) ∙
      ( left-unit-law-mul-ℚ one-ℚ)

  add-dist-leq-ℕ : (j k : ℕ) → leq-ℕ j k → j +ℕ dist-ℕ j k ＝ k
  add-dist-leq-ℕ j k H =
    ( commutative-add-ℕ j (dist-ℕ j k)) ∙
    ( ap (_+ℕ j) (inv (eq-dist-truncated-diff-ℕ k j H))) ∙
    ( add-truncated-diff-ℕ k j H)

  binomial-inverse-factorial-leq-ℚ :
    (j k : ℕ) → leq-ℕ j k →
    inverse-factorial-ℚ k *ℚ rational-ℕ (binomial-coefficient-ℕ k j) ＝
    inverse-factorial-ℚ j *ℚ inverse-factorial-ℚ (dist-ℕ j k)
  binomial-inverse-factorial-leq-ℚ j k H =
    ( ap
      ( λ m → inverse-factorial-ℚ m *ℚ rational-ℕ (binomial-coefficient-ℕ m j))
      ( inv (add-dist-leq-ℕ j k H))) ∙
    ( binomial-inverse-factorial-ℚ j (dist-ℕ j k))
```

## $\mathbb{Q} \to \mathbb{C}$ の環準同型と，自然数倍

```agda
hom-complex-ℚ : hom-Commutative-Ring commutative-ring-ℚ commutative-ring-ℂ₀
hom-complex-ℚ =
  comp-hom-Commutative-Ring
    ( commutative-ring-ℚ)
    ( commutative-ring-ℝ lzero)
    ( commutative-ring-ℂ₀)
    ( hom-ring-complex-ℝ lzero)
    ( hom-ring-real-ℚ)

map-complex-ℚ : ℚ → ℂ lzero
map-complex-ℚ =
  map-hom-Commutative-Ring commutative-ring-ℚ commutative-ring-ℂ₀ hom-complex-ℚ

abstract
  map-complex-rational-ℕ :
    (n : ℕ) →
    map-complex-ℚ (rational-ℕ n) ＝
    multiple-Commutative-Ring commutative-ring-ℂ₀ n
      ( one-Commutative-Ring commutative-ring-ℂ₀)
  map-complex-rational-ℕ zero-ℕ =
    ( preserves-zero-hom-Commutative-Ring
      commutative-ring-ℚ commutative-ring-ℂ₀ hom-complex-ℚ) ∙
    ( inv
      ( left-zero-law-multiple-Commutative-Ring commutative-ring-ℂ₀
        ( one-Commutative-Ring commutative-ring-ℂ₀)))
  map-complex-rational-ℕ (succ-ℕ n) =
    ( ap map-complex-ℚ (inv (add-rational-ℕ n 1))) ∙
    ( preserves-add-hom-Commutative-Ring
      commutative-ring-ℚ commutative-ring-ℂ₀ hom-complex-ℚ) ∙
    ( ap-add-Commutative-Ring commutative-ring-ℂ₀
      ( map-complex-rational-ℕ n)
      ( preserves-one-hom-Commutative-Ring
        commutative-ring-ℚ commutative-ring-ℂ₀ hom-complex-ℚ)) ∙
    ( inv
      ( multiple-succ-Commutative-Ring commutative-ring-ℂ₀ n
        ( one-Commutative-Ring commutative-ring-ℂ₀)))

  multiple-map-complex-rational-ℕ :
    (n : ℕ) (x : ℂ lzero) →
    multiple-Commutative-Ring commutative-ring-ℂ₀ n x ＝
    mul-Commutative-Ring commutative-ring-ℂ₀ (map-complex-ℚ (rational-ℕ n)) x
  multiple-map-complex-rational-ℕ n x =
    ( ap
      ( multiple-Commutative-Ring commutative-ring-ℂ₀ n)
      ( inv (left-unit-law-mul-Commutative-Ring commutative-ring-ℂ₀ x))) ∙
    ( inv
      ( left-mul-multiple-Commutative-Ring commutative-ring-ℂ₀ n
        ( one-Commutative-Ring commutative-ring-ℂ₀)
        ( x))) ∙
    ( ap
      ( λ y → mul-Commutative-Ring commutative-ring-ℂ₀ y x)
      ( inv (map-complex-rational-ℕ n)))
```

## 項の二項展開

```agda
abstract
  term-exp-add-ℂ :
    (u v : ℂ lzero) (k : ℕ) →
    term-exp-ℂ (add-ℂ u v) k ＝
    antidiagonal-sum-ℕ-Commutative-Ring commutative-ring-ℂ₀ k
      ( λ i j →
        mul-Commutative-Ring commutative-ring-ℂ₀
          ( term-exp-ℂ u i)
          ( term-exp-ℂ v j))
  term-exp-add-ℂ u v k =
    equational-reasoning
      mul-ℂ (e k) (pow k (add-ℂ u v))
      ＝ mul-ℂ (e k) (sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k) g)
        by
          ap
            ( mul-ℂ (e k))
            ( ( binomial-theorem-Commutative-Ring ℂ₀ k u v) ∙
              ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k) g))
      ＝ sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k) (λ j → mul-ℂ (e k) (g j))
        by left-mul-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k) (e k) g
      ＝ antidiagonal-sum-ℕ-Commutative-Ring ℂ₀ k
          ( λ i j → mul-ℂ (term-exp-ℂ u i) (term-exp-ℂ v j))
        by htpy-bounded-sum-ℕ-Commutative-Ring ℂ₀ (succ-ℕ k) (λ j H → step j H)
    where
    ℂ₀ : Commutative-Ring (lsuc lzero)
    ℂ₀ = commutative-ring-ℂ₀
    e : ℕ → ℂ lzero
    e i = map-complex-ℚ (inverse-factorial-ℚ i)
    pow : ℕ → ℂ lzero → ℂ lzero
    pow n x = power-Commutative-Ring ℂ₀ n x
    g : ℕ → ℂ lzero
    g j =
      multiple-Commutative-Ring ℂ₀
        ( binomial-coefficient-ℕ k j)
        ( mul-ℂ (pow j u) (pow (dist-ℕ j k) v))
    step :
      (j : ℕ) → leq-ℕ j k →
      mul-ℂ (e k) (g j) ＝ mul-ℂ (term-exp-ℂ u j) (term-exp-ℂ v (dist-ℕ j k))
    step j H =
      equational-reasoning
        mul-ℂ (e k) (g j)
        ＝ mul-ℂ (e k) (mul-ℂ (map-complex-ℚ (rational-ℕ b)) X)
          by ap (mul-ℂ (e k)) (multiple-map-complex-rational-ℕ b X)
        ＝ mul-ℂ (mul-ℂ (e k) (map-complex-ℚ (rational-ℕ b))) X
          by inv (associative-mul-Commutative-Ring ℂ₀ _ _ _)
        ＝ mul-ℂ (map-complex-ℚ (inverse-factorial-ℚ k *ℚ rational-ℕ b)) X
          by
            ap
              ( λ y → mul-ℂ y X)
              ( inv
                ( preserves-mul-hom-Commutative-Ring
                  commutative-ring-ℚ ℂ₀ hom-complex-ℚ))
        ＝ mul-ℂ (map-complex-ℚ (inverse-factorial-ℚ j *ℚ inverse-factorial-ℚ d)) X
          by
            ap
              ( λ q → mul-ℂ (map-complex-ℚ q) X)
              ( binomial-inverse-factorial-leq-ℚ j k H)
        ＝ mul-ℂ (mul-ℂ (e j) (e d)) X
          by
            ap
              ( λ y → mul-ℂ y X)
              ( preserves-mul-hom-Commutative-Ring
                commutative-ring-ℚ ℂ₀ hom-complex-ℚ)
        ＝ mul-ℂ (mul-ℂ (e j) (pow j u)) (mul-ℂ (e d) (pow d v))
          by interchange-mul-mul-Commutative-Ring ℂ₀ _ _ _ _
      where
      b d : ℕ
      b = binomial-coefficient-ℕ k j
      d = dist-ℕ j k
      X : ℂ lzero
      X = mul-ℂ (pow j u) (pow d v)
```

## 参考文献

- agda-unimath, `commutative-algebra.binomial-theorem-commutative-rings`
  （ソース `commutative-algebra/binomial-theorem-commutative-rings.lagda.md`）
  — 二項定理 `binomial-theorem-Commutative-Ring`（$(x+y)^n = \sum_i \binom{n}{i} x^i y^{n-i}$）を使った（`term-exp-add-ℂ`）．
- agda-unimath, `elementary-number-theory.binomial-coefficients`
  （ソース `elementary-number-theory/binomial-coefficients.lagda.md`）
  — $\binom{k+l}{k}\, k!\, l! = (k+l)!$（`binomial-coefficient-factorial-formula-ℕ`）を使った（`binomial-inverse-factorial-ℚ`）．
