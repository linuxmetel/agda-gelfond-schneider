# 補助函数の冪級数

## 方針

1. $F_k = \sum_{a,b} p(a,b)\rho_{ab}^k / k!$（$\rho_{ab} = a + b\beta$）．
2. 指数型：$\lvert F_k\rvert \le \sum_{a,b}\lvert p\rvert\,\lvert\rho\rvert^k/k! \le nB\,K^k/k!$．
   これに $k!$ を掛けて $\lvert F_k\rvert k! \le nBK^k$．
3. $D^t F$ の係数は $\sum p\,\rho^t\rho^k/k!$ なので（`iterated-derivative-series-auxiliary-ℂ`），
   $z$ での部分和は $\sum_{a,b} p\,\rho^t\,S_N(\rho z)$（$S_N$ は指数函数の部分和，和の順序の交換）．
   各 $S_N(\rho z) \to E(\rho z)$ なので，有限の線形結合の極限として $\sum p\,\rho^t E(\rho z)$ に収束する
   （`Limits` の `is-limit-sum-fin-sequence-ℂ`，`is-limit-left-mul-sequence-ℂ`）．
   $z = h\lambda$ で $E(\rho h\lambda) = E(\lambda)^{ah}E(\beta\lambda)^{bh}$（`node-exponential-function-ℂ`）．
4. ノルム：$\sum_{k<N}\lvert F_k\rvert R^k \le nB\sum_{k<N}(KR)^k/k! \le nB\cdot 3^{KR}$
   （`ExponentialBound` の `leq-partial-sum-exp-real-ℕ`）．

補助モジュール：

- `AuxiliarySeries.ExponentialBound`：実数の指数函数の部分和と $S_N(y) \le 3^y$
- `AuxiliarySeries.Limits`：極限の線形性，$E(0) = 1$，$E(nx) = E(x)^n$

```agda
module GelfondSchneider.Gelfond.AuxiliarySeries where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.transport-along-identifications
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.ring-of-rational-numbers
open import elementary-number-theory.rational-numbers
open import elementary-number-theory.unit-fractions-rational-numbers

open import ring-theory.homomorphisms-rings

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.negation-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.absolute-value-real-numbers
open import real-numbers.large-ring-of-real-numbers
open import real-numbers.sums-of-finite-sequences-of-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Analysis.Magnitude
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Sums.Reindexing
open import GelfondSchneider.Analysis.Exponential.Uniqueness
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
  using (ℂ₀ ; ℝ₀)
open import GelfondSchneider.Gelfond.AuxiliarySeries.ExponentialBound
open import GelfondSchneider.Gelfond.AuxiliarySeries.Limits
```

</details>

## 整数の絶対値

```agda
hom-ring-real-ℤ' : hom-Ring ℤ-Ring (ring-Commutative-Ring ℝ₀)
hom-ring-real-ℤ' =
  comp-hom-Ring ℤ-Ring ring-ℚ
    ( ring-Commutative-Ring ℝ₀)
    ( hom-ring-real-ℚ)
    ( hom-ring-rational-ℤ)

abstract
  abs-real-ℕ : (n : ℕ) → abs-ℝ (real-ℕ n) ＝ real-ℕ n
  abs-real-ℕ n = abs-real-ℝ⁰⁺ (nonnegative-real-ℕ n)

  leq-magnitude-complex-ℤ :
    (x : ℤ) → leq-ℝ (magnitude-ℂ (complex-ℤ x)) (real-ℕ (abs-ℤ x))
  leq-magnitude-complex-ℤ x =
    transitive-leq-ℝ _ _ _
      ( leq-eq-ℝ (eq-abs x))
      ( leq-eq-ℝ (magnitude-complex-ℝ (real-ℤ x)))
    where
    eq-abs : (y : ℤ) → abs-ℝ (real-ℤ y) ＝ real-ℕ (abs-ℤ y)
    eq-abs (inl n) =
      ( ap abs-ℝ
        ( preserves-neg-hom-Ring ℤ-Ring (ring-Commutative-Ring ℝ₀)
          ( hom-ring-real-ℤ')
          { int-ℕ (succ-ℕ n)})) ∙
      ( abs-neg-ℝ (real-ℕ (succ-ℕ n))) ∙
      ( abs-real-ℕ (succ-ℕ n))
    eq-abs (inr (inl _)) = abs-real-ℕ 0
    eq-abs (inr (inr n)) = abs-real-ℕ (succ-ℕ n)
```

## 補助函数の係数列

```agda
module _
  (L : ℕ) (p : coefficient-auxiliary L) (β : ℂ lzero)
  where

  coefficient-auxiliary-ℂ : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
  coefficient-auxiliary-ℂ a b = complex-ℤ (p a b)

  double-sum-auxiliary-ℂ :
    (Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero) → ℂ lzero
  double-sum-auxiliary-ℂ f =
    sum-ℂ₀ (succ-ℕ L) (λ a → sum-ℂ₀ (succ-ℕ L) (λ b → f a b))

  series-auxiliary-ℂ : ℕ → ℂ lzero
  series-auxiliary-ℂ k =
    double-sum-auxiliary-ℂ
      ( λ a b →
        mul-ℂ
          ( coefficient-auxiliary-ℂ a b)
          ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))

  abstract
    htpy-double-sum-auxiliary-ℂ :
      (f g : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero) →
      ((a b : Fin (succ-ℕ L)) → f a b ＝ g a b) →
      double-sum-auxiliary-ℂ f ＝ double-sum-auxiliary-ℂ g
    htpy-double-sum-auxiliary-ℂ f g H =
      htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
        { λ a → sum-ℂ₀ (succ-ℕ L) (f a)}
        { λ a → sum-ℂ₀ (succ-ℕ L) (g a)}
        ( λ a →
          htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
            { f a} {g a} (H a))

    left-mul-double-sum-auxiliary-ℂ :
      (c : ℂ lzero) (f : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero) →
      mul-ℂ c (double-sum-auxiliary-ℂ f) ＝
      double-sum-auxiliary-ℂ (λ a b → mul-ℂ c (f a b))
    left-mul-double-sum-auxiliary-ℂ c f =
      ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring ℂ₀
        ( succ-ℕ L) c (λ a → sum-ℂ₀ (succ-ℕ L) (f a))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
        { λ a → mul-ℂ c (sum-ℂ₀ (succ-ℕ L) (f a))}
        { λ a → sum-ℂ₀ (succ-ℕ L) (λ b → mul-ℂ c (f a b))}
        ( λ a →
          left-distributive-mul-sum-fin-sequence-type-Commutative-Ring ℂ₀
            ( succ-ℕ L) c (f a)))

    right-mul-double-sum-auxiliary-ℂ :
      (f : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero) (c : ℂ lzero) →
      mul-ℂ (double-sum-auxiliary-ℂ f) c ＝
      double-sum-auxiliary-ℂ (λ a b → mul-ℂ (f a b) c)
    right-mul-double-sum-auxiliary-ℂ f c =
      ( right-distributive-mul-sum-fin-sequence-type-Commutative-Ring ℂ₀
        ( succ-ℕ L) (λ a → sum-ℂ₀ (succ-ℕ L) (f a)) c) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
        { λ a → mul-ℂ (sum-ℂ₀ (succ-ℕ L) (f a)) c}
        { λ a → sum-ℂ₀ (succ-ℕ L) (λ b → mul-ℂ (f a b) c)}
        ( λ a →
          right-distributive-mul-sum-fin-sequence-type-Commutative-Ring ℂ₀
            ( succ-ℕ L) (f a) c))
```

### 微分

$D^t F$ の $k$ 番目の係数は $\sum_{a,b} p(a,b)\,\rho_{ab}^t\,\rho_{ab}^k/k!$．

```agda
  coefficient-derivative-auxiliary-ℂ :
    (t k : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
  coefficient-derivative-auxiliary-ℂ t k a b =
    mul-ℂ
      ( coefficient-auxiliary-ℂ a b)
      ( mul-ℂ
        ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
        ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))

  abstract
    iterated-derivative-series-auxiliary-ℂ :
      (t k : ℕ) →
      iterated-derivative-series-ℂ t series-auxiliary-ℂ k ＝
      double-sum-auxiliary-ℂ (coefficient-derivative-auxiliary-ℂ t k)
    iterated-derivative-series-auxiliary-ℂ zero-ℕ k =
      htpy-double-sum-auxiliary-ℂ
        ( λ a b →
          mul-ℂ
            ( coefficient-auxiliary-ℂ a b)
            ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))
        ( coefficient-derivative-auxiliary-ℂ zero-ℕ k)
        ( λ a b →
          ap
            ( mul-ℂ (coefficient-auxiliary-ℂ a b))
            ( inv
              ( left-unit-law-mul-Commutative-Ring ℂ₀
                ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))))
    iterated-derivative-series-auxiliary-ℂ (succ-ℕ t) k =
      ( ap
        ( mul-ℂ (complex-ℕ (succ-ℕ k)))
        ( iterated-derivative-series-auxiliary-ℂ t (succ-ℕ k))) ∙
      ( left-mul-double-sum-auxiliary-ℂ (complex-ℕ (succ-ℕ k))
        ( coefficient-derivative-auxiliary-ℂ t (succ-ℕ k))) ∙
      ( htpy-double-sum-auxiliary-ℂ
        ( λ a b →
          mul-ℂ
            ( complex-ℕ (succ-ℕ k))
            ( coefficient-derivative-auxiliary-ℂ t (succ-ℕ k) a b))
        ( coefficient-derivative-auxiliary-ℂ (succ-ℕ t) k)
        ( λ a b →
          ( left-swap-mul-Commutative-Ring ℂ₀ _ _ _) ∙
          ( ap
            ( mul-ℂ (coefficient-auxiliary-ℂ a b))
            ( ( left-swap-mul-Commutative-Ring ℂ₀ _ _ _) ∙
              ( ap
                ( mul-ℂ (power-ℂ₀ t (node-auxiliary-ℂ L β a b)))
                ( derivative-term-exp-ℂ (node-auxiliary-ℂ L β a b) k)) ∙
              ( inv (associative-mul-Commutative-Ring ℂ₀ _ _ _)) ∙
              ( ap
                ( λ y → mul-ℂ y (term-exp-ℂ (node-auxiliary-ℂ L β a b) k))
                ( inv
                  ( power-succ-Commutative-Ring ℂ₀ t
                    ( node-auxiliary-ℂ L β a b))))))))
```

### 部分和

$z$ での $D^tF$ の部分和は $\sum_{a,b} p\,\rho^t\,S_N(\rho z)$．

```agda
  partial-sum-auxiliary-ℂ :
    (t : ℕ) (z : ℂ lzero) (a b : Fin (succ-ℕ L)) → ℕ → ℂ lzero
  partial-sum-auxiliary-ℂ t z a b N =
    mul-ℂ
      ( coefficient-auxiliary-ℂ a b)
      ( mul-ℂ
        ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
        ( partial-sum-exp-ℂ (mul-ℂ (node-auxiliary-ℂ L β a b) z) N))

  term-partial-sum-auxiliary-ℂ :
    (t : ℕ) (z : ℂ lzero) (k : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
  term-partial-sum-auxiliary-ℂ t z k a b =
    mul-ℂ
      ( coefficient-auxiliary-ℂ a b)
      ( mul-ℂ
        ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
        ( term-exp-ℂ (mul-ℂ (node-auxiliary-ℂ L β a b) z) k))

  abstract
    term-series-iterated-derivative-auxiliary-ℂ :
      (t : ℕ) (z : ℂ lzero) (k : ℕ) →
      term-series-ℂ (iterated-derivative-series-ℂ t series-auxiliary-ℂ) z k ＝
      double-sum-auxiliary-ℂ (term-partial-sum-auxiliary-ℂ t z k)
    term-series-iterated-derivative-auxiliary-ℂ t z k =
      ( ap
        ( λ y → mul-ℂ y (power-ℂ₀ k z))
        ( iterated-derivative-series-auxiliary-ℂ t k)) ∙
      ( right-mul-double-sum-auxiliary-ℂ
        ( coefficient-derivative-auxiliary-ℂ t k)
        ( power-ℂ₀ k z)) ∙
      ( htpy-double-sum-auxiliary-ℂ
        ( λ a b →
          mul-ℂ (coefficient-derivative-auxiliary-ℂ t k a b) (power-ℂ₀ k z))
        ( term-partial-sum-auxiliary-ℂ t z k)
        ( λ a b →
          ( associative-mul-Commutative-Ring ℂ₀
            ( coefficient-auxiliary-ℂ a b)
            ( mul-ℂ
              ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
              ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))
            ( power-ℂ₀ k z)) ∙
          ( ap
            ( mul-ℂ (coefficient-auxiliary-ℂ a b))
            ( ( associative-mul-Commutative-Ring ℂ₀
                ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k)
                ( power-ℂ₀ k z)) ∙
              ( ap
                ( mul-ℂ (power-ℂ₀ t (node-auxiliary-ℂ L β a b)))
                ( mul-power-term-exp-ℂ (node-auxiliary-ℂ L β a b) z k))))))

    partial-sum-iterated-derivative-auxiliary-ℂ :
      (t : ℕ) (z : ℂ lzero) (N : ℕ) →
      double-sum-auxiliary-ℂ (λ a b → partial-sum-auxiliary-ℂ t z a b N) ＝
      partial-sum-series-ℂ (iterated-derivative-series-ℂ t series-auxiliary-ℂ) z N
    partial-sum-iterated-derivative-auxiliary-ℂ t z N =
      inv
        ( ( htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ N
            { λ k →
              term-series-ℂ
                ( iterated-derivative-series-ℂ t series-auxiliary-ℂ)
                ( z)
                ( nat-Fin N k)}
            { λ k → double-sum-auxiliary-ℂ (G k)}
            ( λ k →
              term-series-iterated-derivative-auxiliary-ℂ t z (nat-Fin N k))) ∙
          ( commute-sum-fin-sequence-type-Commutative-Ring ℂ₀ N (succ-ℕ L)
            ( λ k a → sum-ℂ₀ (succ-ℕ L) (G k a))) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
            { λ a → sum-ℂ₀ N (λ k → sum-ℂ₀ (succ-ℕ L) (G k a))}
            { λ a → sum-ℂ₀ (succ-ℕ L) (λ b → partial-sum-auxiliary-ℂ t z a b N)}
            ( λ a →
              ( commute-sum-fin-sequence-type-Commutative-Ring ℂ₀ N
                ( succ-ℕ L)
                ( λ k → G k a)) ∙
              ( htpy-sum-fin-sequence-type-Commutative-Ring ℂ₀ (succ-ℕ L)
                { λ b → sum-ℂ₀ N (λ k → G k a b)}
                { λ b → partial-sum-auxiliary-ℂ t z a b N}
                ( λ b →
                  inv
                    ( ( ap
                        ( mul-ℂ (coefficient-auxiliary-ℂ a b))
                        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
                          ℂ₀ N
                          ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                          ( λ k →
                            term-exp-ℂ
                              ( mul-ℂ (node-auxiliary-ℂ L β a b) z)
                              ( nat-Fin N k)))) ∙
                      ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
                        ℂ₀ N
                        ( coefficient-auxiliary-ℂ a b)
                        ( λ k →
                          mul-ℂ
                            ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                            ( term-exp-ℂ
                              ( mul-ℂ (node-auxiliary-ℂ L β a b) z)
                              ( nat-Fin N k))))))))))
      where
      G : Fin N → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
      G k = term-partial-sum-auxiliary-ℂ t z (nat-Fin N k)
```

### 値

```agda
  abstract
    is-value-iterated-derivative-series-auxiliary-ℂ :
      (E : ℂ lzero → ℂ lzero) (HE : is-exponential-function-ℂ E)
      (λ' : ℂ lzero) (t h : ℕ) →
      is-value-series-ℂ
        ( iterated-derivative-series-ℂ t series-auxiliary-ℂ)
        ( mul-ℂ (complex-ℕ h) λ')
        ( auxiliary-value-ℂ L p (E λ') β (E (mul-ℂ β λ')) t h)
    is-value-iterated-derivative-series-auxiliary-ℂ E HE λ' t h =
      tr
        ( is-limit-magnitude-sequence-ℂ
          ( partial-sum-series-ℂ
            ( iterated-derivative-series-ℂ t series-auxiliary-ℂ)
            ( z)))
        ( htpy-double-sum-auxiliary-ℂ v
          ( term-auxiliary-ℂ L p (E λ') β (E (mul-ℂ β λ')) t h)
          ( λ a b →
            ap
              ( mul-ℂ (coefficient-auxiliary-ℂ a b))
              ( ap
                ( mul-ℂ (power-ℂ₀ t (node-auxiliary-ℂ L β a b)))
                ( node-exponential-function-ℂ E HE
                  ( nat-Fin (succ-ℕ L) a)
                  ( nat-Fin (succ-ℕ L) b)
                  ( h)
                  ( β)
                  ( λ')))))
        ( is-limit-htpy-sequence-ℂ
          ( λ N →
            double-sum-auxiliary-ℂ (λ a b → partial-sum-auxiliary-ℂ t z a b N))
          ( partial-sum-series-ℂ
            ( iterated-derivative-series-ℂ t series-auxiliary-ℂ)
            ( z))
          ( double-sum-auxiliary-ℂ v)
          ( partial-sum-iterated-derivative-auxiliary-ℂ t z)
          ( is-limit-sum-fin-sequence-ℂ (succ-ℕ L)
            ( λ a N →
              sum-ℂ₀ (succ-ℕ L) (λ b → partial-sum-auxiliary-ℂ t z a b N))
            ( λ a → sum-ℂ₀ (succ-ℕ L) (v a))
            ( λ a →
              is-limit-sum-fin-sequence-ℂ (succ-ℕ L)
                ( λ b → partial-sum-auxiliary-ℂ t z a b)
                ( v a)
                ( λ b →
                  is-limit-left-mul-sequence-ℂ
                    ( coefficient-auxiliary-ℂ a b)
                    ( λ N →
                      mul-ℂ
                        ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                        ( partial-sum-exp-ℂ
                          ( mul-ℂ (node-auxiliary-ℂ L β a b) z)
                          ( N)))
                    ( mul-ℂ
                      ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                      ( E (mul-ℂ (node-auxiliary-ℂ L β a b) z)))
                    ( is-limit-left-mul-sequence-ℂ
                      ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                      ( partial-sum-exp-ℂ (mul-ℂ (node-auxiliary-ℂ L β a b) z))
                      ( E (mul-ℂ (node-auxiliary-ℂ L β a b) z))
                      ( HE (mul-ℂ (node-auxiliary-ℂ L β a b) z)))))))
      where
      z : ℂ lzero
      z = mul-ℂ (complex-ℕ h) λ'
      v : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
      v a b =
        mul-ℂ
          ( coefficient-auxiliary-ℂ a b)
          ( mul-ℂ
            ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
            ( E (mul-ℂ (node-auxiliary-ℂ L β a b) z)))
```

### 係数の大きさ

```agda
  abstract
    leq-magnitude-double-sum-auxiliary-ℂ :
      (f : Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero) (c : ℝ lzero) →
      ((a b : Fin (succ-ℕ L)) → leq-ℝ (magnitude-ℂ (f a b)) c) →
      leq-ℝ
        ( magnitude-ℂ (double-sum-auxiliary-ℂ f))
        ( real-ℕ (succ-ℕ L) *ℝ (real-ℕ (succ-ℕ L) *ℝ c))
    leq-magnitude-double-sum-auxiliary-ℂ f c H =
      transitive-leq-ℝ _ _ _
        ( leq-bound-sum-fin-sequence-ℝ (succ-ℕ L)
          ( λ a → magnitude-ℂ (sum-ℂ₀ (succ-ℕ L) (f a)))
          ( real-ℕ (succ-ℕ L) *ℝ c)
          ( λ a →
            transitive-leq-ℝ _ _ _
              ( leq-bound-sum-fin-sequence-ℝ (succ-ℕ L)
                ( λ b → magnitude-ℂ (f a b))
                ( c)
                ( H a))
              ( triangle-inequality-sum-fin-sequence-ℂ (succ-ℕ L) (f a))))
        ( triangle-inequality-sum-fin-sequence-ℂ (succ-ℕ L)
          ( λ a → sum-ℂ₀ (succ-ℕ L) (f a)))

    eq-constant-auxiliary-ℂ :
      (B : ℕ) (e : ℝ lzero) →
      real-ℕ (succ-ℕ L) *ℝ (real-ℕ (succ-ℕ L) *ℝ (real-ℕ B *ℝ e)) ＝
      real-ℕ (number-of-unknowns-auxiliary L *ℕ B) *ℝ e
    eq-constant-auxiliary-ℂ B e =
      ( ap (real-ℕ (succ-ℕ L) *ℝ_) (inv (associative-mul-ℝ _ _ _))) ∙
      ( inv (associative-mul-ℝ _ _ _)) ∙
      ( ap
        ( _*ℝ e)
        ( ( ap (real-ℕ (succ-ℕ L) *ℝ_) (mul-real-ℕ (succ-ℕ L) B)) ∙
          ( mul-real-ℕ (succ-ℕ L) (succ-ℕ L *ℕ B)) ∙
          ( ap real-ℕ
            ( ( inv (associative-mul-ℕ (succ-ℕ L) (succ-ℕ L) B)) ∙
              ( ap
                ( λ x → (x *ℕ succ-ℕ L) *ℕ B)
                ( inv (left-unit-law-mul-ℕ (succ-ℕ L))))))))

  module _
    (B : ℕ) (HB : (a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B)
    (K : ℕ)
    (HK :
      (a b : Fin (succ-ℕ L)) →
      leq-ℝ (magnitude-ℂ (node-auxiliary-ℂ L β a b)) (real-ℕ K))
    where

    constant-auxiliary-ℂ : ℕ
    constant-auxiliary-ℂ = number-of-unknowns-auxiliary L *ℕ B

    abstract
      leq-magnitude-series-auxiliary-ℂ :
        (k : ℕ) →
        leq-ℝ
          ( magnitude-ℂ (series-auxiliary-ℂ k))
          ( real-ℕ constant-auxiliary-ℂ *ℝ term-exp-ℝ (real-ℕ K) k)
      leq-magnitude-series-auxiliary-ℂ k =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ (eq-constant-auxiliary-ℂ B (term-exp-ℝ (real-ℕ K) k)))
          ( leq-magnitude-double-sum-auxiliary-ℂ
            ( λ a b →
              mul-ℂ
                ( coefficient-auxiliary-ℂ a b)
                ( term-exp-ℂ (node-auxiliary-ℂ L β a b) k))
            ( real-ℕ B *ℝ term-exp-ℝ (real-ℕ K) k)
            ( λ a b →
              transitive-leq-ℝ _ _ _
                ( transitive-leq-ℝ _ _ _
                  ( preserves-leq-right-mul-ℝ⁰⁺
                    ( term-exp-ℝ (real-ℕ K) k ,
                      is-nonnegative-term-exp-ℝ (nonnegative-real-ℕ K) k)
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-real-ℕ (HB a b))
                      ( leq-magnitude-complex-ℤ (p a b))))
                  ( preserves-leq-left-mul-ℝ⁰⁺
                    ( nonnegative-magnitude-ℂ (coefficient-auxiliary-ℂ a b))
                    ( transitive-leq-ℝ _ _ _
                      ( preserves-leq-term-exp-ℝ
                        ( nonnegative-magnitude-ℂ (node-auxiliary-ℂ L β a b))
                        ( nonnegative-real-ℕ K)
                        ( HK a b)
                        ( k))
                      ( leq-eq-ℝ
                        ( magnitude-term-exp-ℂ'
                          ( node-auxiliary-ℂ L β a b)
                          ( k))))))
                ( leq-eq-ℝ (distributive-magnitude-mul-ℂ _ _))))

      eq-mul-factorial-term-exp-ℝ :
        (k : ℕ) →
        term-exp-ℝ (real-ℕ K) k *ℝ real-ℕ (factorial-ℕ k) ＝
        real-ℕ (exp-ℕ K k)
      eq-mul-factorial-term-exp-ℝ k =
        ( right-swap-mul-ℝ _ _ _) ∙
        ( ap
          ( _*ℝ power-ℝ k (real-ℕ K))
          ( ( mul-real-ℚ _ _) ∙
            ( ap real-ℚ
              ( left-inverse-law-reciprocal-rational-ℕ⁺
                ( nonzero-factorial-ℕ k))))) ∙
        ( left-unit-law-mul-ℝ _) ∙
        ( power-real-ℕ k K)

      is-exponential-type-series-auxiliary-ℂ :
        is-exponential-type-sequence-ℂ series-auxiliary-ℂ constant-auxiliary-ℂ K
      is-exponential-type-series-auxiliary-ℂ k =
        transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ( associative-mul-ℝ _ _ _) ∙
              ( ap
                ( real-ℕ constant-auxiliary-ℂ *ℝ_)
                ( eq-mul-factorial-term-exp-ℝ k)) ∙
              ( mul-real-ℕ constant-auxiliary-ℂ (exp-ℕ K k))))
          ( preserves-leq-right-mul-ℝ⁰⁺
            ( nonnegative-real-ℕ (factorial-ℕ k))
            ( leq-magnitude-series-auxiliary-ℂ k))
```

### ノルム

```agda
      eq-mul-power-term-exp-ℝ :
        (R k : ℕ) →
        term-exp-ℝ (real-ℕ K) k *ℝ power-ℝ k (real-ℕ R) ＝
        term-exp-ℝ (real-ℕ (K *ℕ R)) k
      eq-mul-power-term-exp-ℝ R k =
        ( associative-mul-ℝ _ _ _) ∙
        ( ap
          ( real-inverse-factorial-ℕ k *ℝ_)
          ( ( inv (distributive-power-mul-ℝ k)) ∙
            ( ap (power-ℝ k) (mul-real-ℕ K R))))

      leq-norm-series-auxiliary-ℂ :
        (R : ℕ) →
        leq-norm-series-ℂ series-auxiliary-ℂ
          ( real-ℕ R)
          ( real-ℕ (constant-auxiliary-ℂ *ℕ exp-ℕ 3 (K *ℕ R)))
      leq-norm-series-auxiliary-ℂ R N =
        trans
          ( preserves-leq-sum-fin-sequence-ℝ N
            ( λ k →
              magnitude-ℂ (series-auxiliary-ℂ (nat-Fin N k)) *ℝ
              power-ℝ (nat-Fin N k) (real-ℕ R))
            ( λ k → real-ℕ constant-auxiliary-ℂ *ℝ term-exp-ℝ y (nat-Fin N k))
            ( λ k → leq-term (nat-Fin N k)))
          ( trans
            ( leq-eq-ℝ
              ( ( inv
                  ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
                    ℝ₀ N
                    ( real-ℕ constant-auxiliary-ℂ)
                    ( λ k → term-exp-ℝ y (nat-Fin N k)))) ∙
                ( ap
                  ( real-ℕ constant-auxiliary-ℂ *ℝ_)
                  ( eq-sum-fin-sequence-sum-ℕ-Commutative-Ring ℝ₀ N
                    ( term-exp-ℝ y)))))
            ( trans
              ( preserves-leq-left-mul-ℝ⁰⁺
                ( nonnegative-real-ℕ constant-auxiliary-ℂ)
                ( leq-partial-sum-exp-real-ℕ (K *ℕ R) N))
              ( leq-eq-ℝ
                ( mul-real-ℕ constant-auxiliary-ℂ (exp-ℕ 3 (K *ℕ R))))))
        where
        trans : {a b c : ℝ lzero} → leq-ℝ a b → leq-ℝ b c → leq-ℝ a c
        trans {a} {b} {c} u v = transitive-leq-ℝ a b c v u
        y : ℝ lzero
        y = real-ℕ (K *ℕ R)
        leq-term :
          (k : ℕ) →
          leq-ℝ
            ( magnitude-ℂ (series-auxiliary-ℂ k) *ℝ power-ℝ k (real-ℕ R))
            ( real-ℕ constant-auxiliary-ℂ *ℝ term-exp-ℝ y k)
        leq-term k =
          trans
            ( preserves-leq-right-mul-ℝ⁰⁺
              ( power-ℝ⁰⁺ k (nonnegative-real-ℕ R))
              ( leq-magnitude-series-auxiliary-ℂ k))
            ( leq-eq-ℝ
              ( ( associative-mul-ℝ _ _ _) ∙
                ( ap
                  ( real-ℕ constant-auxiliary-ℂ *ℝ_)
                  ( eq-mul-power-term-exp-ℝ R k))))
```

## 補助函数の冪級数

$\lvert p\rvert \le B$，$\lvert a + b\beta\rvert \le K$（$K \in \mathbb{N}$）なら，係数列
$F_k = \sum_{a,b} p(a,b)\rho_{ab}^k / k!$（$\rho_{ab} = a + b\beta$）が次を満たす．

- 指数型：$\lvert F_k\rvert \cdot k! \le nB \cdot K^k$（$n = (L+1)^2$）．
- すべての $t, h$ で，$D^t F$ の $h\lambda$ での値は $F_t(h)$．
  $E(\rho_{ab}h\lambda) = \alpha^{ah}\gamma^{bh}$ は指数函数の加法公式から出る．
- すべての自然数 $R$ で $\lVert F\rVert_R \le nB \cdot 3^{KR}$（$e^{KR} \le 3^{KR}$）．

$R$ を自然数にしたので，$3^{\lceil KR\rceil}$ ではなく $3^{KR}$ と書ける．また $\sum\lvert p\rvert$ は上界 $nB$ に置き換えてある．

```agda
opaque
  auxiliary-series-ℂ :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (λ' β : ℂ lzero) (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (K : ℕ) →
    ( (a b : Fin (succ-ℕ L)) →
      leq-ℝ (magnitude-ℂ (node-auxiliary-ℂ L β a b)) (real-ℕ K)) →
    Σ ( ℕ → ℂ lzero)
      ( λ F →
        ( is-exponential-type-sequence-ℂ F
          ( number-of-unknowns-auxiliary L *ℕ B)
          ( K)) ×
        ( ( (t h : ℕ) →
            is-value-series-ℂ
              ( iterated-derivative-series-ℂ t F)
              ( mul-ℂ (complex-ℕ h) λ')
              ( auxiliary-value-ℂ L p (E λ') β (E (mul-ℂ β λ')) t h)) ×
          ( (R : ℕ) →
            leq-norm-series-ℂ F
              ( real-ℕ R)
              ( real-ℕ
                ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ exp-ℕ 3 (K *ℕ R))))))
  auxiliary-series-ℂ E HE λ' β L p B HB K HK =
    ( series-auxiliary-ℂ L p β ,
      is-exponential-type-series-auxiliary-ℂ L p β B HB K HK ,
      ( λ t h → is-value-iterated-derivative-series-auxiliary-ℂ L p β E HE λ' t h) ,
      leq-norm-series-auxiliary-ℂ L p β B HB K HK)
```

## 参考文献

- 証明は自前の構成で，特定の文献には依っていない（冪級数の項ごとの微分，有限和と極限の交換，
  $\sum_k \lvert F_k\rvert R^k \le nB\,e^{KR}$ という標準的な議論を，明示的な評価で書いたもの）．
- $F^{(t)}(h\lambda) = F_t(h)$ が指数函数の加法性だけで出ること，$\lVert e^{\rho z}\rVert_R = e^{\lvert\rho\rvert R}$ による評価，
  $F$ を指数型の係数列として持つことは，このプロジェクトでの構成（STRUCTURE.md §4.1）．
- このプロジェクトの既存の補題：加法公式 `add-exponential-function-ℂ` と `term-exp-add-ℂ`，
  `is-limit-magnitude-sequence-ℂ`，`GelfondSchneider.Sums.Reindexing` の
  `commute-sum-fin-sequence-type-Commutative-Ring`（`partial-sum-iterated-derivative-auxiliary-ℂ`），
  `GelfondSchneider.Sums.Inequalities` の三角不等式と `leq-bound-sum-fin-sequence-ℝ`
  （`leq-magnitude-double-sum-auxiliary-ℂ`）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `commutative-algebra/sums-of-finite-sequences-of-elements-commutative-rings`
  （`left-` / `right-distributive-mul-sum-fin-sequence-type-Commutative-Ring`，`htpy-sum-…`），
  `real-numbers/sums-of-finite-sequences-of-real-numbers`（`preserves-leq-sum-fin-sequence-ℝ`），
  `real-numbers/absolute-value-real-numbers`（`abs-neg-ℝ`，`abs-real-ℝ⁰⁺`），
  `complex-numbers/magnitude-complex-numbers`（`magnitude-complex-ℝ`，`distributive-magnitude-mul-ℂ`）．
