# 冪級数の評価の補助：Cauchy の不等式（ℓ¹ 形）

`GelfondSchneider.Gelfond.Schwarz` の補助モジュール．

$D^t g$ の $w$ での値 $y$ について，$\lvert w\rvert + 1 \le r$，$c \ge 0$，すべての $n$ で
$c \sum_{k<n}\lvert g_k\rvert r^k \le Y$ なら $c\lvert y\rvert \le t!\,Y$（`cauchy-estimate-series-ℂ`）．

- $D^t g$ の係数は $(D^t g)_k = p(k,t)\, g_{k+t}$，$p(k,t) = (k+1)(k+2)\cdots(k+t)$（`rising-ℕ`）．
- $p$ は Pascal 型の漸化式 $p(k+1,t+1) = p(k,t+1) + (t+1)\,p(k+1,t)$ を満たし，$p(0,t) = t!$．
- これから $x \ge 0$ について $p(k,t)\,x^k \le t!\,(x+1)^{k+t}$（$\binom{k+t}{t}x^k \le (1+x)^{k+t}$ にあたる）．

```agda
{-# OPTIONS --lossy-unification #-}

module GelfondSchneider.Gelfond.Schwarz.Cauchy where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.binary-transport

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.factorials

open import commutative-algebra.commutative-rings

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.addition-nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Sums.NaturalIndexed
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Analysis.Exponential.Addition.CauchyProduct
open import GelfondSchneider.Gelfond.Schwarz.Limits
open import GelfondSchneider.Gelfond.Schwarz.Basics
```

</details>

## 上昇階乗

```agda
rising-ℕ : ℕ → ℕ → ℕ
rising-ℕ k zero-ℕ = 1
rising-ℕ k (succ-ℕ t) = succ-ℕ k *ℕ rising-ℕ (succ-ℕ k) t

abstract
  left-swap-mul-ℕ : (a b c : ℕ) → a *ℕ (b *ℕ c) ＝ b *ℕ (a *ℕ c)
  left-swap-mul-ℕ a b c =
    ( inv (associative-mul-ℕ a b c)) ∙
    ( ap (_*ℕ c) (commutative-mul-ℕ a b)) ∙
    ( associative-mul-ℕ b a c)

  shift-rising-ℕ :
    (k t : ℕ) →
    succ-ℕ k *ℕ rising-ℕ (succ-ℕ k) t ＝ (succ-ℕ k +ℕ t) *ℕ rising-ℕ k t
  shift-rising-ℕ k zero-ℕ = refl
  shift-rising-ℕ k (succ-ℕ t) =
    ( ap (succ-ℕ k *ℕ_) (shift-rising-ℕ (succ-ℕ k) t)) ∙
    ( ap
      ( λ m → succ-ℕ k *ℕ (m *ℕ rising-ℕ (succ-ℕ k) t))
      ( left-successor-law-add-ℕ (succ-ℕ k) t)) ∙
    ( left-swap-mul-ℕ (succ-ℕ k) (succ-ℕ k +ℕ succ-ℕ t) _)

  pascal-rising-ℕ :
    (k t : ℕ) →
    rising-ℕ (succ-ℕ k) (succ-ℕ t) ＝
    rising-ℕ k (succ-ℕ t) +ℕ succ-ℕ t *ℕ rising-ℕ (succ-ℕ k) t
  pascal-rising-ℕ k t =
    ( shift-rising-ℕ (succ-ℕ k) t) ∙
    ( ap (_*ℕ rising-ℕ (succ-ℕ k) t) (left-successor-law-add-ℕ (succ-ℕ k) t)) ∙
    ( right-distributive-mul-add-ℕ (succ-ℕ k) (succ-ℕ t) _)

  rising-zero-ℕ : (t : ℕ) → rising-ℕ 0 t ＝ factorial-ℕ t
  rising-zero-ℕ zero-ℕ = refl
  rising-zero-ℕ (succ-ℕ t) =
    ( shift-rising-ℕ 0 t) ∙
    ( ap-mul-ℕ (commutative-add-ℕ 1 t) (rising-zero-ℕ t)) ∙
    ( commutative-mul-ℕ (succ-ℕ t) (factorial-ℕ t))
```

## 繰り返し微分の係数の絶対値

```agda
abstract
  magnitude-iterated-derivative-series-ℂ :
    (t : ℕ) (g : ℕ → ℂ lzero) (k : ℕ) →
    magnitude-ℂ (iterated-derivative-series-ℂ t g k) ＝
    real-ℕ (rising-ℕ k t) *ℝ magnitude-ℂ (g (k +ℕ t))
  magnitude-iterated-derivative-series-ℂ zero-ℕ g k =
    inv (left-unit-law-mul-ℝ _)
  magnitude-iterated-derivative-series-ℂ (succ-ℕ t) g k =
    ( distributive-magnitude-mul-ℂ _ _) ∙
    ( ap-mul-ℝ
      ( magnitude-complex-ℕ (succ-ℕ k))
      ( magnitude-iterated-derivative-series-ℂ t g (succ-ℕ k))) ∙
    ( inv (associative-mul-ℝ _ _ _)) ∙
    ( ap-mul-ℝ
      ( mul-real-ℕ _ _)
      ( ap (λ m → magnitude-ℂ (g m)) (left-successor-law-add-ℕ k t)))
```

## 上昇階乗と冪の不等式

$x \ge 0$，$y = x + 1$ について $p(k,t)\,x^k \le t!\,y^{k+t}$．$t$ についての帰納法の中で $k$ についての帰納法を行う．

```agda
module _
  (x : ℝ⁰⁺ lzero)
  where

  private
    xr : ℝ lzero
    xr = real-ℝ⁰⁺ x

    y⁰⁺ : ℝ⁰⁺ lzero
    y⁰⁺ = x +ℝ⁰⁺ one-ℝ⁰⁺

    y : ℝ lzero
    y = real-ℝ⁰⁺ y⁰⁺

    open inequality-reasoning-Large-Poset ℝ-Large-Poset

  abstract
    leq-rising-power-ℝ :
      (t k : ℕ) →
      leq-ℝ
        ( real-ℕ (rising-ℕ k t) *ℝ power-ℝ k xr)
        ( real-ℕ (factorial-ℕ t) *ℝ power-ℝ (k +ℕ t) y)
    leq-rising-power-ℝ zero-ℕ k =
      preserves-leq-left-mul-ℝ⁰⁺
        ( nonnegative-real-ℕ 1)
        ( preserves-leq-power-real-ℝ⁰⁺ k x y⁰⁺
          ( leq-left-add-real-ℝ⁰⁺ xr one-ℝ⁰⁺))
    leq-rising-power-ℝ (succ-ℕ t) zero-ℕ =
      binary-tr leq-ℝ
        ( ap (λ m → real-ℕ m *ℝ power-ℝ 0 xr) (inv (rising-zero-ℕ (succ-ℕ t))))
        ( refl)
        ( preserves-leq-left-mul-ℝ⁰⁺
          ( nonnegative-real-ℕ (factorial-ℕ (succ-ℕ t)))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-power-real-ℝ⁰⁺ (0 +ℕ succ-ℕ t) one-ℝ⁰⁺ y⁰⁺
              ( leq-right-add-real-ℝ⁰⁺ one-ℝ x))
            ( leq-eq-ℝ
              ( power-one-ℝ 0 ∙ inv (power-one-ℝ (0 +ℕ succ-ℕ t))))))
    leq-rising-power-ℝ (succ-ℕ t) (succ-ℕ k) =
      chain-of-inequalities
        real-ℕ (rising-ℕ (succ-ℕ k) (succ-ℕ t)) *ℝ power-ℝ (succ-ℕ k) xr
        ≤ ( A *ℝ power-ℝ k xr) *ℝ xr +ℝ
          T1 *ℝ (B *ℝ power-ℝ (succ-ℕ k) xr)
          by leq-eq-ℝ step-1
        ≤ ( P *ℝ Y) *ℝ xr +ℝ T1 *ℝ (F *ℝ power-ℝ (succ-ℕ k +ℕ t) y)
          by
            preserves-leq-add-ℝ
              ( preserves-leq-right-mul-ℝ⁰⁺ x
                ( leq-rising-power-ℝ (succ-ℕ t) k))
              ( preserves-leq-left-mul-ℝ⁰⁺
                ( nonnegative-real-ℕ (succ-ℕ t))
                ( leq-rising-power-ℝ t (succ-ℕ k)))
        ≤ real-ℕ (factorial-ℕ (succ-ℕ t)) *ℝ
          power-ℝ (succ-ℕ k +ℕ succ-ℕ t) y
          by leq-eq-ℝ step-3
      where
      A B T1 F P Y : ℝ lzero
      A = real-ℕ (rising-ℕ k (succ-ℕ t))
      B = real-ℕ (rising-ℕ (succ-ℕ k) t)
      T1 = real-ℕ (succ-ℕ t)
      F = real-ℕ (factorial-ℕ t)
      P = real-ℕ (factorial-ℕ (succ-ℕ t))
      Y = power-ℝ (k +ℕ succ-ℕ t) y
      step-1 :
        real-ℕ (rising-ℕ (succ-ℕ k) (succ-ℕ t)) *ℝ power-ℝ (succ-ℕ k) xr ＝
        ( A *ℝ power-ℝ k xr) *ℝ xr +ℝ T1 *ℝ (B *ℝ power-ℝ (succ-ℕ k) xr)
      step-1 =
        ( ap
          ( λ m → real-ℕ m *ℝ power-ℝ (succ-ℕ k) xr)
          ( pascal-rising-ℕ k t)) ∙
        ( ap-mul-ℝ
          ( ( inv (add-real-ℕ _ _)) ∙
            ( ap-add-ℝ refl (inv (mul-real-ℕ _ _))))
          ( refl)) ∙
        ( right-distributive-mul-add-ℝ _ _ _) ∙
        ( ap-add-ℝ
          ( ( ap-mul-ℝ refl (power-succ-ℝ k xr)) ∙
            ( inv (associative-mul-ℝ _ _ _)))
          ( associative-mul-ℝ _ _ _))
      step-3 :
        ( P *ℝ Y) *ℝ xr +ℝ T1 *ℝ (F *ℝ power-ℝ (succ-ℕ k +ℕ t) y) ＝
        P *ℝ power-ℝ (succ-ℕ k +ℕ succ-ℕ t) y
      step-3 =
        ( ap-add-ℝ
          ( refl)
          ( ( inv (associative-mul-ℝ _ _ _)) ∙
            ( ap-mul-ℝ
              ( ( commutative-mul-ℝ _ _) ∙
                ( mul-real-ℕ _ _))
              ( ap (λ m → power-ℝ m y) (left-successor-law-add-ℕ k t))))) ∙
        ( ap-add-ℝ refl (inv (right-unit-law-mul-ℝ _))) ∙
        ( inv (left-distributive-mul-add-ℝ _ _ _)) ∙
        ( associative-mul-ℝ _ _ _) ∙
        ( ap-mul-ℝ
          ( refl)
          ( ( inv (power-succ-ℝ (k +ℕ succ-ℕ t) y)) ∙
            ( ap
              ( λ m → power-ℝ m y)
              ( inv (left-successor-law-add-ℕ k (succ-ℕ t))))))
```

## 和の添字をずらす不等式

```agda
abstract
  leq-shift-sum-ℕ-ℝ :
    (t n : ℕ) (a : ℕ → ℝ lzero) → ((k : ℕ) → is-nonnegative-ℝ (a k)) →
    leq-ℝ (sum-ℝ₀ n (λ k → a (t +ℕ k))) (sum-ℝ₀ (t +ℕ n) a)
  leq-shift-sum-ℕ-ℝ t n a H =
    tr
      ( leq-ℝ (sum-ℝ₀ n (λ k → a (t +ℕ k))))
      ( inv (split-sum-ℕ-Commutative-Ring ℝ₀ t n a))
      ( leq-right-add-real-ℝ⁰⁺ _ (sum-ℝ₀ t a , is-nonnegative-sum-ℕ-ℝ t a H))
```

## Cauchy の不等式

```agda
module _
  (g : ℕ → ℂ lzero) (t : ℕ) (w : ℂ lzero)
  (r : ℝ lzero) (w+1≤r : leq-ℝ (magnitude-ℂ w +ℝ one-ℝ) r)
  where

  nonnegative-radius-cauchy-estimate-series-ℂ : ℝ⁰⁺ lzero
  nonnegative-radius-cauchy-estimate-series-ℂ =
    ( r ,
      transitive-leq-ℝ _ _ _
        ( w+1≤r)
        ( is-nonnegative-real-ℝ⁰⁺
          ( nonnegative-magnitude-ℂ w +ℝ⁰⁺ one-ℝ⁰⁺)))

  abstract
    leq-norm-term-iterated-derivative-series-ℂ :
      (k : ℕ) →
      leq-ℝ
        ( magnitude-ℂ (term-series-ℂ (iterated-derivative-series-ℂ t g) w k))
        ( real-ℕ (factorial-ℕ t) *ℝ norm-term-series-ℂ g r (t +ℕ k))
    leq-norm-term-iterated-derivative-series-ℂ k =
      transitive-leq-ℝ _ _ _
        ( leq-eq-ℝ
          ( ( left-swap-mul-ℝ _ _ _) ∙
            ( ap
              ( λ m → real-ℕ (factorial-ℕ t) *ℝ norm-term-series-ℂ g r m)
              ( commutative-add-ℕ k t))))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( nonnegative-magnitude-ℂ (g (k +ℕ t)))
            ( transitive-leq-ℝ _ _ _
              ( preserves-leq-left-mul-ℝ⁰⁺
                ( nonnegative-real-ℕ (factorial-ℕ t))
                ( preserves-leq-power-real-ℝ⁰⁺ (k +ℕ t)
                  ( nonnegative-magnitude-ℂ w +ℝ⁰⁺ one-ℝ⁰⁺)
                  ( nonnegative-radius-cauchy-estimate-series-ℂ)
                  ( w+1≤r)))
              ( leq-rising-power-ℝ (nonnegative-magnitude-ℂ w) t k)))
          ( leq-eq-ℝ
            ( ( magnitude-term-series-ℂ _ w k) ∙
              ( ap-mul-ℝ (magnitude-iterated-derivative-series-ℂ t g k) refl) ∙
              ( associative-mul-ℝ _ _ _) ∙
              ( left-swap-mul-ℝ _ _ _))))

    leq-magnitude-partial-sum-iterated-derivative-series-ℂ :
      (n : ℕ) →
      leq-ℝ
        ( magnitude-ℂ
          ( partial-sum-series-ℂ (iterated-derivative-series-ℂ t g) w n))
        ( real-ℕ (factorial-ℕ t) *ℝ partial-norm-series-ℂ g r (t +ℕ n))
    leq-magnitude-partial-sum-iterated-derivative-series-ℂ n =
      transitive-leq-ℝ _ _ _
        ( transitive-leq-ℝ _ _ _
          ( leq-eq-ℝ
            ( ap-mul-ℝ refl (inv (eq-partial-norm-series-ℂ g r (t +ℕ n)))))
          ( transitive-leq-ℝ _ _ _
            ( preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ (factorial-ℕ t))
              ( leq-shift-sum-ℕ-ℝ t n (norm-term-series-ℂ g r)
                ( is-nonnegative-norm-term-series-ℂ g
                  ( nonnegative-radius-cauchy-estimate-series-ℂ))))
            ( leq-eq-ℝ
              ( inv (left-mul-sum-ℕ-Commutative-Ring ℝ₀ n _ _)))))
        ( transitive-leq-ℝ _ _ _
          ( preserves-leq-sum-ℕ-ℝ n _ _
            ( λ k _ → leq-norm-term-iterated-derivative-series-ℂ k))
          ( transitive-leq-ℝ _ _ _
            ( triangle-inequality-sum-ℕ-ℂ n _)
            ( leq-eq-ℝ
              ( ap magnitude-ℂ (eq-partial-sum-series-ℂ _ w n)))))

    cauchy-estimate-series-ℂ :
      (y : ℂ lzero) →
      is-value-series-ℂ (iterated-derivative-series-ℂ t g) w y →
      (c : ℝ⁰⁺ lzero) (Y : ℝ lzero) →
      ((n : ℕ) → leq-ℝ (real-ℝ⁰⁺ c *ℝ partial-norm-series-ℂ g r n) Y) →
      leq-ℝ (real-ℝ⁰⁺ c *ℝ magnitude-ℂ y) (real-ℕ (factorial-ℕ t) *ℝ Y)
    cauchy-estimate-series-ℂ y H c Y K =
      leq-mul-magnitude-limit-sequence-ℂ _ y H c _
        ( λ n →
          transitive-leq-ℝ _ _ _
            ( preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ (factorial-ℕ t))
              ( K (t +ℕ n)))
            ( transitive-leq-ℝ _ _ _
              ( leq-eq-ℝ (left-swap-mul-ℝ _ _ _))
              ( preserves-leq-left-mul-ℝ⁰⁺ c
                ( leq-magnitude-partial-sum-iterated-derivative-series-ℂ n))))
```

## 参考文献

- Cauchy の不等式の ℓ¹ 形 $\lvert g^{(t)}(w)\rvert \le t!\lVert g\rVert_{\lvert w\rvert+1}$
  （$\binom{k}{t}x^{k-t} \le (1+x)^k$ による）— このプロジェクトでの構成（STRUCTURE.md §4）で，特定の文献には依っていない．
  ここでの上昇階乗の Pascal 型の漸化式による帰納法の組み立ても自前のもの．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/powers-real-numbers`（`preserves-leq-power-real-ℝ⁰⁺`，`power-succ-ℝ`，`power-one-ℝ`），
  `elementary-number-theory/factorials`（`factorial-ℕ` の定義）．
