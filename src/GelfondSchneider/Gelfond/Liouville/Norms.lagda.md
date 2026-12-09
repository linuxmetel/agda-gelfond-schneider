# 座標の sup ノルムの評価

座標系 $S$（次元 $d$，大きさ $U$ = `size-coordinate-system-ℂ S`）の整数ベクトルについて，

- $\lvert (vw)_m \rvert \le \lVert v\rVert_\infty \lVert w\rVert_\infty \, U$
  （$\lvert (vw)_m\rvert \le \sum_j \sum_l \lvert v_j\rvert\lvert w_l\rvert\lvert s_{jlm}\rvert$，
  $\sum_j\sum_l \lvert s_{jlm}\rvert \le \sum_{j,l,m'} \lvert s_{jlm'}\rvert \le U$）
- $\lVert v\rVert_\infty \le X$ なら $\lVert v^i\rVert_\infty \le (U(X+1))^{i+1}$

を示す．

```agda
module GelfondSchneider.Gelfond.Liouville.Norms where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import complex-numbers.complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Sums.Inequalities
open import GelfondSchneider.Gelfond.Parameters.Inequalities
```

</details>

## 有限列の最大値と和（ℕ）

```agda
abstract
  leq-max-Fin-ℕ :
    (n : ℕ) (f : Fin n → ℕ) (i : Fin n) → leq-ℕ (f i) (max-Fin-ℕ n f)
  leq-max-Fin-ℕ (succ-ℕ n) f (inl i) =
    transitive-leq-ℕ
      ( f (inl i))
      ( max-Fin-ℕ n (f ∘ inl))
      ( max-Fin-ℕ (succ-ℕ n) f)
      ( right-leq-max-ℕ (f (inr star)) (max-Fin-ℕ n (f ∘ inl)))
      ( leq-max-Fin-ℕ n (f ∘ inl) i)
  leq-max-Fin-ℕ (succ-ℕ n) f (inr star) =
    left-leq-max-ℕ (f (inr star)) (max-Fin-ℕ n (f ∘ inl))

  leq-bound-max-Fin-ℕ :
    (n : ℕ) (f : Fin n → ℕ) (c : ℕ) →
    ((i : Fin n) → leq-ℕ (f i) c) → leq-ℕ (max-Fin-ℕ n f) c
  leq-bound-max-Fin-ℕ zero-ℕ f c H = leq-zero-ℕ c
  leq-bound-max-Fin-ℕ (succ-ℕ n) f c H =
    leq-max-ℕ c (f (inr star)) (max-Fin-ℕ n (f ∘ inl))
      ( H (inr star))
      ( leq-bound-max-Fin-ℕ n (f ∘ inl) c (H ∘ inl))

  preserves-leq-sum-fin-sequence-ℕ :
    (n : ℕ) (f g : Fin n → ℕ) → ((i : Fin n) → leq-ℕ (f i) (g i)) →
    leq-ℕ (sum-fin-sequence-ℕ n f) (sum-fin-sequence-ℕ n g)
  preserves-leq-sum-fin-sequence-ℕ zero-ℕ f g H = refl-leq-ℕ 0
  preserves-leq-sum-fin-sequence-ℕ (succ-ℕ n) f g H =
    preserves-leq-add-ℕ
      { sum-fin-sequence-ℕ n (f ∘ inl)}
      { sum-fin-sequence-ℕ n (g ∘ inl)}
      { f (inr star)}
      { g (inr star)}
      ( preserves-leq-sum-fin-sequence-ℕ n (f ∘ inl) (g ∘ inl) (H ∘ inl))
      ( H (inr star))

  left-distributive-mul-sum-fin-sequence-ℕ :
    (n c : ℕ) (f : Fin n → ℕ) →
    c *ℕ sum-fin-sequence-ℕ n f ＝ sum-fin-sequence-ℕ n (λ i → c *ℕ f i)
  left-distributive-mul-sum-fin-sequence-ℕ zero-ℕ c f = right-zero-law-mul-ℕ c
  left-distributive-mul-sum-fin-sequence-ℕ (succ-ℕ n) c f =
    ( left-distributive-mul-add-ℕ c
      ( sum-fin-sequence-ℕ n (f ∘ inl))
      ( f (inr star))) ∙
    ( ap
      ( _+ℕ (c *ℕ f (inr star)))
      ( left-distributive-mul-sum-fin-sequence-ℕ n c (f ∘ inl)))
```

## 座標系の sup ノルム

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  private
    d : ℕ
    d = dim-coordinate-system-ℂ S

    s : Fin d → Fin d → Fin d → ℤ
    s = structure-constant-coordinate-system-ℂ S

    U : ℕ
    U = size-coordinate-system-ℂ S

    T : ℕ
    T =
      sum-fin-sequence-ℕ d
        ( λ j →
          sum-fin-sequence-ℕ d
            ( λ l → sum-fin-sequence-ℕ d (λ m → abs-ℤ (s j l m))))

    Uu : ℕ
    Uu = sum-fin-sequence-ℕ d (λ l → abs-ℤ (unit-coordinate-system-ℂ S l))

    R : ℕ
    R =
      ( sum-fin-sequence-ℕ k
        ( λ i →
          sum-fin-sequence-ℕ d
            ( λ l → abs-ℤ (numerator-coordinate-system-ℂ S i l)))) +ℕ
      ( sum-fin-sequence-ℕ k (denominator-coordinate-system-ℂ S))

  abstract
    leq-one-size-coordinate-system-ℂ : leq-ℕ 1 U
    leq-one-size-coordinate-system-ℂ = star

    leq-abs-sup-norm-vector-coordinate-system-ℂ :
      (v : vector-coordinate-system-ℂ S) (l : Fin d) →
      leq-ℕ (abs-ℤ (v l)) (sup-norm-vector-coordinate-system-ℂ S v)
    leq-abs-sup-norm-vector-coordinate-system-ℂ v l =
      leq-max-Fin-ℕ d (λ l' → abs-ℤ (v l')) l

    leq-sup-norm-bound-vector-coordinate-system-ℂ :
      (v : vector-coordinate-system-ℂ S) (c : ℕ) →
      ((l : Fin d) → leq-ℕ (abs-ℤ (v l)) c) →
      leq-ℕ (sup-norm-vector-coordinate-system-ℂ S v) c
    leq-sup-norm-bound-vector-coordinate-system-ℂ v c =
      leq-bound-max-Fin-ℕ d (λ l → abs-ℤ (v l)) c

    leq-structure-constants-size-coordinate-system-ℂ : leq-ℕ T U
    leq-structure-constants-size-coordinate-system-ℂ =
      concatenate-leq-ℕ T (T +ℕ (Uu +ℕ R)) U
        ( leq-add-ℕ T (Uu +ℕ R))
        ( succ-leq-ℕ (T +ℕ (Uu +ℕ R)))

    leq-sup-norm-unit-size-coordinate-system-ℂ :
      leq-ℕ (sup-norm-vector-coordinate-system-ℂ S (unit-coordinate-system-ℂ S)) U
    leq-sup-norm-unit-size-coordinate-system-ℂ =
      leq-sup-norm-bound-vector-coordinate-system-ℂ
        ( unit-coordinate-system-ℂ S)
        ( U)
        ( λ l →
          concatenate-leq-ℕ
            ( abs-ℤ (unit-coordinate-system-ℂ S l))
            ( Uu)
            ( U)
            ( leq-sum-fin-sequence-ℕ d
              ( λ l' → abs-ℤ (unit-coordinate-system-ℂ S l'))
              ( l))
            ( concatenate-leq-ℕ Uu (T +ℕ (Uu +ℕ R)) U
              ( concatenate-leq-ℕ Uu (Uu +ℕ R) (T +ℕ (Uu +ℕ R))
                ( leq-add-ℕ Uu R)
                ( leq-add-ℕ' (Uu +ℕ R) T))
              ( succ-leq-ℕ (T +ℕ (Uu +ℕ R)))))
```

### 積の座標

```agda
    leq-coordinate-mul-vector-coordinate-system-ℂ :
      (v w : vector-coordinate-system-ℂ S) (m : Fin d) →
      leq-ℕ
        ( abs-ℤ (mul-vector-coordinate-system-ℂ S v w m))
        ( ( sup-norm-vector-coordinate-system-ℂ S v *ℕ
            sup-norm-vector-coordinate-system-ℂ S w) *ℕ
          U)
    leq-coordinate-mul-vector-coordinate-system-ℂ v w m =
      concatenate-leq-ℕ
        ( abs-ℤ (mul-vector-coordinate-system-ℂ S v w m))
        ( sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (G j l))))
        ( P *ℕ U)
        ( concatenate-leq-ℕ
          ( abs-ℤ (mul-vector-coordinate-system-ℂ S v w m))
          ( sum-fin-sequence-ℕ d (λ j → abs-ℤ (F j)))
          ( sum-fin-sequence-ℕ d
            ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (G j l))))
          ( leq-abs-sum-fin-sequence-ℤ d F)
          ( preserves-leq-sum-fin-sequence-ℕ d
            ( λ j → abs-ℤ (F j))
            ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (G j l)))
            ( λ j → leq-abs-sum-fin-sequence-ℤ d (G j))))
        ( concatenate-leq-ℕ
          ( sum-fin-sequence-ℕ d
            ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (G j l))))
          ( sum-fin-sequence-ℕ d
            ( λ j → sum-fin-sequence-ℕ d (λ l → P *ℕ abs-ℤ (s j l m))))
          ( P *ℕ U)
          ( preserves-leq-sum-fin-sequence-ℕ d _ _
            ( λ j →
              preserves-leq-sum-fin-sequence-ℕ d _ _
                ( λ l → leq-term j l)))
          ( concatenate-eq-leq-ℕ
            ( P *ℕ U)
            ( ( htpy-sum-fin-sequence-ℕ d
                ( λ j →
                  inv
                    ( left-distributive-mul-sum-fin-sequence-ℕ d P
                      ( λ l → abs-ℤ (s j l m))))) ∙
              ( inv
                ( left-distributive-mul-sum-fin-sequence-ℕ d P
                  ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (s j l m))))))
            ( preserves-leq-right-mul-ℕ P
              ( sum-fin-sequence-ℕ d
                ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (s j l m))))
              ( U)
              ( concatenate-leq-ℕ
                ( sum-fin-sequence-ℕ d
                  ( λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (s j l m))))
                ( T)
                ( U)
                ( preserves-leq-sum-fin-sequence-ℕ d _ _
                  ( λ j →
                    preserves-leq-sum-fin-sequence-ℕ d _ _
                      ( λ l →
                        leq-sum-fin-sequence-ℕ d
                          ( λ m' → abs-ℤ (s j l m'))
                          ( m))))
                ( leq-structure-constants-size-coordinate-system-ℂ)))))
      where
      P : ℕ
      P =
        sup-norm-vector-coordinate-system-ℂ S v *ℕ
        sup-norm-vector-coordinate-system-ℂ S w

      G : Fin d → Fin d → ℤ
      G j l = mul-ℤ (mul-ℤ (v j) (w l)) (s j l m)

      F : Fin d → ℤ
      F j = sum-ℤ d (G j)

      leq-term :
        (j l : Fin d) → leq-ℕ (abs-ℤ (G j l)) (P *ℕ abs-ℤ (s j l m))
      leq-term j l =
        concatenate-eq-leq-ℕ
          ( P *ℕ abs-ℤ (s j l m))
          ( ( multiplicative-abs-ℤ (mul-ℤ (v j) (w l)) (s j l m)) ∙
            ( ap (_*ℕ abs-ℤ (s j l m)) (multiplicative-abs-ℤ (v j) (w l))))
          ( preserves-leq-left-mul-ℕ
            ( abs-ℤ (s j l m))
            ( abs-ℤ (v j) *ℕ abs-ℤ (w l))
            ( P)
            ( preserves-leq-mul-ℕ
              ( abs-ℤ (v j))
              ( sup-norm-vector-coordinate-system-ℂ S v)
              ( abs-ℤ (w l))
              ( sup-norm-vector-coordinate-system-ℂ S w)
              ( leq-abs-sup-norm-vector-coordinate-system-ℂ v j)
              ( leq-abs-sup-norm-vector-coordinate-system-ℂ w l)))
```

### 冪

```agda
    leq-sup-norm-power-vector-coordinate-system-ℂ :
      (X : ℕ) (v : vector-coordinate-system-ℂ S) →
      leq-ℕ (sup-norm-vector-coordinate-system-ℂ S v) X →
      (i : ℕ) →
      leq-ℕ
        ( sup-norm-vector-coordinate-system-ℂ S
          ( power-vector-coordinate-system-ℂ S i v))
        ( exp-ℕ (U *ℕ succ-ℕ X) (succ-ℕ i))
    leq-sup-norm-power-vector-coordinate-system-ℂ X v H zero-ℕ =
      concatenate-leq-eq-ℕ
        ( sup-norm-vector-coordinate-system-ℂ S (unit-coordinate-system-ℂ S))
        ( concatenate-leq-ℕ
          ( sup-norm-vector-coordinate-system-ℂ S (unit-coordinate-system-ℂ S))
          ( U)
          ( U *ℕ succ-ℕ X)
          ( leq-sup-norm-unit-size-coordinate-system-ℂ)
          ( leq-mul-ℕ X U))
        ( inv (left-unit-law-mul-ℕ (U *ℕ succ-ℕ X)))
    leq-sup-norm-power-vector-coordinate-system-ℂ X v H (succ-ℕ i) =
      leq-sup-norm-bound-vector-coordinate-system-ℂ
        ( power-vector-coordinate-system-ℂ S (succ-ℕ i) v)
        ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
        ( λ m →
          concatenate-leq-ℕ
            ( abs-ℤ (power-vector-coordinate-system-ℂ S (succ-ℕ i) v m))
            ( ( sup-norm-vector-coordinate-system-ℂ S p *ℕ
                sup-norm-vector-coordinate-system-ℂ S v) *ℕ U)
            ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
            ( leq-coordinate-mul-vector-coordinate-system-ℂ p v m)
            ( concatenate-leq-ℕ
              ( ( sup-norm-vector-coordinate-system-ℂ S p *ℕ
                  sup-norm-vector-coordinate-system-ℂ S v) *ℕ U)
              ( (a *ℕ X) *ℕ U)
              ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
              ( preserves-leq-left-mul-ℕ U
                ( sup-norm-vector-coordinate-system-ℂ S p *ℕ
                  sup-norm-vector-coordinate-system-ℂ S v)
                ( a *ℕ X)
                ( preserves-leq-mul-ℕ
                  ( sup-norm-vector-coordinate-system-ℂ S p)
                  ( a)
                  ( sup-norm-vector-coordinate-system-ℂ S v)
                  ( X)
                  ( leq-sup-norm-power-vector-coordinate-system-ℂ X v H i)
                  ( H)))
              ( concatenate-eq-leq-ℕ
                ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
                ( associative-mul-ℕ a X U)
                ( preserves-leq-right-mul-ℕ a (X *ℕ U) Y
                  ( concatenate-eq-leq-ℕ Y
                    ( commutative-mul-ℕ X U)
                    ( preserves-leq-right-mul-ℕ U X (succ-ℕ X)
                      ( succ-leq-ℕ X)))))))
      where
      Y a : ℕ
      Y = U *ℕ succ-ℕ X
      a = exp-ℕ Y (succ-ℕ i)

      p : vector-coordinate-system-ℂ S
      p = power-vector-coordinate-system-ℂ S i v
```

## 参考文献

- 自前の評価で，特定の文献には依っていない．座標の ℓ¹ ノルムの劣乗法性（`Gelfond/CoordinateArithmetic`）を，
  sup ノルムと $U$ による形に置き換えたもの．
