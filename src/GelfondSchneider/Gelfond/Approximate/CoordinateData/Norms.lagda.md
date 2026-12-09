# データの上の ℓ¹ ノルムと sup ノルム

座標系の整数のデータ $\mathcal D$（`coordinate-data`，`Gelfond/Approximate/Definitions`）の整数ベクトルについて，
段階 A の `Gelfond/CoordinateArithmetic`「ℓ¹ ノルムと sup ノルム」の節と
`Gelfond/Liouville/Norms`「座標系の sup ノルム」の節を，データの上に移す．
字面は段階 A と同じで，`S` を `𝒟`，`-coordinate-system-ℂ` を `-coordinate-data` に読み替えたもの．

| 名前 | 内容 |
|---|---|
| `leq-sup-norm-l1-norm-vector-coordinate-data` | $\max_l \lvert v_l\rvert \le \lVert v\rVert_1$ |
| `leq-coordinate-sup-norm-vector-coordinate-data` | $\lvert v_l\rvert \le \lVert v\rVert_\infty$ |
| `leq-sup-norm-bound-vector-coordinate-data` | 各 $\lvert v_l\rvert \le c$ なら $\lVert v\rVert_\infty \le c$ |
| `leq-l1-norm-add-vector-coordinate-data` | $\lVert v + w\rVert_1 \le \lVert v\rVert_1 + \lVert w\rVert_1$ |
| `l1-norm-scalar-mul-vector-coordinate-data` | $\lVert kv\rVert_1 = \lvert k\rvert\,\lVert v\rVert_1$ |
| `leq-sum-structure-constant-size-coordinate-data` ほか | $\sum_m \lvert s_{jlm}\rvert$，$\lVert u\rVert_1$，$\lVert g_i\rVert_1$，$c_i$ は $U$ 以下 |
| `leq-l1-norm-mul-vector-coordinate-data'` | $\lVert vw\rVert_1 \le U\lVert v\rVert_1\lVert w\rVert_1$ |
| `leq-l1-norm-power-vector-coordinate-data'` | $\lVert v^n\rVert_1 \le U(U\lVert v\rVert_1)^n$ |
| `leq-coordinate-mul-vector-coordinate-data` | $\lvert (vw)_m\rvert \le \lVert v\rVert_\infty\lVert w\rVert_\infty U$ |
| `leq-sup-norm-power-vector-coordinate-data` | $\lVert v\rVert_\infty \le X \Rightarrow \lVert v^i\rVert_\infty \le (U(X+1))^{i+1}$ |

```agda
module GelfondSchneider.Gelfond.Approximate.CoordinateData.Norms where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions using (sum-ℤ)
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using
    ( right-distributive-mul-sum-fin-sequence-ℕ
    ; interchange-add-sum-fin-sequence-ℕ
    ; commute-sum-fin-sequence-ℕ
    ; leq-max-sum-Fin-ℕ)
open import GelfondSchneider.Sums.Inequalities
  using (leq-abs-sum-fin-sequence-ℤ)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using
    ( leq-max-Fin-ℕ
    ; leq-bound-max-Fin-ℕ
    ; preserves-leq-sum-fin-sequence-ℕ
    ; left-distributive-mul-sum-fin-sequence-ℕ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (concatenate-leq-ℕ)
```

</details>

## ℓ¹ ノルムと sup ノルムの基本

```agda
module _
  {k : ℕ} (𝒟 : coordinate-data k)
  where

  abstract
    leq-sup-norm-l1-norm-vector-coordinate-data :
      (v : vector-coordinate-data 𝒟) →
      sup-norm-vector-coordinate-data 𝒟 v ≤-ℕ
      l1-norm-vector-coordinate-data 𝒟 v
    leq-sup-norm-l1-norm-vector-coordinate-data v =
      leq-max-sum-Fin-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l))

    leq-coordinate-sup-norm-vector-coordinate-data :
      (v : vector-coordinate-data 𝒟) (l : Fin (dim-coordinate-data 𝒟)) →
      abs-ℤ (v l) ≤-ℕ sup-norm-vector-coordinate-data 𝒟 v
    leq-coordinate-sup-norm-vector-coordinate-data v =
      leq-max-Fin-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l))

    leq-sup-norm-bound-vector-coordinate-data :
      (v : vector-coordinate-data 𝒟) (c : ℕ) →
      ((l : Fin (dim-coordinate-data 𝒟)) → abs-ℤ (v l) ≤-ℕ c) →
      sup-norm-vector-coordinate-data 𝒟 v ≤-ℕ c
    leq-sup-norm-bound-vector-coordinate-data v c =
      leq-bound-max-Fin-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l)) c

    leq-l1-norm-add-vector-coordinate-data :
      (v w : vector-coordinate-data 𝒟) →
      l1-norm-vector-coordinate-data 𝒟 (add-vector-coordinate-data 𝒟 v w) ≤-ℕ
      l1-norm-vector-coordinate-data 𝒟 v +ℕ l1-norm-vector-coordinate-data 𝒟 w
    leq-l1-norm-add-vector-coordinate-data v w =
      concatenate-leq-eq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (add-vector-coordinate-data 𝒟 v w))
        ( preserves-leq-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( λ l → abs-ℤ (v l +ℤ w l))
          ( λ l → abs-ℤ (v l) +ℕ abs-ℤ (w l))
          ( λ l → subadditive-abs-ℤ (v l) (w l)))
        ( inv
          ( interchange-add-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( λ l → abs-ℤ (v l))
            ( λ l → abs-ℤ (w l))))

    l1-norm-scalar-mul-vector-coordinate-data :
      (n : ℤ) (v : vector-coordinate-data 𝒟) →
      l1-norm-vector-coordinate-data 𝒟
        ( scalar-mul-vector-coordinate-data 𝒟 n v) ＝
      abs-ℤ n *ℕ l1-norm-vector-coordinate-data 𝒟 v
    l1-norm-scalar-mul-vector-coordinate-data n v =
      ( htpy-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
        ( λ l → multiplicative-abs-ℤ n (v l))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( abs-ℤ n)
          ( λ l → abs-ℤ (v l))))
```

## $U$ による評価

$U = 1 + (A + (B + (C + D)))$ と分けて書く．

```agda
  sum-structure-constant-coordinate-data :
    (j l : Fin (dim-coordinate-data 𝒟)) → ℕ
  sum-structure-constant-coordinate-data j l =
    sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
      ( λ m → abs-ℤ (structure-constant-coordinate-data 𝒟 j l m))

  sum-row-structure-constant-coordinate-data :
    Fin (dim-coordinate-data 𝒟) → ℕ
  sum-row-structure-constant-coordinate-data j =
    sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
      ( sum-structure-constant-coordinate-data j)

  size-A-coordinate-data : ℕ
  size-A-coordinate-data =
    sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
      ( sum-row-structure-constant-coordinate-data)

  size-B-coordinate-data : ℕ
  size-B-coordinate-data =
    l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟)

  size-C-coordinate-data : ℕ
  size-C-coordinate-data =
    sum-fin-sequence-ℕ k
      ( λ i → l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i))

  size-D-coordinate-data : ℕ
  size-D-coordinate-data =
    sum-fin-sequence-ℕ k (denominator-coordinate-data 𝒟)

  size-CD-coordinate-data : ℕ
  size-CD-coordinate-data = size-C-coordinate-data +ℕ size-D-coordinate-data

  size-BCD-coordinate-data : ℕ
  size-BCD-coordinate-data = size-B-coordinate-data +ℕ size-CD-coordinate-data

  size-ABCD-coordinate-data : ℕ
  size-ABCD-coordinate-data =
    size-A-coordinate-data +ℕ size-BCD-coordinate-data

  abstract
    leq-one-size-coordinate-data : 1 ≤-ℕ size-coordinate-data 𝒟
    leq-one-size-coordinate-data = star

    leq-ABCD-size-coordinate-data :
      size-ABCD-coordinate-data ≤-ℕ size-coordinate-data 𝒟
    leq-ABCD-size-coordinate-data = succ-leq-ℕ size-ABCD-coordinate-data

    leq-A-size-coordinate-data :
      size-A-coordinate-data ≤-ℕ size-coordinate-data 𝒟
    leq-A-size-coordinate-data =
      transitive-leq-ℕ
        ( size-A-coordinate-data)
        ( size-ABCD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-ABCD-size-coordinate-data)
        ( leq-add-ℕ size-A-coordinate-data size-BCD-coordinate-data)

    leq-BCD-size-coordinate-data :
      size-BCD-coordinate-data ≤-ℕ size-coordinate-data 𝒟
    leq-BCD-size-coordinate-data =
      transitive-leq-ℕ
        ( size-BCD-coordinate-data)
        ( size-ABCD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-ABCD-size-coordinate-data)
        ( leq-add-ℕ' size-BCD-coordinate-data size-A-coordinate-data)

    leq-CD-size-coordinate-data :
      size-CD-coordinate-data ≤-ℕ size-coordinate-data 𝒟
    leq-CD-size-coordinate-data =
      transitive-leq-ℕ
        ( size-CD-coordinate-data)
        ( size-BCD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-BCD-size-coordinate-data)
        ( leq-add-ℕ' size-CD-coordinate-data size-B-coordinate-data)

    leq-sum-structure-constant-size-coordinate-data :
      (j l : Fin (dim-coordinate-data 𝒟)) →
      sum-structure-constant-coordinate-data j l ≤-ℕ size-coordinate-data 𝒟
    leq-sum-structure-constant-size-coordinate-data j l =
      transitive-leq-ℕ
        ( sum-structure-constant-coordinate-data j l)
        ( size-A-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-A-size-coordinate-data)
        ( transitive-leq-ℕ
          ( sum-structure-constant-coordinate-data j l)
          ( sum-row-structure-constant-coordinate-data j)
          ( size-A-coordinate-data)
          ( leq-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( sum-row-structure-constant-coordinate-data)
            ( j))
          ( leq-sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( sum-structure-constant-coordinate-data j)
            ( l)))

    leq-l1-norm-unit-size-coordinate-data :
      l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟) ≤-ℕ
      size-coordinate-data 𝒟
    leq-l1-norm-unit-size-coordinate-data =
      transitive-leq-ℕ
        ( size-B-coordinate-data)
        ( size-BCD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-BCD-size-coordinate-data)
        ( leq-add-ℕ size-B-coordinate-data size-CD-coordinate-data)

    leq-l1-norm-numerator-size-coordinate-data :
      (i : Fin k) →
      l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i) ≤-ℕ
      size-coordinate-data 𝒟
    leq-l1-norm-numerator-size-coordinate-data i =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i))
        ( size-CD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-CD-size-coordinate-data)
        ( transitive-leq-ℕ
          ( l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i))
          ( size-C-coordinate-data)
          ( size-CD-coordinate-data)
          ( leq-add-ℕ size-C-coordinate-data size-D-coordinate-data)
          ( leq-sum-fin-sequence-ℕ k
            ( λ i' →
              l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i'))
            ( i)))

    leq-denominator-size-coordinate-data :
      (i : Fin k) →
      denominator-coordinate-data 𝒟 i ≤-ℕ size-coordinate-data 𝒟
    leq-denominator-size-coordinate-data i =
      transitive-leq-ℕ
        ( denominator-coordinate-data 𝒟 i)
        ( size-CD-coordinate-data)
        ( size-coordinate-data 𝒟)
        ( leq-CD-size-coordinate-data)
        ( transitive-leq-ℕ
          ( denominator-coordinate-data 𝒟 i)
          ( size-D-coordinate-data)
          ( size-CD-coordinate-data)
          ( leq-add-ℕ' size-D-coordinate-data size-C-coordinate-data)
          ( leq-sum-fin-sequence-ℕ k (denominator-coordinate-data 𝒟) i))

    leq-sup-norm-unit-size-coordinate-data :
      sup-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟) ≤-ℕ
      size-coordinate-data 𝒟
    leq-sup-norm-unit-size-coordinate-data =
      transitive-leq-ℕ
        ( sup-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
        ( l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
        ( size-coordinate-data 𝒟)
        ( leq-l1-norm-unit-size-coordinate-data)
        ( leq-sup-norm-l1-norm-vector-coordinate-data (unit-coordinate-data 𝒟))
```

## 積と冪の ℓ¹ ノルム

```agda
  abstract
    leq-l1-norm-mul-vector-coordinate-data' :
      (v w : vector-coordinate-data 𝒟) →
      l1-norm-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 v w) ≤-ℕ
      size-coordinate-data 𝒟 *ℕ
      ( l1-norm-vector-coordinate-data 𝒟 v *ℕ
        l1-norm-vector-coordinate-data 𝒟 w)
    leq-l1-norm-mul-vector-coordinate-data' v w =
      transitive-leq-ℕ N1 T2 goal
        ( concatenate-leq-eq-ℕ T2
          ( preserves-leq-sum-fin-sequence-ℕ d
            ( λ j →
              sum-fin-sequence-ℕ d
                ( λ l →
                  (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-data j l))
            ( λ j → sum-fin-sequence-ℕ d (λ l → (a j *ℕ b l) *ℕ U))
            ( λ j →
              preserves-leq-sum-fin-sequence-ℕ d
                ( λ l →
                  (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-data j l)
                ( λ l → (a j *ℕ b l) *ℕ U)
                ( λ l →
                  preserves-leq-right-mul-ℕ
                    ( a j *ℕ b l)
                    ( sum-structure-constant-coordinate-data j l)
                    ( U)
                    ( leq-sum-structure-constant-size-coordinate-data j l))))
          ( ( htpy-sum-fin-sequence-ℕ d
              ( λ j →
                inv
                  ( right-distributive-mul-sum-fin-sequence-ℕ d
                    ( λ l → a j *ℕ b l)
                    ( U)))) ∙
            ( inv
              ( right-distributive-mul-sum-fin-sequence-ℕ d
                ( λ j → sum-fin-sequence-ℕ d (λ l → a j *ℕ b l))
                ( U))) ∙
            ( ap
              ( _*ℕ U)
              ( ( htpy-sum-fin-sequence-ℕ d
                  ( λ j →
                    inv (left-distributive-mul-sum-fin-sequence-ℕ d (a j) b))) ∙
                ( inv
                  ( right-distributive-mul-sum-fin-sequence-ℕ d a
                    ( sum-fin-sequence-ℕ d b))))) ∙
            ( commutative-mul-ℕ
              ( sum-fin-sequence-ℕ d a *ℕ sum-fin-sequence-ℕ d b)
              ( U))))
        ( concatenate-leq-eq-ℕ N1
          ( preserves-leq-sum-fin-sequence-ℕ d
            ( λ m → abs-ℤ (mul-vector-coordinate-data 𝒟 v w m))
            ( λ m → sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (Y j m)))
            ( λ m →
              transitive-leq-ℕ
                ( abs-ℤ (mul-vector-coordinate-data 𝒟 v w m))
                ( sum-fin-sequence-ℕ d (λ j → abs-ℤ (inner m j)))
                ( sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (Y j m)))
                ( preserves-leq-sum-fin-sequence-ℕ d
                  ( λ j → abs-ℤ (inner m j))
                  ( λ j → sum-fin-sequence-ℕ d (Y j m))
                  ( λ j →
                    concatenate-leq-eq-ℕ
                      ( abs-ℤ (inner m j))
                      ( leq-abs-sum-fin-sequence-ℤ d (λ l → X j l m))
                      ( htpy-sum-fin-sequence-ℕ d
                        ( λ l →
                          ( multiplicative-abs-ℤ
                            ( mul-ℤ (v j) (w l))
                            ( structure-constant-coordinate-data 𝒟 j l m)) ∙
                          ( ap
                            ( _*ℕ σ j l m)
                            ( multiplicative-abs-ℤ (v j) (w l)))))))
                ( leq-abs-sum-fin-sequence-ℤ d (inner m))))
          ( ( commute-sum-fin-sequence-ℕ d d
              ( λ m j → sum-fin-sequence-ℕ d (Y j m))) ∙
            ( htpy-sum-fin-sequence-ℕ d
              ( λ j →
                ( commute-sum-fin-sequence-ℕ d d (λ m l → Y j m l)) ∙
                ( htpy-sum-fin-sequence-ℕ d
                  ( λ l →
                    inv
                      ( left-distributive-mul-sum-fin-sequence-ℕ d
                        ( a j *ℕ b l)
                        ( σ j l))))))))
      where
      d U : ℕ
      d = dim-coordinate-data 𝒟
      U = size-coordinate-data 𝒟
      a b : Fin d → ℕ
      a j = abs-ℤ (v j)
      b l = abs-ℤ (w l)
      σ : Fin d → Fin d → Fin d → ℕ
      σ j l m = abs-ℤ (structure-constant-coordinate-data 𝒟 j l m)
      X : Fin d → Fin d → Fin d → ℤ
      X j l m =
        mul-ℤ (mul-ℤ (v j) (w l)) (structure-constant-coordinate-data 𝒟 j l m)
      inner : Fin d → Fin d → ℤ
      inner m j = sum-ℤ d (λ l → X j l m)
      Y : Fin d → Fin d → Fin d → ℕ
      Y j m l = (a j *ℕ b l) *ℕ σ j l m
      N1 T2 goal : ℕ
      N1 = l1-norm-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 v w)
      T2 =
        sum-fin-sequence-ℕ d
          ( λ j →
            sum-fin-sequence-ℕ d
              ( λ l →
                (a j *ℕ b l) *ℕ sum-structure-constant-coordinate-data j l))
      goal =
        U *ℕ
        ( l1-norm-vector-coordinate-data 𝒟 v *ℕ
          l1-norm-vector-coordinate-data 𝒟 w)

    leq-l1-norm-power-vector-coordinate-data' :
      (n : ℕ) (v : vector-coordinate-data 𝒟) →
      l1-norm-vector-coordinate-data 𝒟 (power-vector-coordinate-data 𝒟 n v) ≤-ℕ
      size-coordinate-data 𝒟 *ℕ
      exp-ℕ (size-coordinate-data 𝒟 *ℕ l1-norm-vector-coordinate-data 𝒟 v) n
    leq-l1-norm-power-vector-coordinate-data' zero-ℕ v =
      concatenate-leq-eq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
        ( leq-l1-norm-unit-size-coordinate-data)
        ( inv (right-unit-law-mul-ℕ (size-coordinate-data 𝒟)))
    leq-l1-norm-power-vector-coordinate-data' (succ-ℕ n) v =
      transitive-leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟
          ( power-vector-coordinate-data 𝒟 (succ-ℕ n) v))
        ( U *ℕ (P *ℕ X))
        ( U *ℕ exp-ℕ (U *ℕ X) (succ-ℕ n))
        ( concatenate-leq-eq-ℕ
          ( U *ℕ (P *ℕ X))
          ( preserves-leq-right-mul-ℕ U (P *ℕ X) ((U *ℕ E) *ℕ X)
            ( preserves-leq-left-mul-ℕ X P (U *ℕ E)
              ( leq-l1-norm-power-vector-coordinate-data' n v)))
          ( ap
            ( U *ℕ_)
            ( ( ap (_*ℕ X) (commutative-mul-ℕ U E)) ∙
              ( associative-mul-ℕ E U X))))
        ( leq-l1-norm-mul-vector-coordinate-data'
          ( power-vector-coordinate-data 𝒟 n v)
          ( v))
      where
      U X P E : ℕ
      U = size-coordinate-data 𝒟
      X = l1-norm-vector-coordinate-data 𝒟 v
      P = l1-norm-vector-coordinate-data 𝒟 (power-vector-coordinate-data 𝒟 n v)
      E = exp-ℕ (U *ℕ X) n
```

## 積と冪の sup ノルム

`Gelfond/Liouville/Norms` と同じ．

```agda
  private
    d U : ℕ
    d = dim-coordinate-data 𝒟
    U = size-coordinate-data 𝒟

    s : Fin d → Fin d → Fin d → ℤ
    s = structure-constant-coordinate-data 𝒟

  abstract
    leq-coordinate-mul-vector-coordinate-data :
      (v w : vector-coordinate-data 𝒟) (m : Fin (dim-coordinate-data 𝒟)) →
      abs-ℤ (mul-vector-coordinate-data 𝒟 v w m) ≤-ℕ
      ( sup-norm-vector-coordinate-data 𝒟 v *ℕ
        sup-norm-vector-coordinate-data 𝒟 w) *ℕ
      size-coordinate-data 𝒟
    leq-coordinate-mul-vector-coordinate-data v w m =
      concatenate-leq-ℕ
        ( abs-ℤ (mul-vector-coordinate-data 𝒟 v w m))
        ( sum-fin-sequence-ℕ d (λ j → sum-fin-sequence-ℕ d (λ l → abs-ℤ (G j l))))
        ( P *ℕ U)
        ( concatenate-leq-ℕ
          ( abs-ℤ (mul-vector-coordinate-data 𝒟 v w m))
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
                ( size-A-coordinate-data)
                ( U)
                ( preserves-leq-sum-fin-sequence-ℕ d _ _
                  ( λ j →
                    preserves-leq-sum-fin-sequence-ℕ d _ _
                      ( λ l →
                        leq-sum-fin-sequence-ℕ d
                          ( λ m' → abs-ℤ (s j l m'))
                          ( m))))
                ( leq-A-size-coordinate-data)))))
      where
      P : ℕ
      P =
        sup-norm-vector-coordinate-data 𝒟 v *ℕ
        sup-norm-vector-coordinate-data 𝒟 w
      G : Fin d → Fin d → ℤ
      G j l = mul-ℤ (mul-ℤ (v j) (w l)) (s j l m)
      F : Fin d → ℤ
      F j = sum-ℤ d (G j)
      leq-term :
        (j l : Fin d) → abs-ℤ (G j l) ≤-ℕ P *ℕ abs-ℤ (s j l m)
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
              ( sup-norm-vector-coordinate-data 𝒟 v)
              ( abs-ℤ (w l))
              ( sup-norm-vector-coordinate-data 𝒟 w)
              ( leq-coordinate-sup-norm-vector-coordinate-data v j)
              ( leq-coordinate-sup-norm-vector-coordinate-data w l)))

    leq-sup-norm-power-vector-coordinate-data :
      (X : ℕ) (v : vector-coordinate-data 𝒟) →
      sup-norm-vector-coordinate-data 𝒟 v ≤-ℕ X →
      (i : ℕ) →
      sup-norm-vector-coordinate-data 𝒟 (power-vector-coordinate-data 𝒟 i v) ≤-ℕ
      exp-ℕ (size-coordinate-data 𝒟 *ℕ succ-ℕ X) (succ-ℕ i)
    leq-sup-norm-power-vector-coordinate-data X v H zero-ℕ =
      concatenate-leq-eq-ℕ
        ( sup-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
        ( concatenate-leq-ℕ
          ( sup-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
          ( size-coordinate-data 𝒟)
          ( size-coordinate-data 𝒟 *ℕ succ-ℕ X)
          ( leq-sup-norm-unit-size-coordinate-data)
          ( leq-mul-ℕ X (size-coordinate-data 𝒟)))
        ( inv (left-unit-law-mul-ℕ (size-coordinate-data 𝒟 *ℕ succ-ℕ X)))
    leq-sup-norm-power-vector-coordinate-data X v H (succ-ℕ i) =
      leq-sup-norm-bound-vector-coordinate-data
        ( power-vector-coordinate-data 𝒟 (succ-ℕ i) v)
        ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
        ( λ m →
          concatenate-leq-ℕ
            ( abs-ℤ (power-vector-coordinate-data 𝒟 (succ-ℕ i) v m))
            ( ( sup-norm-vector-coordinate-data 𝒟 p *ℕ
                sup-norm-vector-coordinate-data 𝒟 v) *ℕ U)
            ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
            ( leq-coordinate-mul-vector-coordinate-data p v m)
            ( concatenate-leq-ℕ
              ( ( sup-norm-vector-coordinate-data 𝒟 p *ℕ
                  sup-norm-vector-coordinate-data 𝒟 v) *ℕ U)
              ( (a *ℕ X) *ℕ U)
              ( exp-ℕ Y (succ-ℕ (succ-ℕ i)))
              ( preserves-leq-left-mul-ℕ U
                ( sup-norm-vector-coordinate-data 𝒟 p *ℕ
                  sup-norm-vector-coordinate-data 𝒟 v)
                ( a *ℕ X)
                ( preserves-leq-mul-ℕ
                  ( sup-norm-vector-coordinate-data 𝒟 p)
                  ( a)
                  ( sup-norm-vector-coordinate-data 𝒟 v)
                  ( X)
                  ( leq-sup-norm-power-vector-coordinate-data X v H i)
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
      p : vector-coordinate-data 𝒟
      p = power-vector-coordinate-data 𝒟 i v
```

## 参考文献

- 自前の構成で，特定の文献には依っていない．段階 A の `Gelfond/CoordinateArithmetic`（「ℓ¹ ノルムと sup ノルム」の節）と
  `Gelfond/Liouville/Norms`（「座標系の sup ノルム」の節）の証明を，`coordinate-data` の上に移したもの．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/sums-of-finite-sequences-of-natural-numbers`（`htpy-sum-fin-sequence-ℕ`，`leq-sum-fin-sequence-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`leq-mul-ℕ`）．
