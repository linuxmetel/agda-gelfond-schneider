# データの上の補題（段階 B）

段階 A の補題のうち，**整数のデータだけ**で示せるもの（ℓ¹ ノルム，$A_0$ の上界，$W$ の sup ノルム，
Liouville の Siegel の段）を `coordinate-data` の上で述べる．
近似座標系でも整数のデータは厳密なので，これらはそのまま段階 B で使える．

補助モジュール（`Gelfond/Approximate/CoordinateData/`）：

- `Norms`：ℓ¹ ノルム・sup ノルム・$U$ による評価（段階 A の `Gelfond/CoordinateArithmetic`，`Liouville/Norms` を移したもの）
- `Bound`：$A_0$ の上界，$\lvert w_l\rvert \le A_0$，$\lVert W\rVert_\infty \le nBA$（`Siegel/Bound`，`Extrapolation/LowerBound` を移したもの）
- `Liouville`：Siegel の段（`Gelfond/Liouville` を移したもの．定数は `Liouville/Arithmetic` をそのまま使う）

## 方針

段階 A の証明のうち，整数のデータしか使わないものを `coordinate-data`（`Gelfond/Approximate/Definitions`）の上に移す．
字面はほぼ同じで，`S` を `𝒟`，`-coordinate-system-ℂ` を `-coordinate-data` に読み替えればよい．

1. **橋渡し**：`size`・`max-denominator`・`mul`・`denominator-auxiliary` は `refl`（設計時に確かめた）．
   `power-vector` は指数 $n$ の帰納法（各段は `mul` の `refl` と `ap`，ベクトルの等式は `eq-htpy`）．
   項の座標と $A_0$ はその系（`ap`）．
2. **$U$ と ℓ¹ ノルム**：`Gelfond/CoordinateArithmetic` の「ℓ¹ ノルムと sup ノルム」の節をそのまま移す．
3. **$A_0$ の上界**：`Gelfond/Siegel/Bound` を移す．
4. **$W$ の sup ノルム**：`Gelfond/Extrapolation/LowerBound` の `leq-sup-norm-vector-auxiliary` と，
   $t<T$，$h<H$ での $\lvert w_l\rvert \le A_0(L,T,H)$（`max-Fin-ℕ` の性質）．
5. **Siegel の段**：`Gelfond/Liouville` の `siegel-liouville`，`Liouville/Norms`，`Liouville/Arithmetic` を移す．
   定数は $c$ = `constant-liouville d U`，$\lvert q_j\rvert \le B \le (d+1)B \le (c(X+1))^c$（`leq-bound-liouville`）．

段階 A の既存の証明（`Siegel/Bound` など）は書き換えていない（後の整理で，このファイルの補題と橋渡しから導く形にできる）．
いまは段階 A と補助モジュールの間に証明の重複がある．

```agda
module GelfondSchneider.Gelfond.Approximate.CoordinateData where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.function-extensionality
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import complex-numbers.complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Approximate.CoordinateData.Norms
open import GelfondSchneider.Gelfond.Approximate.CoordinateData.Bound
open import GelfondSchneider.Gelfond.Approximate.CoordinateData.Liouville
open import GelfondSchneider.Gelfond.Liouville.Arithmetic
  using (constant-liouville ; solution-bound-liouville)
```

</details>

## $U$ による評価と ℓ¹ ノルム

$U$ = `size-coordinate-data 𝒟` は $\sum_m \lvert s_{jlm}\rvert$，$\lVert u\rVert_1$，$\lVert g_i\rVert_1$，$c_i$ のどれよりも大きい．
$\lVert vw\rVert_1 \le U\lVert v\rVert_1\lVert w\rVert_1$，$\lVert v^n\rVert_1 \le U(U\lVert v\rVert_1)^n$．

```agda
opaque
  leq-size-coordinate-data :
    (k : ℕ) (𝒟 : coordinate-data k) →
    ( (j l : Fin (dim-coordinate-data 𝒟)) →
      leq-ℕ
        ( sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( λ m → abs-ℤ (structure-constant-coordinate-data 𝒟 j l m)))
        ( size-coordinate-data 𝒟)) ×
    ( ( leq-ℕ
        ( l1-norm-vector-coordinate-data 𝒟 (unit-coordinate-data 𝒟))
        ( size-coordinate-data 𝒟)) ×
      ( ( (i : Fin k) →
          leq-ℕ
            ( l1-norm-vector-coordinate-data 𝒟 (numerator-coordinate-data 𝒟 i))
            ( size-coordinate-data 𝒟)) ×
        ( (i : Fin k) →
          leq-ℕ (denominator-coordinate-data 𝒟 i) (size-coordinate-data 𝒟))))
  leq-size-coordinate-data k 𝒟 =
    ( leq-sum-structure-constant-size-coordinate-data 𝒟 ,
      leq-l1-norm-unit-size-coordinate-data 𝒟 ,
      leq-l1-norm-numerator-size-coordinate-data 𝒟 ,
      leq-denominator-size-coordinate-data 𝒟)

  leq-l1-norm-mul-vector-coordinate-data :
    (k : ℕ) (𝒟 : coordinate-data k) (v w : vector-coordinate-data 𝒟) →
    leq-ℕ
      ( l1-norm-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 v w))
      ( size-coordinate-data 𝒟 *ℕ
        ( l1-norm-vector-coordinate-data 𝒟 v *ℕ
          l1-norm-vector-coordinate-data 𝒟 w))
  leq-l1-norm-mul-vector-coordinate-data k 𝒟 =
    leq-l1-norm-mul-vector-coordinate-data' 𝒟

  leq-l1-norm-power-vector-coordinate-data :
    (k : ℕ) (𝒟 : coordinate-data k) (n : ℕ) (v : vector-coordinate-data 𝒟) →
    leq-ℕ
      ( l1-norm-vector-coordinate-data 𝒟 (power-vector-coordinate-data 𝒟 n v))
      ( size-coordinate-data 𝒟 *ℕ
        exp-ℕ
          ( size-coordinate-data 𝒟 *ℕ l1-norm-vector-coordinate-data 𝒟 v)
          ( n))
  leq-l1-norm-power-vector-coordinate-data k 𝒟 =
    leq-l1-norm-power-vector-coordinate-data' 𝒟
```

## $A_0$ の上界と $W$ の sup ノルム

段階 A の `leq-bound-coefficient-auxiliary` と `leq-sup-norm-vector-auxiliary` のデータ版．
$t < T$，$h < H$，$A_0(L,T,H) \le A$，$\lvert p\rvert \le B$ なら $\lVert W(t,h)\rVert_\infty \le nBA$．

```agda
opaque
  bound-coefficient-auxiliary-coordinate-data :
    (𝒟 : coordinate-data 3) (L T H : ℕ) →
    leq-ℕ
      ( max-coefficient-auxiliary-coordinate-data 𝒟 L T H)
      ( bound-coefficient-auxiliary (size-coordinate-data 𝒟) L T H)
  bound-coefficient-auxiliary-coordinate-data =
    leq-max-coefficient-auxiliary-coordinate-data

  leq-sup-norm-vector-auxiliary-coordinate-data :
    (𝒟 : coordinate-data 3) (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (T H A : ℕ) →
    leq-ℕ (max-coefficient-auxiliary-coordinate-data 𝒟 L T H) A →
    (t h : ℕ) → le-ℕ t T → le-ℕ h H →
    leq-ℕ
      ( sup-norm-vector-coordinate-data 𝒟
        ( vector-auxiliary-coordinate-data 𝒟 L p t h))
      ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ A)
  leq-sup-norm-vector-auxiliary-coordinate-data
    𝒟 L p B HB T H A HA t h Ht Hh =
    leq-sup-norm-vector-auxiliary-coordinate-data' 𝒟 L p t h B A HB
      ( λ a b l →
        transitive-leq-ℕ
          ( abs-ℤ (coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b l))
          ( max-coefficient-auxiliary-coordinate-data 𝒟 L T H)
          ( A)
          ( HA)
          ( leq-coordinate-term-max-coefficient-auxiliary-coordinate-data 𝒟 L
            T H t h Ht Hh a b l))
```

## Liouville の Siegel の段

段階 A の `siegel-liouville`（`Gelfond.Liouville`）のデータ版．$v^0, \dots, v^d$ の座標
（方程式 $d$ 個，未知数 $d+1$ 個）に Siegel の補題を使い，$q \ne 0$，$\sum_j q_j v^j = 0$（座標ごと）を得る．
解の上界は $X$ によらない定数 $c$ で $(c(X+1))^c$ と書ける．
$c$ = `constant-liouville d U`（段階 A と同じ定数）で，`leq-bound-liouville` から $(d+1)B \le (c(X+1))^c$．

```agda
opaque
  siegel-liouville-coordinate-data :
    (k : ℕ) (𝒟 : coordinate-data k) →
    Σ ℕ
      ( λ c →
        (X : ℕ) (v : vector-coordinate-data 𝒟) →
        leq-ℕ (sup-norm-vector-coordinate-data 𝒟 v) X →
        Σ ( Fin (succ-ℕ (dim-coordinate-data 𝒟)) → ℤ)
          ( λ q →
            ( Σ ( Fin (succ-ℕ (dim-coordinate-data 𝒟)))
                ( λ j → is-nonzero-ℤ (q j))) ×
            ( ( (j : Fin (succ-ℕ (dim-coordinate-data 𝒟))) →
                leq-ℕ (abs-ℤ (q j)) (liouville-bound-approximate c X)) ×
              ( (l : Fin (dim-coordinate-data 𝒟)) →
                sum-ℤ
                  ( succ-ℕ (dim-coordinate-data 𝒟))
                  ( λ j →
                    mul-ℤ
                      ( power-vector-coordinate-data 𝒟
                        ( nat-Fin (succ-ℕ (dim-coordinate-data 𝒟)) j)
                        ( v)
                        ( l))
                      ( q j)) ＝
                zero-ℤ))))
  siegel-liouville-coordinate-data k 𝒟 =
    ( constant-liouville (dim-coordinate-data 𝒟) (size-coordinate-data 𝒟) ,
      λ X v H →
      ( pr1 (siegel-liouville-coordinate-data' 𝒟 X v H) ,
        pr1 (pr2 (siegel-liouville-coordinate-data' 𝒟 X v H)) ,
        ( λ j →
          transitive-leq-ℕ
            ( abs-ℤ (pr1 (siegel-liouville-coordinate-data' 𝒟 X v H) j))
            ( solution-bound-liouville
              ( dim-coordinate-data 𝒟)
              ( size-coordinate-data 𝒟)
              ( X))
            ( liouville-bound-approximate
              ( constant-liouville
                ( dim-coordinate-data 𝒟)
                ( size-coordinate-data 𝒟))
              ( X))
            ( leq-solution-bound-liouville-coordinate-data 𝒟 X v H)
            ( pr1 (pr2 (pr2 (siegel-liouville-coordinate-data' 𝒟 X v H))) j)) ,
        pr2 (pr2 (pr2 (siegel-liouville-coordinate-data' 𝒟 X v H)))))
```

## 橋渡し

段階 A の座標系 $S$ から取り出した整数データの上の演算は，段階 A の演算と一致する．
`size`・`max-denominator`・`mul`・`denominator-auxiliary` は定義により一致する（`refl`）．
冪 `power-vector` は指数の再帰なので，変数の指数では `refl` にならず，指数の帰納法で示す．
項の座標は冪の等式の `ap`，$A_0$ は項の座標の等式を `eq-htpy` で函数の等式にしてからの `ap`．

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  eq-power-vector-data-coordinate-system-ℂ :
    (n : ℕ) (v : vector-coordinate-system-ℂ S) →
    power-vector-coordinate-system-ℂ S n v ＝
    power-vector-coordinate-data (data-coordinate-system-ℂ S) n v
  eq-power-vector-data-coordinate-system-ℂ zero-ℕ v = refl
  eq-power-vector-data-coordinate-system-ℂ (succ-ℕ n) v =
    ap
      ( λ z → mul-vector-coordinate-data (data-coordinate-system-ℂ S) z v)
      ( eq-power-vector-data-coordinate-system-ℂ n v)

module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  where

  private
    𝒟 : coordinate-data 3
    𝒟 = data-coordinate-system-ℂ S

  eq-coordinate-term-auxiliary-data-coordinate-system-ℂ :
    (L t h : ℕ) (a b : Fin (succ-ℕ L)) →
    coordinate-term-auxiliary S L t h a b ＝
    coordinate-term-auxiliary-coordinate-data 𝒟 L t h a b
  eq-coordinate-term-auxiliary-data-coordinate-system-ℂ L t h a b =
    ( ap
      ( λ z →
        scalar-mul-vector-coordinate-data 𝒟 c
          ( mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 z GA) GG))
      ( eq-power-vector-data-coordinate-system-ℂ S t
        ( coordinate-node-auxiliary S L a b))) ∙
    ( ap
      ( λ z →
        scalar-mul-vector-coordinate-data 𝒟 c
          ( mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P' z) GG))
      ( eq-power-vector-data-coordinate-system-ℂ S
        ( nat-Fin (succ-ℕ L) a *ℕ h)
        ( numerator-coordinate-system-ℂ S index-α-Fin-3))) ∙
    ( ap
      ( λ z →
        scalar-mul-vector-coordinate-data 𝒟 c
          ( mul-vector-coordinate-data 𝒟 (mul-vector-coordinate-data 𝒟 P' GA') z))
      ( eq-power-vector-data-coordinate-system-ℂ S
        ( nat-Fin (succ-ℕ L) b *ℕ h)
        ( numerator-coordinate-system-ℂ S index-γ-Fin-3)))
    where
    c : ℤ
    c =
      int-ℕ
        ( exp-ℕ
            ( denominator-α-coordinate-system-ℂ S)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) a) *ℕ h) *ℕ
          exp-ℕ
            ( denominator-γ-coordinate-system-ℂ S)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) b) *ℕ h))
    GA GG P' GA' : vector-coordinate-data 𝒟
    GA =
      power-vector-coordinate-system-ℂ S
        ( nat-Fin (succ-ℕ L) a *ℕ h)
        ( numerator-coordinate-system-ℂ S index-α-Fin-3)
    GG =
      power-vector-coordinate-system-ℂ S
        ( nat-Fin (succ-ℕ L) b *ℕ h)
        ( numerator-coordinate-system-ℂ S index-γ-Fin-3)
    P' =
      power-vector-coordinate-data 𝒟 t
        ( coordinate-node-auxiliary-coordinate-data 𝒟 L a b)
    GA' =
      power-vector-coordinate-data 𝒟
        ( nat-Fin (succ-ℕ L) a *ℕ h)
        ( numerator-coordinate-data 𝒟 index-α-Fin-3)

  eq-max-coefficient-auxiliary-data-coordinate-system-ℂ :
    (L T H : ℕ) →
    max-coefficient-auxiliary S L T H ＝
    max-coefficient-auxiliary-coordinate-data 𝒟 L T H
  eq-max-coefficient-auxiliary-data-coordinate-system-ℂ L T H =
    ap
      ( λ (w : ℕ → ℕ → Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-data 𝒟) →
        max-Fin-ℕ T
          ( λ t →
            max-Fin-ℕ H
              ( λ h →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ a →
                    max-Fin-ℕ (succ-ℕ L)
                      ( λ b →
                        sup-norm-vector-coordinate-data 𝒟
                          ( w (nat-Fin T t) (nat-Fin H h) a b))))))
      ( eq-htpy
        ( λ t →
          eq-htpy
            ( λ h →
              eq-htpy
                ( λ a →
                  eq-htpy
                    ( λ b →
                      eq-coordinate-term-auxiliary-data-coordinate-system-ℂ
                        L t h a b)))))

opaque
  eq-data-coordinate-system-ℂ :
    (α β γ : ℂ lzero) (S : coordinate-system-ℂ 3 (triple-ℂ α β γ)) →
    ( (n : ℕ) (v : vector-coordinate-system-ℂ S) →
      power-vector-coordinate-system-ℂ S n v ＝
      power-vector-coordinate-data (data-coordinate-system-ℂ S) n v) ×
    ( ( (L t h : ℕ) (a b : Fin (succ-ℕ L)) →
        coordinate-term-auxiliary S L t h a b ＝
        coordinate-term-auxiliary-coordinate-data
          ( data-coordinate-system-ℂ S) L t h a b) ×
      ( (L T H : ℕ) →
        max-coefficient-auxiliary S L T H ＝
        max-coefficient-auxiliary-coordinate-data
          ( data-coordinate-system-ℂ S) L T H))
  eq-data-coordinate-system-ℂ α β γ S =
    ( eq-power-vector-data-coordinate-system-ℂ S ,
      eq-coordinate-term-auxiliary-data-coordinate-system-ℂ S ,
      eq-max-coefficient-auxiliary-data-coordinate-system-ℂ S)
```

## 参考文献

- このプロジェクトでの構成（STRUCTURE.md §5.2）— データの記録型を置き，データだけで示せる補題を移す方針．
- 段階 A の証明ファイル（`Gelfond/CoordinateArithmetic`，`Gelfond/Siegel/Bound`，`Gelfond/Liouville`，
  `Liouville/Norms`，`Liouville/Arithmetic`，`Extrapolation/LowerBound`）— 移す元．いずれも自前の構成で，特定の文献には依っていない．
- 橋渡し（`eq-data-coordinate-system-ℂ`）は自前の構成（定義の展開，指数の帰納法，`eq-htpy`）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `foundation/function-extensionality`（`eq-htpy`）．
