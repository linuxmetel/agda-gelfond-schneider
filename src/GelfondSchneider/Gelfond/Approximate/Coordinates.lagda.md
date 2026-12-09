# 三つの数の近似座標系

$\alpha, \beta$ は代数的（多項式が具体的に与えられている），$f \ne 0$，$\lvert\alpha\rvert, \lvert\beta\rvert, \lvert\gamma\rvert \le \Lambda$ なら，
誤差 $C\lvert f(\gamma)\rvert$ の $(\alpha,\beta,\gamma)$ の近似座標系が**存在する**（∃，`exists-approximate-coordinate-system-ℂ`）．

$(\alpha,\beta)$ には段階 A の厳密な座標系 $S$，$\gamma$ には近似座標系 $T$（誤差 $\eta_T$，`Gelfond.Approximate.SingleCoordinates`）を使い，
テンソル積を取る．$S$ が厳密なので
$(e_if_j)(e_{i'}f_{j'}) - \sum s\,t\,e f = (e_ie_{i'})\bigl(f_jf_{j'} - \sum t f\bigr)$ となり，誤差は $G_S^2\eta_T$ 以下である
（$G_S$ は $S$ の生成元の上界）．

結論を Σ ではなく ∃（命題切断）にしてあるのは，$G_S$ を実数のアルキメデス性（∃）で取れるようにするためである
（$S$ の生成元の形を展開しなくて済む）．核の定理 `gelfond-core-approximate` の結論も ∃ なので，これで足りる．
$\lvert\alpha\rvert, \lvert\beta\rvert \le \Lambda$ は，$G_S$ を $\Lambda$ から計算したい場合のために残した．

## 方針

結論は ∃（命題）なので，∃ を外してよい．

1. $(\alpha, \beta)$：段階 A の `exists-coordinate-system-ℂ`（`Gelfond.Coordinates`）を $k = 2$，
   `triple-ℂ α β γ ∘ inl`，多項式の対 $(f_\alpha, f_\beta)$ に使い，厳密な座標系 $S$ を得る．
2. $S$ の生成元の上界 $G_S$：有限個の複素数の大きさに実数のアルキメデス性を使う
   （`Gelfond.Core.Archimedean` の `exists-leq-real-ℕ-pair-ℝ` を `Fin d` の族に広げる．∃ のまま）．
3. $\gamma$：`approximate-single-coordinate-system-ℂ` で近似座標系 $T$（誤差 $C_T\lvert f(\gamma)\rvert$，生成元の上界 $G_T$）．
4. **近似のテンソル積**：段階 A の `Coordinates/Tensor` と同じデータ（構造定数・$1$ の座標・分子のテンソル）を作り，
   構造定数の誤差を $(e_ie_{i'})(f_jf_{j'} - \sum t f)$ と書いて $G_S^2 \cdot C_T\lvert f(\gamma)\rvert$ で抑える．
   生成元の上界は $G_SG_T$，$C := G_S^2C_T$．$1$ と分子の等式は厳密（`Tensor` の証明が使える）．
   テンソルの構成は「厳密な $S$ と近似の $T$」の一般の補題として書く．

添字の並びは `triple-ℂ α β γ` に合う：`inl` 側が $S$（$\alpha$，$\beta$），`inr star` が $T$（$\gamma$）．

```agda
module GelfondSchneider.Gelfond.Approximate.Coordinates where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.function-types
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.existential-quantification
open import foundation.functoriality-propositional-truncation

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Coordinates
  using (exists-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Approximate.SingleCoordinates
  using (approximate-single-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Coordinates.Bound
open import GelfondSchneider.Gelfond.Approximate.Coordinates.Tensor
```

</details>

補助モジュール：

- `Coordinates/Bound`：有限個の実数の上界（`exists-leq-real-ℕ-fin-sequence-ℝ`，方針 2）．
- `Coordinates/Tensor`：厳密な $S$ と近似の $T$ のテンソル積（`approximate-tensor-coordinate-system-ℂ`，方針 4）．
  誤差は $(G^2 C_T)F$，生成元の上界は $G\cdot G_T$．

## $(\alpha, \beta)$ の多項式の対

```agda
module _
  (α β γ : ℂ lzero) (fα fβ : integer-polynomial 1)
  where

  pair-polynomial-coordinates : Fin 2 → integer-polynomial 1
  pair-polynomial-coordinates (inl (inl ()))
  pair-polynomial-coordinates (inl (inr _)) = fα
  pair-polynomial-coordinates (inr _) = fβ

  is-nonzero-pair-polynomial-coordinates :
    is-nonzero-integer-polynomial-one-variable fα →
    is-nonzero-integer-polynomial-one-variable fβ →
    (i : Fin 2) →
    is-nonzero-integer-polynomial-one-variable (pair-polynomial-coordinates i)
  is-nonzero-pair-polynomial-coordinates nzα nzβ (inl (inl ()))
  is-nonzero-pair-polynomial-coordinates nzα nzβ (inl (inr _)) = nzα
  is-nonzero-pair-polynomial-coordinates nzα nzβ (inr _) = nzβ

  is-root-pair-polynomial-coordinates :
    is-root-integer-polynomial-ℂ fα α →
    is-root-integer-polynomial-ℂ fβ β →
    (i : Fin 2) →
    is-root-integer-polynomial-ℂ
      ( pair-polynomial-coordinates i)
      ( (triple-ℂ α β γ ∘ inl) i)
  is-root-pair-polynomial-coordinates rα rβ (inl (inl ()))
  is-root-pair-polynomial-coordinates rα rβ (inl (inr _)) = rα
  is-root-pair-polynomial-coordinates rα rβ (inr _) = rβ
```

## 三つの数の近似座標系

```agda
opaque
  exists-approximate-coordinate-system-ℂ :
    (α β γ : ℂ lzero) (fα fβ f : integer-polynomial 1) →
    is-nonzero-integer-polynomial-one-variable fα →
    is-root-integer-polynomial-ℂ fα α →
    is-nonzero-integer-polynomial-one-variable fβ →
    is-root-integer-polynomial-ℂ fβ β →
    is-nonzero-integer-polynomial-one-variable f →
    (Λ : ℕ) →
    leq-ℝ (magnitude-ℂ α) (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ β) (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ γ) (real-ℕ Λ) →
    exists-structure ℕ
      ( λ C →
        approximate-coordinate-system-ℂ 3
          ( triple-ℂ α β γ)
          ( mul-ℝ (real-ℕ C) (magnitude-ℂ (ev-integer-polynomial-ℂ f γ))))
  exists-approximate-coordinate-system-ℂ
    α β γ fα fβ f nzα rα nzβ rβ nz Λ Hα Hβ Hγ =
    map-trunc-Prop
      ( λ (G , HG) →
        ( (G *ℕ G) *ℕ pr1 T ,
          approximate-tensor-coordinate-system-ℂ
            ( triple-ℂ α β γ)
            ( S)
            ( G)
            ( HG)
            ( pr1 T)
            ( nonnegative-magnitude-ℂ (ev-integer-polynomial-ℂ f γ))
            ( pr2 T)))
      ( exists-leq-real-ℕ-fin-sequence-ℝ
        ( dim-coordinate-system-ℂ S)
        ( λ l → magnitude-ℂ (generator-coordinate-system-ℂ S l)))
    where
    S : coordinate-system-ℂ 2 (triple-ℂ α β γ ∘ inl)
    S =
      exists-coordinate-system-ℂ 2
        ( triple-ℂ α β γ ∘ inl)
        ( pair-polynomial-coordinates α β γ fα fβ)
        ( is-nonzero-pair-polynomial-coordinates α β γ fα fβ nzα nzβ)
        ( is-root-pair-polynomial-coordinates α β γ fα fβ rα rβ)

    T :
      Σ ℕ
        ( λ C →
          approximate-coordinate-system-ℂ 1
            ( λ _ → γ)
            ( mul-ℝ (real-ℕ C) (magnitude-ℂ (ev-integer-polynomial-ℂ f γ))))
    T = approximate-single-coordinate-system-ℂ γ f nz Λ Hγ
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.2）— 近似のテンソル積と誤差 $G_S^2\eta_T$．
- 段階 A の `Gelfond.Coordinates`（`exists-coordinate-system-ℂ`），`Coordinates/Tensor`，`Core/Archimedean`
  （`exists-leq-real-ℕ-ℝ`）— 再利用する構成（このプロジェクト，自前の構成）．
- 補助モジュールの出典は，それぞれのファイルの参考文献の節に書いた．特定の文献には依っていない．
