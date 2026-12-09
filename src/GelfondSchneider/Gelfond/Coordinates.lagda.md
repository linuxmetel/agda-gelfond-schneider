# 座標系の存在

## 方針

数を一つずつ加える（$k$ についての帰納法）．

1. **一つの数**（`Coordinates.Leading`，`Coordinates.Reduction`）：$f \ne 0$ から主係数の位置 $D$ と
   主係数 $a = f_D \ne 0$ を取り出す．等号が決定可能（ℤ の等号の決定可能性）で，
   「$D$ が主係数の位置である」は命題なので，多項式の次数の上界の ∃ を外せる．
   $z = a x$ はモニックな関係 $z^{D+1} = \sum_{n \le D} r_n z^n$（$r_n \in \mathbb{Z}$）を満たす
   （$D = 0$ でもよい．そのとき $z = 0$）．
   生成元 $1, z, \dots, z^D$，構造定数は $z^{j+l}$ を関係で簡約した係数，$1$ の座標は $(1, 0, \dots, 0)$，
   分母は $c = \lvert a \rvert$，分子は $\pm z$ の座標．
2. **テンソル積**（`Coordinates.Tensor`）：$x_1, \dots, x_k$ の座標系 $S$ と $x_{k+1}$ の座標系 $T$ から，
   生成元 $e_i f_j$ の座標系を作る．構造定数・$1$ の座標・分子は $S$ と $T$ のもののテンソル．
3. $k = 0$ は生成元 $1$ だけの座標系（`base-coordinate-system-ℂ`）．

生成元は基底である必要はない（値への写像だけを使う）．最終的な生成元は
$\prod_i z_i^{n_i}$（$n_i \le D_i$）で，$d = \prod_i (D_i + 1)$．

```agda
module GelfondSchneider.Gelfond.Coordinates where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.function-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers

open import univalent-combinatorics.standard-finite-types

open import complex-numbers.complex-numbers

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Coordinates.Tensor
open import GelfondSchneider.Gelfond.Coordinates.Leading
```

</details>

## 座標系の存在

$0$ でない整数係数多項式 $f_i$ の根 $x_i$ の有限個の族には，座標系がある．
$\Sigma$ 型（構成的）で述べる．

$f_i$ の主係数を $a_i$ とすると $a_i x_i$ はモニックな整数係数多項式の根である．
$e$ として単項式 $\prod_i (a_i x_i)^{n_i}$（$n_i < \deg f_i$）を取れば，構造定数はモニック多項式での簡約で計算できる．
$c_i = \lvert a_i \rvert$，$g_i$ は $a_i x_i$（の符号を直したもの）の座標である．
$f_i \ne 0$ で等号が決定可能なので，次数と主係数は構成的に取り出せる（次数は一意なので ∃ を外せる）．

```agda
opaque
  exists-coordinate-system-ℂ :
    (k : ℕ) (x : Fin k → ℂ lzero) (f : Fin k → integer-polynomial 1) →
    ((i : Fin k) → is-nonzero-integer-polynomial-one-variable (f i)) →
    ((i : Fin k) → is-root-integer-polynomial-ℂ (f i) (x i)) →
    coordinate-system-ℂ k x
  exists-coordinate-system-ℂ zero-ℕ x f nz root =
    base-coordinate-system-ℂ x
  exists-coordinate-system-ℂ (succ-ℕ k) x f nz root =
    tensor-coordinate-system-ℂ x
      ( exists-coordinate-system-ℂ k
        ( x ∘ inl)
        ( f ∘ inl)
        ( nz ∘ inl)
        ( root ∘ inl))
      ( single-coordinate-system-root-ℂ
        ( x (inr star))
        ( f (inr star))
        ( nz (inr star))
        ( root (inr star)))
```

## 参考文献

- 主係数を掛けてモニックにし，単項式を張る集合とする構成は，このプロジェクトでの構成（STRUCTURE.md §4.1）．
- 数を一つずつ加える帰納法とテンソル積による組み立ては自前の構成で，特定の文献には依っていない．
- 補助モジュール（`Coordinates/Basics`，`Coordinates/Reduction`，`Coordinates/Leading`，`Coordinates/Tensor`）の出典は，
  それぞれのファイルの参考文献の節に書いた．
