# 近似座標系の値の誤差

近似座標系では，値 $\mathrm{ev}$ は和・整数倍とは厳密に両立する（`Gelfond.CoordinateArithmetic` の線形性の証明は構造定数を使わない）．
積については $\lvert\mathrm{ev}(vw) - \mathrm{ev}(v)\mathrm{ev}(w)\rvert \le \lVert v\rVert_1\lVert w\rVert_1\eta$，
また $\lvert\mathrm{ev}(v)\rvert \le G\lVert v\rVert_1$．
ここでは，それらから冪の誤差（`error-power-vector-approximate`）と，補助函数のベクトル $W$ の誤差（`error-vector-auxiliary-approximate`）を導く．
どちらも $\eta \le 1$ は使わない．

## 方針

1. **線形性**：`Gelfond.CoordinateArithmetic` の `ev-add-…`，`ev-scalar-mul-…`，`ev-sum-…`，`ev-linear-combination-…` は
   構造定数を使わないので，近似座標系の `ev-approximate-coordinate-system-ℂ`（= `linear-combination-ℂ d e`）でも同じ証明が通る．
   `ev(u) = 1`，`ev(g_i) = c_i x_i` も厳密．
2. **積**：$\lvert\mathrm{ev}(vw) - \mathrm{ev}(v)\mathrm{ev}(w)\rvert \le \lVert v\rVert_1\lVert w\rVert_1\eta$．
   `ev-mul-vector-coordinate-system-ℂ` の証明の，構造定数の等式を使う一段を不等式に置き換える
   （差の和の評価 `leq-magnitude-diff-sum-ℂ₀`）．$\lvert\mathrm{ev}(v)\rvert \le G\lVert v\rVert_1$．
3. **冪**：$n$ の帰納法．`Gelfond.Approximate.CoordinateData` の `leq-l1-norm-power-vector-coordinate-data` を使う．
4. **項・$W$**：下の導出の手順どおり．$\mathrm{Err}$ の $T$，$H$ についての単調性は最後の自然数の不等式の中で扱う．

補助モジュール（`Gelfond/Approximate/Errors/`）：

- `Errors.Real`：複素数の差の評価（和・積・冪・自然数倍）．座標系によらない．
- `Errors.Arithmetic`：誤差の係数の自然数の不等式（積の一段，因子 $z^n$，$Y_{N_v} \le Y$，$\mathrm{Err}(T,H)$ で抑える段）．
- `Errors.Values`：近似座標系の値の線形性（厳密），$\lvert\mathrm{ev}\,v\rvert \le G\lVert v\rVert_1$，積・冪の誤差．
- `Errors.Terms`：$v_{ab}$ の値と ℓ¹ ノルム，項 $w(t,h,a,b)$ の誤差，$W(t,h)$ の誤差．

```agda
module GelfondSchneider.Gelfond.Approximate.Errors where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
open import GelfondSchneider.Gelfond.Approximate.Errors.Values
  using (leq-error-power-vector-approximate-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Approximate.Errors.Terms
  using (leq-error-vector-auxiliary-approximate)
```

</details>

## 冪の誤差

$\lVert v\rVert_1 \le a$，$Y_a = U(a+1)(G+1)$ なら $\lvert\mathrm{ev}(v^n) - \mathrm{ev}(v)^n\rvert \le nY_a^{\,n}\eta$．

導出：$e_n$ を左辺とすると $e_0 = 0$（$\mathrm{ev}(u) = 1$ は厳密），
$e_{n+1} \le \lVert v^n\rVert_1\lVert v\rVert_1\eta + e_n\lvert\mathrm{ev}\,v\rvert$．
`leq-l1-norm-power-vector-coordinate-data` から $\lVert v^n\rVert_1\lVert v\rVert_1 \le U(Ua)^n a \le Y_a^{n+1}$，$\lvert\mathrm{ev}\,v\rvert \le Ga \le Y_a$．
よって $e_{n+1} \le Y_a^{n+1}\eta + Y_a\cdot nY_a^n\eta = (n+1)Y_a^{n+1}\eta$．

```agda
opaque
  error-power-vector-approximate :
    (k : ℕ) (x : Fin k → ℂ lzero) (η : ℝ lzero)
    (𝒜 : approximate-coordinate-system-ℂ k x η) →
    leq-ℝ zero-ℝ η →
    (v : vector-approximate-coordinate-system-ℂ 𝒜) (a : ℕ) →
    leq-ℕ
      ( l1-norm-vector-coordinate-data (data-approximate-coordinate-system-ℂ 𝒜) v)
      ( a) →
    (n : ℕ) →
    leq-ℝ
      ( magnitude-ℂ
        ( add-ℂ
          ( ev-approximate-coordinate-system-ℂ 𝒜
            ( power-vector-coordinate-data
              ( data-approximate-coordinate-system-ℂ 𝒜) n v))
          ( neg-ℂ (power-ℂ₀ n (ev-approximate-coordinate-system-ℂ 𝒜 v)))))
      ( mul-ℝ
        ( real-ℕ
          ( n *ℕ
            exp-ℕ
              ( power-error-base-approximate
                ( size-approximate-coordinate-system-ℂ 𝒜)
                ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
                ( a))
              ( n)))
        ( η))
  error-power-vector-approximate k x η 𝒜 Hη v a Ha n =
    leq-error-power-vector-approximate-coordinate-system-ℂ 𝒜 Hη v a Ha n
```

## 補助函数のベクトル $W$ の誤差

$\lvert p\rvert \le B$，$t \le T$，$h \le H$ なら

$$
\bigl\lvert \mathrm{ev}(W(t,h)) - D_{t,h}F_t(h)\bigr\rvert \le nB\,\mathrm{Err}(T,H)\,\eta .
$$

導出（$Y = 3(L+1)U^3(G+1)$）：$w = C\cdot((P Q) R)$，$P = v_{ab}^t$，$Q = g_\alpha^{ah}$，$R = g_\gamma^{bh}$，
$C = c_\alpha^{(L-a)h}c_\gamma^{(L-b)h} \le U^{2Lh - (a+b)h}$．$\lVert v_{ab}\rVert_1 \le 2(L+1)U^2$，$\lVert g_i\rVert_1 \le U$ なので，
三つのどれについても $Y \ge U\lVert\cdot\rVert_1$，$Y \ge G\lVert\cdot\rVert_1$，$Y \ge U(G+1)$．
目標の値は $C\,pqr$（$p = \mathrm{ev}(v_{ab})^t$ など．$\mathrm{ev}(v_{ab}) = c_\beta(a+b\beta)$ などは厳密）．

- $\lVert P\rVert_1, \lvert\mathrm{ev}\,P\rvert \le Y^{t+1}$，$\lvert p\rvert \le Y^t$，$\lvert\mathrm{ev}\,P - p\rvert \le tY^t\eta$（冪の誤差）．$Q, R$ も同様．
- $\lvert\mathrm{ev}(PQ) - pq\rvert \le \lVert P\rVert_1\lVert Q\rVert_1\eta + \lvert\mathrm{ev}P - p\rvert\lvert\mathrm{ev}Q\rvert + \lvert p\rvert\lvert\mathrm{ev}Q - q\rvert$．
- 同様に $(PQ)R$ の誤差を抑え，$C$ を掛けて $\mathrm{Err}(T,H)\eta$ 以下（$Y \ge 1$ で単調）．
- $\sum_{a,b}\lvert p(a,b)\rvert \le nB$．

```agda
opaque
  error-vector-auxiliary-approximate :
    (α β γ : ℂ lzero) (η : ℝ lzero)
    (𝒜 : approximate-coordinate-system-ℂ 3 (triple-ℂ α β γ) η) →
    leq-ℝ zero-ℝ η →
    (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (T H t h : ℕ) → leq-ℕ t T → leq-ℕ h H →
    leq-ℝ
      ( magnitude-ℂ
        ( add-ℂ
          ( ev-approximate-coordinate-system-ℂ 𝒜
            ( vector-auxiliary-coordinate-data
              ( data-approximate-coordinate-system-ℂ 𝒜) L p t h))
          ( neg-ℂ
            ( mul-ℂ
              ( complex-ℕ
                ( denominator-auxiliary-coordinate-data
                  ( data-approximate-coordinate-system-ℂ 𝒜) L t h))
              ( auxiliary-value-ℂ L p α β γ t h)))))
      ( mul-ℝ
        ( real-ℕ
          ( ( number-of-unknowns-auxiliary L *ℕ B) *ℕ
            error-term-approximate
              ( size-approximate-coordinate-system-ℂ 𝒜)
              ( generator-bound-approximate-coordinate-system-ℂ 𝒜)
              ( L)
              ( T)
              ( H)))
        ( η))
  error-vector-auxiliary-approximate α β γ η 𝒜 Hη L p B HB T H t h Ht Hh =
    leq-error-vector-auxiliary-approximate 𝒜 Hη
      ( L)
      ( p)
      ( B)
      ( HB)
      ( T)
      ( H)
      ( t)
      ( h)
      ( Ht)
      ( Hh)
```

## 参考文献

- 積・冪・項の誤差は自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.2）— 冪の誤差の帰納法と，項の誤差の $Y$ による勘定．
- 段階 A の `Gelfond.CoordinateArithmetic` — 線形性と項の値の計算（自前の構成）．
- 補助モジュールの出典は，それぞれのファイルの参考文献の節に書いた．
