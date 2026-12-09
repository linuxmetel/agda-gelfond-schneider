# 近似座標系：定義（段階 B）

段階 B（肯定形の主定理）のための定義を置く．証明は書かない．
設計（近似座標系を使う経路）は STRUCTURE.md §4，§5 を参照．

段階 A の座標系 `coordinate-system-ℂ`（`Gelfond/Definitions`）の演算（積・冪・項の座標・$A_0$ など）は，
等式の証明を使わず**整数のデータ**だけで計算できる．しかし型が `coordinate-system-ℂ k x` なので，
構造定数の等式が誤差つきでしか成り立たない「近似座標系」にはそのまま使えない．
そこで，整数のデータだけを集めた記録型 `coordinate-data` を置き，演算をその上で（段階 A と同じ式で）定義し直す．
段階 A の定義・命題は変えない．

| 名前 | 意味 |
|---|---|
| `coordinate-data k` | 座標系の整数のデータ（次元，構造定数，$1$ の座標，分母，分子） |
| `data-coordinate-system-ℂ S` | 段階 A の座標系からデータを取り出す（橋渡し） |
| `mul-vector-coordinate-data` ほか | データ上の積・冪・ノルム・$U$・$w(t,h,a,b)$・$A_0$（段階 A と同じ式） |
| `vector-auxiliary-coordinate-data 𝒟 L p t h` | $W = \sum_{a,b} p(a,b)\,w(t,h,a,b)$ |
| `ev-integer-polynomial-ℂ f z` | $f(z)$（`is-strongly-transcendental-ℂ` に出てくる値） |
| `ev-integer-coefficients-ℂ n c x` | $\sum_{i<n} c_i x^i$ |
| `approximate-coordinate-system-ℂ k x η` | 誤差 $\eta$ の近似座標系 |
| `is-approximate-liouville-constant-coordinate-system-ℂ 𝒜 c₀` | 近似 Liouville（`approximate-liouville-coordinate-system-ℂ`）の結論の形 |
| `approximately-vanishes-auxiliary-ℂ L p α β γ Δ M` | $(\mathrm{II}')^{\Delta}_M$：$\Delta\lvert F_t(h)\rvert \le 1$ |
| `error-term-approximate U G L T H` | 値の誤差の係数 $\mathrm{Err}$（`Gelfond.Approximate.Errors`） |
| `interpolation-bound m T s` | 補間の定数 $J$（`approximate-schwarz-cauchy-series-ℂ`） |
| `error-budget-extrapolation-approximate …` | 外挿の一段に要る誤差の予算（`approximate-extrapolation-step`） |
| `precision-gelfond-approximate`，`error-budget-gelfond-approximate` | $\Delta$ と $\mathcal E$（`precision-gelfond`） |

```agda
module GelfondSchneider.Gelfond.Approximate.Definitions where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
```

</details>

## 座標系の整数のデータ

`coordinate-system-ℂ` から，複素数（生成元）と等式の証明を除いたもの．

```agda
record coordinate-data (k : ℕ) : UU lzero
  where
  constructor make-coordinate-data
  field
    dim-coordinate-data : ℕ

    structure-constant-coordinate-data :
      Fin dim-coordinate-data → Fin dim-coordinate-data →
      Fin dim-coordinate-data → ℤ

    unit-coordinate-data : Fin dim-coordinate-data → ℤ

    denominator-coordinate-data : Fin k → ℕ

    is-positive-denominator-coordinate-data :
      (i : Fin k) → leq-ℕ 1 (denominator-coordinate-data i)

    numerator-coordinate-data : Fin k → Fin dim-coordinate-data → ℤ

open coordinate-data public
```

### 段階 A の座標系からの橋渡し

段階 A の演算（`mul-vector-coordinate-system-ℂ S` など）は，`data-coordinate-system-ℂ S` 上の同名の演算と
定義により一致するはずである（記録型の η 規則）．その等式は
`eq-data-coordinate-system-ℂ`（`Gelfond.Approximate.CoordinateData`）で示す．

```agda
data-coordinate-system-ℂ :
  {k : ℕ} {x : Fin k → ℂ lzero} → coordinate-system-ℂ k x → coordinate-data k
data-coordinate-system-ℂ S =
  make-coordinate-data
    ( dim-coordinate-system-ℂ S)
    ( structure-constant-coordinate-system-ℂ S)
    ( unit-coordinate-system-ℂ S)
    ( denominator-coordinate-system-ℂ S)
    ( is-positive-denominator-coordinate-system-ℂ S)
    ( numerator-coordinate-system-ℂ S)
```

### データ上のベクトルの演算と大きさ

式は `Gelfond/Definitions` と `Gelfond/CoordinateArithmetic` の同名（`-coordinate-system-ℂ` の代わりに `-coordinate-data`）のものと同じ．

- 積 $(vw)_m = \sum_j \sum_l v_j w_l s_{jlm}$，冪 $v^0 = u$，$v^{n+1} = v^n v$．
- $\lVert v\rVert_\infty = \max_l \lvert v_l\rvert$，$\lVert v\rVert_1 = \sum_l \lvert v_l\rvert$．
- $c = \max_i c_i$．
- $U = 1 + \sum_{j,l,m} \lvert s_{jlm} \rvert + \sum_l \lvert u_l \rvert + \sum_{i,l} \lvert g_{il} \rvert + \sum_i c_i$．

```agda
module _
  {k : ℕ} (𝒟 : coordinate-data k)
  where

  vector-coordinate-data : UU lzero
  vector-coordinate-data = Fin (dim-coordinate-data 𝒟) → ℤ

  add-vector-coordinate-data :
    vector-coordinate-data → vector-coordinate-data → vector-coordinate-data
  add-vector-coordinate-data v w l = add-ℤ (v l) (w l)

  scalar-mul-vector-coordinate-data :
    ℤ → vector-coordinate-data → vector-coordinate-data
  scalar-mul-vector-coordinate-data n v l = mul-ℤ n (v l)

  mul-vector-coordinate-data :
    vector-coordinate-data → vector-coordinate-data → vector-coordinate-data
  mul-vector-coordinate-data v w m =
    sum-ℤ
      ( dim-coordinate-data 𝒟)
      ( λ j →
        sum-ℤ
          ( dim-coordinate-data 𝒟)
          ( λ l →
            mul-ℤ
              ( mul-ℤ (v j) (w l))
              ( structure-constant-coordinate-data 𝒟 j l m)))

  power-vector-coordinate-data :
    ℕ → vector-coordinate-data → vector-coordinate-data
  power-vector-coordinate-data zero-ℕ v = unit-coordinate-data 𝒟
  power-vector-coordinate-data (succ-ℕ n) v =
    mul-vector-coordinate-data (power-vector-coordinate-data n v) v

  sup-norm-vector-coordinate-data : vector-coordinate-data → ℕ
  sup-norm-vector-coordinate-data v =
    max-Fin-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l))

  l1-norm-vector-coordinate-data : vector-coordinate-data → ℕ
  l1-norm-vector-coordinate-data v =
    sum-fin-sequence-ℕ (dim-coordinate-data 𝒟) (λ l → abs-ℤ (v l))

  max-denominator-coordinate-data : ℕ
  max-denominator-coordinate-data =
    max-Fin-ℕ k (denominator-coordinate-data 𝒟)

  size-coordinate-data : ℕ
  size-coordinate-data =
    succ-ℕ
      ( ( sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
          ( λ j →
            sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
              ( λ l →
                sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
                  ( λ m →
                    abs-ℤ (structure-constant-coordinate-data 𝒟 j l m))))) +ℕ
        ( ( sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
            ( λ l → abs-ℤ (unit-coordinate-data 𝒟 l))) +ℕ
          ( ( sum-fin-sequence-ℕ k
              ( λ i →
                sum-fin-sequence-ℕ (dim-coordinate-data 𝒟)
                  ( λ l → abs-ℤ (numerator-coordinate-data 𝒟 i l)))) +ℕ
            ( sum-fin-sequence-ℕ k (denominator-coordinate-data 𝒟)))))
```

### 三つ組のデータ：項の座標 $w(t,h,a,b)$，$A_0$，$W$

`Gelfond/Definitions` の `coordinate-term-auxiliary`，`max-coefficient-auxiliary`，
`Gelfond/Extrapolation/LowerBound` の `vector-auxiliary` と同じ式．

$$
w(t,h,a,b) = c_\alpha^{(L-a)h}\, c_\gamma^{(L-b)h} \cdot
  \bigl(v_{ab}^{\,t} \cdot g_\alpha^{\,ah} \cdot g_\gamma^{\,bh}\bigr),\qquad
v_{ab} = a c_\beta\, u + b\, g_\beta,\qquad
D_{t,h} = c_\beta^{\,t}\,(c_\alpha c_\gamma)^{Lh},
$$

$$
A_0(L,T,H) = \max_{t<T,\ h<H,\ a,b\le L,\ l} \lvert w(t,h,a,b)_l\rvert,\qquad
W(t,h) = \sum_{a,b\le L} p(a,b)\,w(t,h,a,b).
$$

```agda
module _
  (𝒟 : coordinate-data 3)
  where

  denominator-α-coordinate-data : ℕ
  denominator-α-coordinate-data = denominator-coordinate-data 𝒟 index-α-Fin-3

  denominator-β-coordinate-data : ℕ
  denominator-β-coordinate-data = denominator-coordinate-data 𝒟 index-β-Fin-3

  denominator-γ-coordinate-data : ℕ
  denominator-γ-coordinate-data = denominator-coordinate-data 𝒟 index-γ-Fin-3

  denominator-auxiliary-coordinate-data : (L t h : ℕ) → ℕ
  denominator-auxiliary-coordinate-data L t h =
    exp-ℕ denominator-β-coordinate-data t *ℕ
    exp-ℕ
      ( denominator-α-coordinate-data *ℕ denominator-γ-coordinate-data)
      ( L *ℕ h)

  coordinate-node-auxiliary-coordinate-data :
    (L : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-data 𝒟
  coordinate-node-auxiliary-coordinate-data L a b =
    add-vector-coordinate-data 𝒟
      ( scalar-mul-vector-coordinate-data 𝒟
        ( int-ℕ (nat-Fin (succ-ℕ L) a *ℕ denominator-β-coordinate-data))
        ( unit-coordinate-data 𝒟))
      ( scalar-mul-vector-coordinate-data 𝒟
        ( int-ℕ (nat-Fin (succ-ℕ L) b))
        ( numerator-coordinate-data 𝒟 index-β-Fin-3))

  coordinate-term-auxiliary-coordinate-data :
    (L t h : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-data 𝒟
  coordinate-term-auxiliary-coordinate-data L t h a b =
    scalar-mul-vector-coordinate-data 𝒟
      ( int-ℕ
        ( exp-ℕ
            ( denominator-α-coordinate-data)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) a) *ℕ h) *ℕ
          exp-ℕ
            ( denominator-γ-coordinate-data)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) b) *ℕ h)))
      ( mul-vector-coordinate-data 𝒟
        ( mul-vector-coordinate-data 𝒟
          ( power-vector-coordinate-data 𝒟 t
            ( coordinate-node-auxiliary-coordinate-data L a b))
          ( power-vector-coordinate-data 𝒟
            ( nat-Fin (succ-ℕ L) a *ℕ h)
            ( numerator-coordinate-data 𝒟 index-α-Fin-3)))
        ( power-vector-coordinate-data 𝒟
          ( nat-Fin (succ-ℕ L) b *ℕ h)
          ( numerator-coordinate-data 𝒟 index-γ-Fin-3)))

  max-coefficient-auxiliary-coordinate-data : (L T H : ℕ) → ℕ
  max-coefficient-auxiliary-coordinate-data L T H =
    max-Fin-ℕ T
      ( λ t →
        max-Fin-ℕ H
          ( λ h →
            max-Fin-ℕ (succ-ℕ L)
              ( λ a →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b →
                    sup-norm-vector-coordinate-data 𝒟
                      ( coordinate-term-auxiliary-coordinate-data L
                        ( nat-Fin T t)
                        ( nat-Fin H h)
                        ( a)
                        ( b))))))

  vector-auxiliary-coordinate-data :
    (L : ℕ) → coefficient-auxiliary L → (t h : ℕ) → vector-coordinate-data 𝒟
  vector-auxiliary-coordinate-data L p t h l =
    sum-ℤ (succ-ℕ L)
      ( λ a →
        sum-ℤ (succ-ℕ L)
          ( λ b →
            mul-ℤ (p a b) (coordinate-term-auxiliary-coordinate-data L t h a b l)))
```

## 整数係数多項式の値

`ev-integer-polynomial-ℂ f z` は，`is-strongly-transcendental-ℂ`（`Transcendence/Definitions`）の
展開に出てくる値 $f(z)$ そのもの．

`ev-integer-coefficients-ℂ n c x` は係数の列 $c_0, \dots, c_{n-1}$ の多項式の値 $\sum_{i<n} c_i x^i$．
`Gelfond/Liouville/SmallRoots` の `evaluate-integer-polynomial-ℂ` と同じ式（名前の衝突を避けて別の名前にした）．

```agda
ev-integer-polynomial-ℂ : integer-polynomial 1 → ℂ lzero → ℂ lzero
ev-integer-polynomial-ℂ f z =
  ev-integer-polynomial-Heyting-Field (heyting-field-ℂ lzero) 1 (λ _ → z) f

ev-integer-coefficients-ℂ : (n : ℕ) → (Fin n → ℤ) → ℂ lzero → ℂ lzero
ev-integer-coefficients-ℂ n c x =
  sum-ℂ₀ n (λ i → mul-ℂ (complex-ℤ (c i)) (power-ℂ₀ (nat-Fin n i) x))
```

## 近似座標系

複素数 $x_1, \dots, x_k$ の**誤差 $\eta$ の近似座標系**とは，整数のデータ $\mathcal D$ と
複素数 $e_1, \dots, e_d$，自然数 $G$ の組で，次を満たすもの．

- 構造定数は**不等式**だけ：$\bigl\lvert e_j e_l - \sum_m s_{jlm} e_m\bigr\rvert \le \eta$．
- $1 = \sum_l u_l e_l$ と $c_i x_i = \sum_l g_{il} e_l$ は**等式**のまま．
- 生成元の上界：$\lvert e_l\rvert \le G$．

$\eta = 0$ の場合が段階 A の座標系（に $G$ を加えたもの）にあたる．
値 $\mathrm{ev}(v) = \sum_l v_l e_l$ は和・整数倍とは厳密に両立し，積・冪とは誤差つきでしか両立しない（E）．

```agda
record
  approximate-coordinate-system-ℂ
    (k : ℕ) (x : Fin k → ℂ lzero) (η : ℝ lzero) : UU (lsuc lzero)
  where
  constructor make-approximate-coordinate-system-ℂ
  field
    data-approximate-coordinate-system-ℂ : coordinate-data k

    generator-approximate-coordinate-system-ℂ :
      Fin (dim-coordinate-data data-approximate-coordinate-system-ℂ) → ℂ lzero

    leq-structure-constant-approximate-coordinate-system-ℂ :
      (j l : Fin (dim-coordinate-data data-approximate-coordinate-system-ℂ)) →
      leq-ℝ
        ( magnitude-ℂ
          ( add-ℂ
            ( mul-ℂ
              ( generator-approximate-coordinate-system-ℂ j)
              ( generator-approximate-coordinate-system-ℂ l))
            ( neg-ℂ
              ( linear-combination-ℂ
                ( dim-coordinate-data data-approximate-coordinate-system-ℂ)
                ( generator-approximate-coordinate-system-ℂ)
                ( structure-constant-coordinate-data
                  ( data-approximate-coordinate-system-ℂ)
                  ( j)
                  ( l))))))
        ( η)

    eq-unit-approximate-coordinate-system-ℂ :
      linear-combination-ℂ
        ( dim-coordinate-data data-approximate-coordinate-system-ℂ)
        ( generator-approximate-coordinate-system-ℂ)
        ( unit-coordinate-data data-approximate-coordinate-system-ℂ) ＝
      one-ℂ

    eq-numerator-approximate-coordinate-system-ℂ :
      (i : Fin k) →
      mul-ℂ
        ( complex-ℕ
          ( denominator-coordinate-data data-approximate-coordinate-system-ℂ i))
        ( x i) ＝
      linear-combination-ℂ
        ( dim-coordinate-data data-approximate-coordinate-system-ℂ)
        ( generator-approximate-coordinate-system-ℂ)
        ( numerator-coordinate-data data-approximate-coordinate-system-ℂ i)

    generator-bound-approximate-coordinate-system-ℂ : ℕ

    leq-generator-bound-approximate-coordinate-system-ℂ :
      (l : Fin (dim-coordinate-data data-approximate-coordinate-system-ℂ)) →
      leq-ℝ
        ( magnitude-ℂ (generator-approximate-coordinate-system-ℂ l))
        ( real-ℕ generator-bound-approximate-coordinate-system-ℂ)

open approximate-coordinate-system-ℂ public
```

### 値と，データの定数の略記

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} {η : ℝ lzero}
  (𝒜 : approximate-coordinate-system-ℂ k x η)
  where

  dim-approximate-coordinate-system-ℂ : ℕ
  dim-approximate-coordinate-system-ℂ =
    dim-coordinate-data (data-approximate-coordinate-system-ℂ 𝒜)

  size-approximate-coordinate-system-ℂ : ℕ
  size-approximate-coordinate-system-ℂ =
    size-coordinate-data (data-approximate-coordinate-system-ℂ 𝒜)

  max-denominator-approximate-coordinate-system-ℂ : ℕ
  max-denominator-approximate-coordinate-system-ℂ =
    max-denominator-coordinate-data (data-approximate-coordinate-system-ℂ 𝒜)

  vector-approximate-coordinate-system-ℂ : UU lzero
  vector-approximate-coordinate-system-ℂ =
    vector-coordinate-data (data-approximate-coordinate-system-ℂ 𝒜)

  ev-approximate-coordinate-system-ℂ :
    vector-approximate-coordinate-system-ℂ → ℂ lzero
  ev-approximate-coordinate-system-ℂ =
    linear-combination-ℂ
      ( dim-approximate-coordinate-system-ℂ)
      ( generator-approximate-coordinate-system-ℂ 𝒜)
```

### 近似 Liouville 定数

$\ell(X) := (c_0(X+1))^{c_0}$ とおく．$c_0$ が近似座標系 $\mathcal A$（次元 $d$，誤差 $\eta$）の
**近似 Liouville 定数**であるとは：すべての $X$ と $\lVert v\rVert_\infty \le X$ となる $v$ について，

$$
2\,\lvert\mathrm{ev}(v)\rvert\,\ell(X) \le 1 \quad\Longrightarrow\quad \lvert\mathrm{ev}(v)\rvert^{d} \le \ell(X)\,\eta .
$$

段階 A の `is-liouville-constant-coordinate-system-ℂ`（結論 $\mathrm{ev}(v) = 0$）の近似版．
小さな値は，$\eta$ だけで決まる大きさまで「スナップ」される．
この出力が入力の精度によらないことが，外挿で誤差が増えない理由である（STRUCTURE.md §5）．

```agda
liouville-bound-approximate : (c₀ X : ℕ) → ℕ
liouville-bound-approximate c₀ X = exp-ℕ (c₀ *ℕ succ-ℕ X) c₀

module _
  {k : ℕ} {x : Fin k → ℂ lzero} {η : ℝ lzero}
  (𝒜 : approximate-coordinate-system-ℂ k x η)
  where

  is-approximate-liouville-constant-coordinate-system-ℂ : ℕ → UU lzero
  is-approximate-liouville-constant-coordinate-system-ℂ c₀ =
    (X : ℕ) (v : vector-approximate-coordinate-system-ℂ 𝒜) →
    leq-ℕ
      ( sup-norm-vector-coordinate-data
        ( data-approximate-coordinate-system-ℂ 𝒜)
        ( v))
      ( X) →
    leq-ℝ
      ( mul-ℝ
        ( real-ℕ 2)
        ( mul-ℝ
          ( magnitude-ℂ (ev-approximate-coordinate-system-ℂ 𝒜 v))
          ( real-ℕ (liouville-bound-approximate c₀ X))))
      ( one-ℝ) →
    leq-ℝ
      ( power-ℝ
        ( dim-approximate-coordinate-system-ℂ 𝒜)
        ( magnitude-ℂ (ev-approximate-coordinate-system-ℂ 𝒜 v)))
      ( mul-ℝ (real-ℕ (liouville-bound-approximate c₀ X)) η)
```

## 近似零点の条件 $(\mathrm{II}')^{\Delta}$

`approximately-vanishes-range-auxiliary-ℂ L p α β γ Δ T H`：$t < T$，$h < H$ のすべてで $\Delta\lvert F_t(h)\rvert \le 1$．
$(\mathrm{II}')^{\Delta}_M$ はその $T = M^6$，$H = M$ の場合．
精度を自然数 $\Delta$ で表し，実数の割り算を避ける（段階 A と同じ流儀）．

```agda
approximately-vanishes-range-auxiliary-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → (Δ T H : ℕ) →
  UU lzero
approximately-vanishes-range-auxiliary-ℂ L p α β γ Δ T H =
  (t h : ℕ) → le-ℕ t T → le-ℕ h H →
  leq-ℝ
    ( mul-ℝ (real-ℕ Δ) (magnitude-ℂ (auxiliary-value-ℂ L p α β γ t h)))
    ( one-ℝ)

approximately-vanishes-auxiliary-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → (Δ M : ℕ) →
  UU lzero
approximately-vanishes-auxiliary-ℂ L p α β γ Δ M =
  approximately-vanishes-range-auxiliary-ℂ L p α β γ Δ (exp-ℕ M 6) M
```

## 誤差の勘定の定数（E）

$U$ はデータの大きさ（`size-coordinate-data`），$G$ は生成元の上界．

**冪の誤差**：$\lVert v\rVert_1 \le a$ なら $\lvert\mathrm{ev}(v^n) - \mathrm{ev}(v)^n\rvert \le n\,Y_a^{\,n}\,\eta$，
$Y_a := U(a+1)(G+1)$（`power-error-base-approximate U G a`）．

**項の値の誤差**：$t \le T$，$h \le H$ なら
$\bigl\lvert \mathrm{ev}(w(t,h,a,b)) - D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}\bigr\rvert \le \mathrm{Err}(T,H)\,\eta$，

$$
\mathrm{Err}(T,H) := 2\,(T + 2LH + U + 1)\,Y^{\,T + 2LH + 4},\qquad Y := 3(L+1)\,U^3\,(G+1)
$$

（`error-term-approximate U G L T H`，`error-base-approximate U G L`）．
導出は `Gelfond.Approximate.Errors` に書く．$Y \ge 1$ なので $T$，$H$ について単調．

```agda
power-error-base-approximate : (U G a : ℕ) → ℕ
power-error-base-approximate U G a = U *ℕ (succ-ℕ a *ℕ succ-ℕ G)

error-base-approximate : (U G L : ℕ) → ℕ
error-base-approximate U G L = 3 *ℕ (succ-ℕ L *ℕ (exp-ℕ U 3 *ℕ succ-ℕ G))

exponent-error-term-approximate : (L T H : ℕ) → ℕ
exponent-error-term-approximate L T H = T +ℕ 2 *ℕ (L *ℕ H)

error-term-approximate : (U G L T H : ℕ) → ℕ
error-term-approximate U G L T H =
  2 *ℕ
  ( succ-ℕ (exponent-error-term-approximate L T H +ℕ U) *ℕ
    exp-ℕ
      ( error-base-approximate U G L)
      ( exponent-error-term-approximate L T H +ℕ 4))
```

## 補間の定数

近似零点の Schwarz–Cauchy（`approximate-schwarz-cauchy-series-ℂ`）の補間の項の定数

$$
J(m, T, s) := mT\,\bigl(2T(s+1)\bigr)^{mT^2}.
$$

（$mT(2Ts)^{mT^2}$ の $s$ を $s+1$ に変えた形．$s \ge 1$ を仮定しなくてよくするため．）

外挿の一段（`approximate-extrapolation-step`）の条件（c1）：$\Delta \ge 2J(M, M^6, s)\,(2M^3+1)^{2M^7}$
（`interpolation-condition-extrapolation M s`）．

```agda
interpolation-bound : (m T s : ℕ) → ℕ
interpolation-bound m T s =
  (m *ℕ T) *ℕ exp-ℕ (2 *ℕ (T *ℕ succ-ℕ s)) (m *ℕ (T *ℕ T))

interpolation-condition-extrapolation : (M s : ℕ) → ℕ
interpolation-condition-extrapolation M s =
  2 *ℕ
  ( interpolation-bound M (exp-ℕ M 6) s *ℕ
    exp-ℕ
      ( succ-ℕ (2 *ℕ exp-ℕ M 3))
      ( 2 *ℕ number-of-zeros-extrapolation M))
```

## 外挿の一段の誤差の予算

$n = (L+1)^2$，$T_1 = (M+1)^6$，$\ell' := \ell(nBA) = (c_0(nBA+1))^{c_0}$，$d$ は近似座標系の次元として

$$
\mathrm{budget}_M := 8 \cdot nB \cdot \mathrm{Err}(T_1, M+1) \cdot \ell' \cdot (2\Delta)^{d}.
$$

`approximate-extrapolation-step` は $\mathrm{budget}_M\cdot\eta \le 1$ を仮定する．これは三つの条件
(c2) $\ell'(2\Delta)^d\eta \le 1$，（c3）$8nB\,\mathrm{Err}\,\ell'\eta \le 1$，（c5）$2\Delta nB\,\mathrm{Err}\,\eta \le 1$ をまとめたもの
（$\Delta \ge 1$，$d \ge 1$，$B \ge 1$ のもとで，各因子が $1$ 以上なので）．

```agda
error-budget-extrapolation-approximate : (U G d c₀ L M B A Δ : ℕ) → ℕ
error-budget-extrapolation-approximate U G d c₀ L M B A Δ =
  8 *ℕ
  ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ
    ( error-term-approximate U G L (first-order-extrapolation M) (succ-ℕ M) *ℕ
      ( liouville-bound-approximate c₀ ((number-of-unknowns-auxiliary L *ℕ B) *ℕ A) *ℕ
        exp-ℕ (2 *ℕ Δ) d)))
```

## 精度 $\Delta$ と全体の予算 $\mathcal E$

$N$（段階 A の `parameters-gelfond` から取る），$L = N^4$，$B = n \cdot \mathrm{bound}(U, L, N^6, N)$ とする
（`coefficient-bound-gelfond-approximate U N`．段階 A の Core の `B-core` と同じ式）．
$\Delta_0$ は $h = 0$ での最終のスナップ（`vanishes-zero-approximate`）が要求する下限．

$$
\Delta := 1 + \Delta_0 + 2J(N^2, N^{12}, s)\,(2N^6+1)^{2N^{14}}
\quad(= 1 + \Delta_0 + \texttt{interpolation-condition-extrapolation}\ (N^2)\ s),
$$

$$
\mathcal E := 8 \cdot nB \cdot \mathrm{Err}(N^{12}, N^2) \cdot \bigl(c_0(nB\,\mathrm{bound}(U,L,N^{12},N^2)+1)\bigr)^{c_0} \cdot (2\Delta)^{d+1}.
$$

$N \le M < N^2$ のすべてで $\mathrm{budget}_M \le \mathcal E$，基底の場合の $\Delta\,nB\,\mathrm{Err}(N^6,N) \le \mathcal E$
（`precision-gelfond`）．主定理の $Q$ は $Q := \mathcal E\cdot C_{\mathcal A}$（$C_{\mathcal A}$ は `exists-approximate-coordinate-system-ℂ` の誤差の係数）．

```agda
coefficient-bound-gelfond-approximate : (U N : ℕ) → ℕ
coefficient-bound-gelfond-approximate U N =
  number-of-unknowns-auxiliary (exp-ℕ N 4) *ℕ
  bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ N 6) N

precision-gelfond-approximate : (Δ₀ N s : ℕ) → ℕ
precision-gelfond-approximate Δ₀ N s =
  succ-ℕ (Δ₀ +ℕ interpolation-condition-extrapolation (exp-ℕ N 2) s)

error-budget-gelfond-approximate : (U G d c₀ N Δ : ℕ) → ℕ
error-budget-gelfond-approximate U G d c₀ N Δ =
  8 *ℕ
  ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ
    ( error-term-approximate U G L (exp-ℕ N 12) (exp-ℕ N 2) *ℕ
      ( liouville-bound-approximate c₀
          ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ
            bound-coefficient-auxiliary U L (exp-ℕ N 12) (exp-ℕ N 2)) *ℕ
        exp-ℕ (2 *ℕ Δ) (succ-ℕ d))))
  where
  L B : ℕ
  L = exp-ℕ N 4
  B = coefficient-bound-gelfond-approximate U N
```

## 参考文献

- STRUCTURE.md §4，§5 — 近似座標系，近似 Liouville，
  $(\mathrm{II}')^\Delta$，$\mathrm{Err}$・$J$・$\Delta$・$\mathcal E$ の形．これらは自前の構成で，特定の文献には依っていない．
  対応する文献版：P. L. Cijsouw, *Transcendence measures of exponentials and logarithms of algebraic numbers*,
  Compositio Math. **28** (1974), 163–178, http://www.numdam.org/item?id=CM_1974__28_2_163_0，Theorem 3 の証明 pp. 171–174
  （近似 $\Phi_{tp}$ と Liouville によるスナップ）（未確認）．
- $\mathrm{Err}$ の式（$Y = 3(L+1)U^3(G+1)$，指数 $T + 2LH + 4$），$J$ の $s+1$，予算 $\mathrm{budget}_M$・$\mathcal E$ の因子の割り当ては，
  このファイルと `Gelfond.Approximate` の各モジュールでの自前の計算．
- `GelfondSchneider.Gelfond.Definitions`（段階 A）— `coordinate-system-ℂ` と，データ上の演算の元になった式．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/maximum-natural-numbers`（`max-Fin-ℕ`），
  `elementary-number-theory/sums-of-finite-sequences-of-natural-numbers`（`sum-fin-sequence-ℕ`），
  `real-numbers/powers-real-numbers`（`power-ℝ`）．
