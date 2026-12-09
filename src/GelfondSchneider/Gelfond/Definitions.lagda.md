# Gelfond の方法の中間段階の定義

Gelfond の方法（STRUCTURE.md §4）の中間段階を述べるのに必要な定義を置く．
複素数は宇宙レベル `lzero` のもの（`ℂ lzero`）に限る．

| 名前 | 意味 |
|---|---|
| `coordinate-system-ℂ k x` | $x_1, \dots, x_k$ の「座標系」（`Gelfond.Coordinates`） |
| `ev-coordinate-system-ℂ S v` | 整数ベクトル $v$ の値 $\sum_l v_l e_l$ |
| `mul-vector-coordinate-system-ℂ`，`power-vector-coordinate-system-ℂ` | 構造定数による積・冪 |
| `sup-norm-vector-coordinate-system-ℂ` | $\max_l \lvert v_l \rvert$ |
| `is-liouville-constant-coordinate-system-ℂ S c₀` | Liouville 型の不等式の結論の形（`Gelfond.Liouville`） |
| `auxiliary-value-ℂ L p α β γ t h` | $F_t(h) = \sum_{a,b \le L} p(a,b)(a+b\beta)^t\alpha^{ah}\gamma^{bh}$ |
| `vanishes-auxiliary-ℂ L p α β γ M` | $(\mathrm{II})_M$ |
| `coordinate-term-auxiliary S L t h a b` | $D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$ の座標 $w(t,h,a,b)$ |
| `max-coefficient-auxiliary S L T H` | $A_0(L,T,H)$ |
| `bound-coefficient-auxiliary U L T H` | $A_0$ の明示的な上界の式 |
| `extrapolation-inequality c c₀ Λ L M B A` | 外挿の一段に要る自然数の不等式（`Gelfond.Parameters`） |

```agda
module GelfondSchneider.Gelfond.Definitions where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.negation
open import foundation.propositions
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.integers
open import elementary-number-theory.addition-integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.ring-of-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.multiplication-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
```

</details>

## 整数・自然数の ℂ への埋め込みと冪

整数は $\mathbb{Z} \to \mathbb{R} \to \mathbb{C}$ で $\mathbb{C}$ に入れる．
unimath の `complex-ℕ n = complex-ℝ (real-ℕ n)` とは，`complex-ℕ n ≐ complex-ℤ (int-ℕ n)` が定義により成り立つ．
始準同型 `map-initial-hom-Ring` との一致は `Transcendence/Complex/Evaluation` に補題がある．

```agda
complex-ℤ : ℤ → ℂ lzero
complex-ℤ k = complex-ℝ (real-ℤ k)

power-ℂ₀ : ℕ → ℂ lzero → ℂ lzero
power-ℂ₀ n z = power-Commutative-Ring commutative-ring-ℂ₀ n z

sum-ℂ₀ : (n : ℕ) → (Fin n → ℂ lzero) → ℂ lzero
sum-ℂ₀ = sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀

sum-ℤ : (n : ℕ) → (Fin n → ℤ) → ℤ
sum-ℤ = sum-fin-sequence-type-Commutative-Ring ℤ-Commutative-Ring
```

## 整数係数の一変数多項式の根

`is-algebraic-ℂ`（`Transcendence/Definitions`）の中身と同じ形で，
「$f \ne 0$」と「$f(z) = 0$」を書く．

```agda
is-nonzero-integer-polynomial-one-variable : integer-polynomial 1 → UU lzero
is-nonzero-integer-polynomial-one-variable f =
  type-Prop
    ( ¬' (is-zero-integer-polynomial-Prop (heyting-field-ℂ lzero) 1 f))

is-root-integer-polynomial-ℂ : integer-polynomial 1 → ℂ lzero → UU (lsuc lzero)
is-root-integer-polynomial-ℂ f z =
  type-Prop
    ( is-root-integer-polynomial-Heyting-Field-Prop
      ( heyting-field-ℂ lzero) 1 (λ _ → z) f)
```

## 座標系

複素数 $x_1, \dots, x_k$ の座標系とは，次のものの組である．

- $d \in \mathbb{N}$ と $e_1, \dots, e_d \in \mathbb{C}$
- 整数の構造定数 $s_{jlm}$ で，$e_j e_l = \sum_m s_{jlm} e_m$
- $1$ の座標 $u$ で，$\sum_l u_l e_l = 1$
- 各 $x_i$ について正の整数 $c_i$ と座標 $g_i$ で，$c_i x_i = \sum_l g_{il} e_l$

$e$ が基底である必要はない．使うのは整数ベクトルから値への写像だけ．

```agda
linear-combination-ℂ : (d : ℕ) → (Fin d → ℂ lzero) → (Fin d → ℤ) → ℂ lzero
linear-combination-ℂ d e v = sum-ℂ₀ d (λ l → mul-ℂ (complex-ℤ (v l)) (e l))

record coordinate-system-ℂ (k : ℕ) (x : Fin k → ℂ lzero) : UU (lsuc lzero)
  where
  constructor make-coordinate-system-ℂ
  field
    dim-coordinate-system-ℂ : ℕ

    generator-coordinate-system-ℂ : Fin dim-coordinate-system-ℂ → ℂ lzero

    structure-constant-coordinate-system-ℂ :
      Fin dim-coordinate-system-ℂ → Fin dim-coordinate-system-ℂ →
      Fin dim-coordinate-system-ℂ → ℤ

    eq-structure-constant-coordinate-system-ℂ :
      (j l : Fin dim-coordinate-system-ℂ) →
      mul-ℂ (generator-coordinate-system-ℂ j) (generator-coordinate-system-ℂ l) ＝
      linear-combination-ℂ
        ( dim-coordinate-system-ℂ)
        ( generator-coordinate-system-ℂ)
        ( structure-constant-coordinate-system-ℂ j l)

    unit-coordinate-system-ℂ : Fin dim-coordinate-system-ℂ → ℤ

    eq-unit-coordinate-system-ℂ :
      linear-combination-ℂ
        ( dim-coordinate-system-ℂ)
        ( generator-coordinate-system-ℂ)
        ( unit-coordinate-system-ℂ) ＝
      one-ℂ

    denominator-coordinate-system-ℂ : Fin k → ℕ

    is-positive-denominator-coordinate-system-ℂ :
      (i : Fin k) → leq-ℕ 1 (denominator-coordinate-system-ℂ i)

    numerator-coordinate-system-ℂ : Fin k → Fin dim-coordinate-system-ℂ → ℤ

    eq-numerator-coordinate-system-ℂ :
      (i : Fin k) →
      mul-ℂ (complex-ℕ (denominator-coordinate-system-ℂ i)) (x i) ＝
      linear-combination-ℂ
        ( dim-coordinate-system-ℂ)
        ( generator-coordinate-system-ℂ)
        ( numerator-coordinate-system-ℂ i)

open coordinate-system-ℂ public
```

### ベクトルの値・演算・大きさ

```agda
module _
  {k : ℕ} {x : Fin k → ℂ lzero} (S : coordinate-system-ℂ k x)
  where

  vector-coordinate-system-ℂ : UU lzero
  vector-coordinate-system-ℂ = Fin (dim-coordinate-system-ℂ S) → ℤ

  ev-coordinate-system-ℂ : vector-coordinate-system-ℂ → ℂ lzero
  ev-coordinate-system-ℂ =
    linear-combination-ℂ
      ( dim-coordinate-system-ℂ S)
      ( generator-coordinate-system-ℂ S)

  add-vector-coordinate-system-ℂ :
    vector-coordinate-system-ℂ → vector-coordinate-system-ℂ →
    vector-coordinate-system-ℂ
  add-vector-coordinate-system-ℂ v w l = add-ℤ (v l) (w l)

  scalar-mul-vector-coordinate-system-ℂ :
    ℤ → vector-coordinate-system-ℂ → vector-coordinate-system-ℂ
  scalar-mul-vector-coordinate-system-ℂ n v l = mul-ℤ n (v l)
```

積は構造定数で計算する：$(v w)_m = \sum_j \sum_l v_j w_l s_{jlm}$．
冪は $v^0 = u$，$v^{n+1} = v^n v$．

```agda
  mul-vector-coordinate-system-ℂ :
    vector-coordinate-system-ℂ → vector-coordinate-system-ℂ →
    vector-coordinate-system-ℂ
  mul-vector-coordinate-system-ℂ v w m =
    sum-ℤ
      ( dim-coordinate-system-ℂ S)
      ( λ j →
        sum-ℤ
          ( dim-coordinate-system-ℂ S)
          ( λ l →
            mul-ℤ
              ( mul-ℤ (v j) (w l))
              ( structure-constant-coordinate-system-ℂ S j l m)))

  power-vector-coordinate-system-ℂ :
    ℕ → vector-coordinate-system-ℂ → vector-coordinate-system-ℂ
  power-vector-coordinate-system-ℂ zero-ℕ v = unit-coordinate-system-ℂ S
  power-vector-coordinate-system-ℂ (succ-ℕ n) v =
    mul-vector-coordinate-system-ℂ (power-vector-coordinate-system-ℂ n v) v

  sup-norm-vector-coordinate-system-ℂ : vector-coordinate-system-ℂ → ℕ
  sup-norm-vector-coordinate-system-ℂ v =
    max-Fin-ℕ (dim-coordinate-system-ℂ S) (λ l → abs-ℤ (v l))
```

### 座標系の定数

- `max-denominator-coordinate-system-ℂ S`：$c = \max_i c_i$．
- `size-coordinate-system-ℂ S`：
  $U = 1 + \sum_{j,l,m} \lvert s_{jlm} \rvert + \sum_l \lvert u_l \rvert + \sum_{i,l} \lvert g_{il} \rvert + \sum_i c_i$．
  $U \ge 1$ で，$\max_{j,l} \sum_m \lvert s_{jlm} \rvert$，$\lVert u \rVert_1$，$\lVert g_i \rVert_1$，$c_i$ のどれよりも大きい．
  $A_0$ の上界（`bound-coefficient-auxiliary`）に使う．

```agda
  max-denominator-coordinate-system-ℂ : ℕ
  max-denominator-coordinate-system-ℂ =
    max-Fin-ℕ k (denominator-coordinate-system-ℂ S)

  size-coordinate-system-ℂ : ℕ
  size-coordinate-system-ℂ =
    succ-ℕ
      ( ( sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
          ( λ j →
            sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
              ( λ l →
                sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
                  ( λ m →
                    abs-ℤ (structure-constant-coordinate-system-ℂ S j l m))))) +ℕ
        ( ( sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
            ( λ l → abs-ℤ (unit-coordinate-system-ℂ S l))) +ℕ
          ( ( sum-fin-sequence-ℕ k
              ( λ i →
                sum-fin-sequence-ℕ (dim-coordinate-system-ℂ S)
                  ( λ l → abs-ℤ (numerator-coordinate-system-ℂ S i l)))) +ℕ
            ( sum-fin-sequence-ℕ k (denominator-coordinate-system-ℂ S)))))
```

### Liouville 型の定数

$c_0$ が座標系 $S$ の Liouville 定数であるとは：
すべての $X \in \mathbb{N}$ と $\max_l \lvert v_l \rvert \le X$ となる $v$ について，
$\lvert \mathrm{ev}(v) \rvert \cdot (c_0(X+1))^{c_0} < 1$ なら $\mathrm{ev}(v) = 0$．

```agda
  is-liouville-constant-coordinate-system-ℂ : ℕ → UU (lsuc lzero)
  is-liouville-constant-coordinate-system-ℂ c₀ =
    (X : ℕ) (v : vector-coordinate-system-ℂ) →
    leq-ℕ (sup-norm-vector-coordinate-system-ℂ v) X →
    le-ℝ
      ( mul-ℝ
        ( magnitude-ℂ (ev-coordinate-system-ℂ v))
        ( real-ℕ (exp-ℕ (c₀ *ℕ succ-ℕ X) c₀)))
      ( one-ℝ) →
    ev-coordinate-system-ℂ v ＝ zero-ℂ
```

## 三つの数 $(\alpha, \beta, \gamma)$

座標系は三つ組 $(\alpha, \beta, \gamma) = (E(\lambda), \beta, E(\beta\lambda))$ について作る．
`Fin 3` の添字は `nat-Fin` で順に $0, 1, 2$ になるものを使う．

```agda
index-α-Fin-3 : Fin 3
index-α-Fin-3 = inl (inl (inr star))

index-β-Fin-3 : Fin 3
index-β-Fin-3 = inl (inr star)

index-γ-Fin-3 : Fin 3
index-γ-Fin-3 = inr star

triple-ℂ : ℂ lzero → ℂ lzero → ℂ lzero → Fin 3 → ℂ lzero
triple-ℂ α β γ (inl (inl (inr _))) = α
triple-ℂ α β γ (inl (inr _)) = β
triple-ℂ α β γ (inr _) = γ
```

## 補助函数の値 $F_t(h)$

$$
F_t(h) = \sum_{0 \le a, b \le L} p(a,b)\,(a + b\beta)^t\,\alpha^{ah}\,\gamma^{bh}
$$

$E$ を使わない有限和として定義する．$a, b$ は `nat-Fin` で自然数にしてから $\mathbb{C}$ に入れる．
二重の和は `Fin (L+1)` 上の和の入れ子にする（Fubini は `Sums/Reindexing` にある）．

```agda
number-of-unknowns-auxiliary : ℕ → ℕ
number-of-unknowns-auxiliary L = exp-ℕ (succ-ℕ L) 2

coefficient-auxiliary : ℕ → UU lzero
coefficient-auxiliary L = Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℤ

node-auxiliary-ℂ :
  (L : ℕ) → ℂ lzero → Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
node-auxiliary-ℂ L β a b =
  add-ℂ
    ( complex-ℕ (nat-Fin (succ-ℕ L) a))
    ( mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β)

term-auxiliary-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → (t h : ℕ) →
  Fin (succ-ℕ L) → Fin (succ-ℕ L) → ℂ lzero
term-auxiliary-ℂ L p α β γ t h a b =
  mul-ℂ
    ( complex-ℤ (p a b))
    ( mul-ℂ
      ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
      ( mul-ℂ
        ( power-ℂ₀ (nat-Fin (succ-ℕ L) a *ℕ h) α)
        ( power-ℂ₀ (nat-Fin (succ-ℕ L) b *ℕ h) γ)))

auxiliary-value-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → (t h : ℕ) → ℂ lzero
auxiliary-value-ℂ L p α β γ t h =
  sum-ℂ₀
    ( succ-ℕ L)
    ( λ a → sum-ℂ₀ (succ-ℕ L) (λ b → term-auxiliary-ℂ L p α β γ t h a b))
```

### 零点の条件 $(\mathrm{II})_M$

`vanishes-range-auxiliary-ℂ L p α β γ T H`：$t < T$，$h < H$ のすべてで $F_t(h) = 0$．
$(\mathrm{II})_M$ はその $T = M^6$，$H = M$ の場合．

```agda
vanishes-range-auxiliary-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → (T H : ℕ) →
  UU (lsuc lzero)
vanishes-range-auxiliary-ℂ L p α β γ T H =
  (t h : ℕ) → le-ℕ t T → le-ℕ h H →
  auxiliary-value-ℂ L p α β γ t h ＝ zero-ℂ

vanishes-auxiliary-ℂ :
  (L : ℕ) → coefficient-auxiliary L → (α β γ : ℂ lzero) → ℕ → UU (lsuc lzero)
vanishes-auxiliary-ℂ L p α β γ M =
  vanishes-range-auxiliary-ℂ L p α β γ (exp-ℕ M 6) M
```

## 項の座標 $w(t,h,a,b)$ と $A_0$

$c_\alpha, c_\beta, c_\gamma$ と $g_\alpha, g_\beta, g_\gamma$ を三つ組の座標系の分母・分子とし，

$$
D_{t,h} = c_\beta^{\,t}\,(c_\alpha c_\gamma)^{Lh}
$$

とおく．$D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$ の座標を，次の式で**計算する函数として**定義する．

$$
w(t,h,a,b) = c_\alpha^{(L-a)h}\, c_\gamma^{(L-b)h} \cdot
  \bigl(v_{ab}^{\,t} \cdot g_\alpha^{\,ah} \cdot g_\gamma^{\,bh}\bigr),
\qquad v_{ab} = a c_\beta\, u + b\, g_\beta
$$

（積・冪は構造定数によるもの．）$\mathrm{ev}(v_{ab}) = c_\beta(a+b\beta)$，$\mathrm{ev}(g_\alpha) = c_\alpha\alpha$ なので，
$\mathrm{ev}(w(t,h,a,b)) = D_{t,h}(a+b\beta)^t\alpha^{ah}\gamma^{bh}$ となる．
これは定義の一部ではなく，補題として示す（`ev-coordinate-term-auxiliary`，`Gelfond/CoordinateArithmetic`）．
$L - a$ は `dist-ℕ L a` で書く（$a \le L$ なので差と一致する）．

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  where

  denominator-α-coordinate-system-ℂ : ℕ
  denominator-α-coordinate-system-ℂ =
    denominator-coordinate-system-ℂ S index-α-Fin-3

  denominator-β-coordinate-system-ℂ : ℕ
  denominator-β-coordinate-system-ℂ =
    denominator-coordinate-system-ℂ S index-β-Fin-3

  denominator-γ-coordinate-system-ℂ : ℕ
  denominator-γ-coordinate-system-ℂ =
    denominator-coordinate-system-ℂ S index-γ-Fin-3

  denominator-auxiliary : (L t h : ℕ) → ℕ
  denominator-auxiliary L t h =
    exp-ℕ denominator-β-coordinate-system-ℂ t *ℕ
    exp-ℕ
      ( denominator-α-coordinate-system-ℂ *ℕ denominator-γ-coordinate-system-ℂ)
      ( L *ℕ h)

  coordinate-node-auxiliary :
    (L : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-system-ℂ S
  coordinate-node-auxiliary L a b =
    add-vector-coordinate-system-ℂ S
      ( scalar-mul-vector-coordinate-system-ℂ S
        ( int-ℕ (nat-Fin (succ-ℕ L) a *ℕ denominator-β-coordinate-system-ℂ))
        ( unit-coordinate-system-ℂ S))
      ( scalar-mul-vector-coordinate-system-ℂ S
        ( int-ℕ (nat-Fin (succ-ℕ L) b))
        ( numerator-coordinate-system-ℂ S index-β-Fin-3))

  coordinate-term-auxiliary :
    (L t h : ℕ) → Fin (succ-ℕ L) → Fin (succ-ℕ L) →
    vector-coordinate-system-ℂ S
  coordinate-term-auxiliary L t h a b =
    scalar-mul-vector-coordinate-system-ℂ S
      ( int-ℕ
        ( exp-ℕ
            ( denominator-α-coordinate-system-ℂ)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) a) *ℕ h) *ℕ
          exp-ℕ
            ( denominator-γ-coordinate-system-ℂ)
            ( dist-ℕ L (nat-Fin (succ-ℕ L) b) *ℕ h)))
      ( mul-vector-coordinate-system-ℂ S
        ( mul-vector-coordinate-system-ℂ S
          ( power-vector-coordinate-system-ℂ S t
            ( coordinate-node-auxiliary L a b))
          ( power-vector-coordinate-system-ℂ S
            ( nat-Fin (succ-ℕ L) a *ℕ h)
            ( numerator-coordinate-system-ℂ S index-α-Fin-3)))
        ( power-vector-coordinate-system-ℂ S
          ( nat-Fin (succ-ℕ L) b *ℕ h)
          ( numerator-coordinate-system-ℂ S index-γ-Fin-3)))
```

$A_0(L,T,H)$：$t < T$，$h < H$，$a, b \le L$ にわたる $w(t,h,a,b)$ の成分の絶対値の最大値．
範囲が空なら $0$．

```agda
  max-coefficient-auxiliary : (L T H : ℕ) → ℕ
  max-coefficient-auxiliary L T H =
    max-Fin-ℕ T
      ( λ t →
        max-Fin-ℕ H
          ( λ h →
            max-Fin-ℕ (succ-ℕ L)
              ( λ a →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b →
                    sup-norm-vector-coordinate-system-ℂ S
                      ( coordinate-term-auxiliary L
                        ( nat-Fin T t)
                        ( nat-Fin H h)
                        ( a)
                        ( b))))))
```

### $A_0$ の明示的な上界の式

$$
\mathrm{bound}(U, L, T, H) = U^5 \cdot \bigl(2(L+1)U^3\bigr)^{T} \cdot U^{4LH}
$$

これが $A_0(L,T,H)$ の上界になること（$U$ = `size-coordinate-system-ℂ S`）は
`leq-bound-coefficient-auxiliary`（`Gelfond/Siegel`）で示す．導出もそこに書く．

```agda
bound-coefficient-auxiliary : (U L T H : ℕ) → ℕ
bound-coefficient-auxiliary U L T H =
  exp-ℕ U 5 *ℕ
  ( exp-ℕ (2 *ℕ (succ-ℕ L *ℕ exp-ℕ U 3)) T *ℕ
    exp-ℕ U (4 *ℕ (L *ℕ H)))
```

## 外挿の不等式

パラメータ：$c$（分母の最大値），$c_0$（Liouville 定数），$\Lambda \ge \lvert\lambda\rvert, \lvert\beta\rvert$，
$L$，$M$，$B \ge \lvert p \rvert$，$A \ge A_0(L, (M+1)^6, M+1)$．
$T_1 = (M+1)^6$，$\nu = M^7$，$n = (L+1)^2$ とおく．

$$
\underbrace{c^{T_1 + 2LM}}_{D_{\max}} \cdot T_1! \cdot nB \cdot 3^{L(1+\Lambda)M^3}
\cdot (2M\Lambda+1)^{\nu} \cdot \bigl(c_0(nBA+1)\bigr)^{c_0}
< (M^3 - M\Lambda)^{\nu}
$$

と，$M\Lambda < M^3$ の二つを合わせたもの．引き算は `dist-ℕ` で書き，$M\Lambda < M^3$ を別に要求するので，
`dist-ℕ` は本当の差 $M^3 - M\Lambda$ に一致する（$M = 0$ のときは $M\Lambda < M^3$ が偽なので，条件全体が偽）．

各因子の出どころ（$t_1 < T_1$，$h_1 \le M$ での $F_{t_1}(h_1)$ を考える．`extrapolation-step` の証明の筋道）：

- **Schwarz の因子** $(2M\Lambda+1)^{\nu} / (M^3 - M\Lambda)^{\nu}$：
  零点 $\zeta_h = h\lambda$（$h < M$，各位数 $M^6$）について，`schwarz-cauchy-series-ℂ` の因子
  $((r + \lvert\zeta\rvert)/(R - \lvert\zeta\rvert))^{M^6}$ を $M$ 点ぶん掛けたもの．
  $r = M\Lambda + 1 \ge \lvert h_1\lambda\rvert + 1$，$R = M^3$，$\lvert\zeta\rvert \le M\Lambda$ なので，
  一つの因子は $(2M\Lambda+1)/(M^3 - M\Lambda)$ 以下，指数の合計は $\nu = M \cdot M^6 = M^7$．
- **$T_1!$**：Cauchy の不等式 $\lvert g^{(t_1)}(w)\rvert \le t_1!\,\lVert g\rVert_{\lvert w\rvert+1}$ の $t_1!$（$t_1 < T_1$）．
- **$nB \cdot 3^{L(1+\Lambda)M^3}$**：補助函数のノルム $\lVert F\rVert_R \le \sum\lvert p\rvert \cdot 3^{KR}$（`auxiliary-series-ℂ`）で，
  $\sum\lvert p\rvert \le nB$，$K = L(1+\Lambda) \ge \lvert a + b\beta\rvert$，$R = M^3$．
- **$D_{\max} = c^{T_1 + 2LM}$**：スケーリング $D_{t_1,h_1} = c_\beta^{t_1}(c_\alpha c_\gamma)^{Lh_1} \le c^{T_1 + 2LM}$．
  $D_{t_1,h_1} F_{t_1}(h_1)$ が座標系の元 $\mathrm{ev}(W)$，$W = \sum p(a,b)\,w(t_1,h_1,a,b)$ になる．
- **$(c_0(nBA+1))^{c_0}$**：Liouville（`liouville-coordinate-system-ℂ`）．$W$ の成分は $nBA$ 以下なので，$X = nBA$ とおく．

以上から $\lvert\mathrm{ev}(W)\rvert \cdot (c_0(X+1))^{c_0} < 1$ となり，Liouville 定数の性質により $\mathrm{ev}(W) = 0$，
$D_{t_1,h_1} \ge 1$ なので $F_{t_1}(h_1) = 0$．

```agda
first-order-extrapolation : ℕ → ℕ
first-order-extrapolation M = exp-ℕ (succ-ℕ M) 6

number-of-zeros-extrapolation : ℕ → ℕ
number-of-zeros-extrapolation M = exp-ℕ M 7

max-denominator-extrapolation : (c L M : ℕ) → ℕ
max-denominator-extrapolation c L M =
  exp-ℕ c (first-order-extrapolation M +ℕ 2 *ℕ (L *ℕ M))

left-side-extrapolation-inequality : (c c₀ Λ L M B A : ℕ) → ℕ
left-side-extrapolation-inequality c c₀ Λ L M B A =
  max-denominator-extrapolation c L M *ℕ
  ( factorial-ℕ (first-order-extrapolation M) *ℕ
    ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ
      ( exp-ℕ 3 (L *ℕ (succ-ℕ Λ *ℕ exp-ℕ M 3)) *ℕ
        ( exp-ℕ
            ( succ-ℕ (2 *ℕ (M *ℕ Λ)))
            ( number-of-zeros-extrapolation M) *ℕ
          exp-ℕ
            ( c₀ *ℕ succ-ℕ ((number-of-unknowns-auxiliary L *ℕ B) *ℕ A))
            ( c₀)))))

right-side-extrapolation-inequality : (Λ M : ℕ) → ℕ
right-side-extrapolation-inequality Λ M =
  exp-ℕ (dist-ℕ (exp-ℕ M 3) (M *ℕ Λ)) (number-of-zeros-extrapolation M)

extrapolation-inequality : (c c₀ Λ L M B A : ℕ) → UU lzero
extrapolation-inequality c c₀ Λ L M B A =
  le-ℕ (M *ℕ Λ) (exp-ℕ M 3) ×
  le-ℕ
    ( left-side-extrapolation-inequality c c₀ Λ L M B A)
    ( right-side-extrapolation-inequality Λ M)
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers 52 (1979),
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf
  （このファイルの作成者は直接は読んでいない．（未確認））
  - §2.1 Thm 2.1.1 pp. 2.1–2.5 — 補助函数 $F_t(h)$（`auxiliary-value-ℂ`），
    パラメータ $L = N^4$, $T = N^6$, $H = N$, $R = M^3$ と $(\mathrm{II})_M$（`vanishes-auxiliary-ℂ`）．
  - Lemma 1.1.2 p. 1.3 — Liouville 型の下界（`is-liouville-constant-coordinate-system-ℂ` の形）．
- 座標系（整数座標，構造定数，$c_i x_i$ がモニック多項式の根）は，このプロジェクトでの構成（STRUCTURE.md §4.1）．
- 外挿の不等式の各因子の割り当て（上の節）と $A_0$ の上界の式は，このファイルで導いた自前の計算．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/maximum-natural-numbers`（`max-Fin-ℕ`），
  `elementary-number-theory/distance-natural-numbers`（`dist-ℕ`），
  `elementary-number-theory/sums-of-finite-sequences-of-natural-numbers`（`sum-fin-sequence-ℕ`），
  `real-numbers/rational-real-numbers`（`real-ℤ`，`real-ℕ`），
  `complex-numbers/complex-numbers`（`complex-ℝ`，`complex-ℕ`）．
