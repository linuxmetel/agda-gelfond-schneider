# 代数的従属・代数的独立・超越性の定義

このモジュールには**定義だけ**を置き，証明は書かない．
主定理の主張を読むのに必要な定義は，このモジュールと `GelfondSchneider.Polynomials.Multivariate`，
`GelfondSchneider.Analysis.Exponential.Definitions` にまとまっている（STRUCTURE.md §2）．

基本の定義は一般の Heyting field $F$ の上で行う．係数は $\mathbb{Z}$ で，
$f \in \mathbb{Z}[x_1, \ldots, x_n]$ の $a : \mathrm{Fin}\,n \to F$ での値 $f(a)$ は
`ev-integer-polynomial` で与える．

| 名前 | 意味 |
|---|---|
| 代数的従属 | $\exists f.\ f \neq 0 \wedge f(a) = 0$ |
| 代数的独立 | $\forall f.\ f(a) = 0 \to f = 0$ |
| 強い代数的独立（肯定形） | $\forall f.\ f \neq 0 \to f(a) \mathrel{\#} 0$ |
| 代数的 / 超越的 | $n = 1$ の場合の従属 / 独立 |

超越数・代数的数は $F = \mathbb{C}$ としたものとして定義する．

```agda
module GelfondSchneider.Transcendence.Definitions where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.propositions
open import foundation.sets
open import foundation.subtypes
open import foundation.negation
open import foundation.conjunction
open import foundation.existential-quantification
open import foundation.dependent-products-propositions

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.rational-numbers

open import real-numbers.rational-real-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.heyting-fields

open import complex-numbers.complex-numbers
open import complex-numbers.field-of-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
```

</details>

## 一般の Heyting field での定義

```agda
module _
  {l : Level} (F : Heyting-Field l)
  where

  ev-integer-polynomial-Heyting-Field :
    (n : ℕ) → (Fin n → type-Heyting-Field F) →
    integer-polynomial n → type-Heyting-Field F
  ev-integer-polynomial-Heyting-Field =
    ev-integer-polynomial (commutative-ring-Heyting-Field F)

  is-zero-integer-polynomial-Prop : (n : ℕ) → integer-polynomial n → Prop lzero
  is-zero-integer-polynomial-Prop n f =
    Id-Prop
      ( set-Commutative-Ring (integer-polynomial-Commutative-Ring n))
      ( f)
      ( zero-integer-polynomial n)

  is-root-integer-polynomial-Heyting-Field-Prop :
    (n : ℕ) → (Fin n → type-Heyting-Field F) → integer-polynomial n → Prop l
  is-root-integer-polynomial-Heyting-Field-Prop n a f =
    Id-Prop
      ( set-Heyting-Field F)
      ( ev-integer-polynomial-Heyting-Field n a f)
      ( zero-Heyting-Field F)
```

### 代数的従属と代数的独立

```agda
  is-algebraically-dependent-prop-Heyting-Field :
    (n : ℕ) → (Fin n → type-Heyting-Field F) → Prop l
  is-algebraically-dependent-prop-Heyting-Field n a =
    ∃ ( integer-polynomial n)
      ( λ f →
        ( ¬' (is-zero-integer-polynomial-Prop n f)) ∧
        ( is-root-integer-polynomial-Heyting-Field-Prop n a f))

  is-algebraically-independent-prop-Heyting-Field :
    (n : ℕ) → (Fin n → type-Heyting-Field F) → Prop l
  is-algebraically-independent-prop-Heyting-Field n a =
    Π-Prop
      ( integer-polynomial n)
      ( λ f →
        hom-Prop
          ( is-root-integer-polynomial-Heyting-Field-Prop n a f)
          ( is-zero-integer-polynomial-Prop n f))
```

### 強い代数的独立（肯定形）

$0$ でない多項式の値が $0$ から離れている（`apart-Heyting-Field`，つまり差が可逆である）こと．

```agda
  is-strongly-algebraically-independent-prop-Heyting-Field :
    (n : ℕ) → (Fin n → type-Heyting-Field F) → Prop l
  is-strongly-algebraically-independent-prop-Heyting-Field n a =
    Π-Prop
      ( integer-polynomial n)
      ( λ f →
        hom-Prop
          ( ¬' (is-zero-integer-polynomial-Prop n f))
          ( apart-prop-Heyting-Field F
            ( ev-integer-polynomial-Heyting-Field n a f)
            ( zero-Heyting-Field F)))
```

### 一つの元の場合：代数的・超越的

```agda
  is-algebraic-prop-Heyting-Field : type-Heyting-Field F → Prop l
  is-algebraic-prop-Heyting-Field x =
    is-algebraically-dependent-prop-Heyting-Field 1 (λ _ → x)

  is-algebraic-Heyting-Field : type-Heyting-Field F → UU l
  is-algebraic-Heyting-Field x = type-Prop (is-algebraic-prop-Heyting-Field x)

  is-transcendental-prop-Heyting-Field : type-Heyting-Field F → Prop l
  is-transcendental-prop-Heyting-Field x =
    is-algebraically-independent-prop-Heyting-Field 1 (λ _ → x)

  is-transcendental-Heyting-Field : type-Heyting-Field F → UU l
  is-transcendental-Heyting-Field x =
    type-Prop (is-transcendental-prop-Heyting-Field x)

  is-strongly-transcendental-prop-Heyting-Field : type-Heyting-Field F → Prop l
  is-strongly-transcendental-prop-Heyting-Field x =
    is-strongly-algebraically-independent-prop-Heyting-Field 1 (λ _ → x)
```

## 複素数の場合：代数的数と超越数

```agda
module _
  {l : Level}
  where

  is-algebraic-prop-ℂ : ℂ l → Prop (lsuc l)
  is-algebraic-prop-ℂ = is-algebraic-prop-Heyting-Field (heyting-field-ℂ l)

  is-algebraic-ℂ : ℂ l → UU (lsuc l)
  is-algebraic-ℂ z = type-Prop (is-algebraic-prop-ℂ z)

  is-transcendental-prop-ℂ : ℂ l → Prop (lsuc l)
  is-transcendental-prop-ℂ =
    is-transcendental-prop-Heyting-Field (heyting-field-ℂ l)

  is-transcendental-ℂ : ℂ l → UU (lsuc l)
  is-transcendental-ℂ z = type-Prop (is-transcendental-prop-ℂ z)

  is-strongly-transcendental-prop-ℂ : ℂ l → Prop (lsuc l)
  is-strongly-transcendental-prop-ℂ =
    is-strongly-transcendental-prop-Heyting-Field (heyting-field-ℂ l)

  is-strongly-transcendental-ℂ : ℂ l → UU (lsuc l)
  is-strongly-transcendental-ℂ z = type-Prop (is-strongly-transcendental-prop-ℂ z)

algebraic-number-ℂ : (l : Level) → UU (lsuc l)
algebraic-number-ℂ l = type-subtype (is-algebraic-prop-ℂ {l})

transcendental-number-ℂ : (l : Level) → UU (lsuc l)
transcendental-number-ℂ l = type-subtype (is-transcendental-prop-ℂ {l})
```

## 有理数であること

```agda
is-rational-prop-ℂ : ℂ lzero → Prop (lsuc lzero)
is-rational-prop-ℂ z = ∃ ℚ (λ q → Id-Prop (ℂ-Set lzero) (complex-ℝ (real-ℚ q)) z)

is-rational-ℂ : ℂ lzero → UU (lsuc lzero)
is-rational-ℂ z = type-Prop (is-rational-prop-ℂ z)
```

## 参考文献

- agda-unimath, *Heyting fields*,
  https://unimath.github.io/agda-unimath/commutative-algebra.heyting-fields.html
  — `Heyting-Field` の定義（可逆でない元は 0，という公理）と，アパートネス `apart-prop-Heyting-Field`（差が可逆であること）．
  強い代数的独立の定義に使用．
- agda-unimath, *The field of complex numbers*,
  https://unimath.github.io/agda-unimath/complex-numbers.field-of-complex-numbers.html
  — `heyting-field-ℂ`．超越数・代数的数を $F = \mathbb{C}$ の場合として定義するのに使用．
- 構成的数学での Heyting field とアパートネスの一般論：
  R. Mines, F. Richman, W. Ruitenburg, *A Course in Constructive Algebra*（Springer, 1988）．該当する章は未確認（未確認）．
- 代数的独立の定義「$f(a) = 0 \Rightarrow f = 0$」は標準的なもの．否定形と肯定形（アパートネス）に分けたのは，このプロジェクトでの設計（STRUCTURE.md §1，§2）．
