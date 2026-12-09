# 自然数の冪の不等式

`parameters-gelfond` で使う，自然数の冪・積・階乗についての一般的な不等式．
agda-unimath の `exponentiation-natural-numbers` には冪の単調性がないので，ここで示す．

| 名前 | 内容 |
|---|---|
| `concatenate-leq-ℕ` | $x \le y \le z \Rightarrow x \le z$（推移律を前向きの順で） |
| `leq-left-summand-ℕ`，`leq-right-summand-ℕ` | $x + y \le z \Rightarrow x \le z$，$y \le z$ |
| `left-swap-mul-ℕ` | $a(bc) = b(ac)$ |
| `square-exp-ℕ` | $x^2 = x x$ |
| `leq-one-exp-ℕ` | $1 \le x \Rightarrow 1 \le x^k$ |
| `preserves-leq-exp-base-ℕ` | $x \le y \Rightarrow x^k \le y^k$ |
| `preserves-leq-exp-exponent-ℕ` | $1 \le x$，$a \le b \Rightarrow x^a \le x^b$ |
| `preserves-le-left-mul-positive-ℕ` | $1 \le k$，$a < b \Rightarrow ka < kb$ |
| `reflects-le-right-add-ℕ` | $x + z < y + z \Rightarrow x < y$ |
| `preserves-le-exp-base-ℕ` | $1 \le k$，$x < y \Rightarrow x^k < y^k$ |
| `leq-factorial-exp-ℕ` | $n! \le n^n$ |
| `leq-mul-exp-ℕ` | $x \le M^a$，$y \le M^b \Rightarrow xy \le M^{a+b}$ |
| `leq-exp-exp-ℕ` | $1 \le M$，$x \le M^j$，$je \le f \Rightarrow x^e \le M^f$ |
| `leq-exp-one-ℕ` | $1 \le M$，$1 \le a \Rightarrow M \le M^a$ |
| `leq-add-mul-ℕ` | $x \le aP$，$y \le bP \Rightarrow x + y \le (a+b)P$ |
| `leq-mul-exp-mul-ℕ` | $x \le M^{aP}$，$y \le M^{bP} \Rightarrow xy \le M^{(a+b)P}$ |
| `leq-succ-exp-mul-ℕ` | $2 \le M$，$1 \le P$，$x \le M^{aP} \Rightarrow x + 1 \le M^{(a+1)P}$ |

```agda
module GelfondSchneider.Gelfond.Parameters.Inequalities where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-functions
open import foundation.identity-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.factorials
```

</details>

## 推移律・和・積の小さな補題

```agda
abstract
  concatenate-leq-ℕ :
    (x y z : ℕ) → leq-ℕ x y → leq-ℕ y z → leq-ℕ x z
  concatenate-leq-ℕ x y z H K = transitive-leq-ℕ x y z K H

  leq-left-summand-ℕ : (x y z : ℕ) → leq-ℕ (x +ℕ y) z → leq-ℕ x z
  leq-left-summand-ℕ x y z H = transitive-leq-ℕ x (x +ℕ y) z H (leq-add-ℕ x y)

  leq-right-summand-ℕ : (x y z : ℕ) → leq-ℕ (x +ℕ y) z → leq-ℕ y z
  leq-right-summand-ℕ x y z H =
    transitive-leq-ℕ y (x +ℕ y) z H (leq-add-ℕ' y x)

  left-swap-mul-ℕ : (a b c : ℕ) → a *ℕ (b *ℕ c) ＝ b *ℕ (a *ℕ c)
  left-swap-mul-ℕ a b c =
    ( inv (associative-mul-ℕ a b c)) ∙
    ( ap (_*ℕ c) (commutative-mul-ℕ a b)) ∙
    ( associative-mul-ℕ b a c)

  square-exp-ℕ : (x : ℕ) → exp-ℕ x 2 ＝ x *ℕ x
  square-exp-ℕ x = ap (_*ℕ x) (left-unit-law-mul-ℕ x)
```

## 冪の単調性

```agda
abstract
  leq-one-exp-ℕ :
    (x k : ℕ) → leq-ℕ 1 x → leq-ℕ 1 (exp-ℕ x k)
  leq-one-exp-ℕ x zero-ℕ H = refl-leq-ℕ 1
  leq-one-exp-ℕ x (succ-ℕ k) H =
    preserves-leq-mul-ℕ 1 (exp-ℕ x k) 1 x (leq-one-exp-ℕ x k H) H

  preserves-leq-exp-base-ℕ :
    (k x y : ℕ) → leq-ℕ x y → leq-ℕ (exp-ℕ x k) (exp-ℕ y k)
  preserves-leq-exp-base-ℕ zero-ℕ x y H = refl-leq-ℕ 1
  preserves-leq-exp-base-ℕ (succ-ℕ k) x y H =
    preserves-leq-mul-ℕ (exp-ℕ x k) (exp-ℕ y k) x y
      ( preserves-leq-exp-base-ℕ k x y H)
      ( H)

  preserves-leq-exp-exponent-ℕ :
    (x a b : ℕ) → leq-ℕ 1 x → leq-ℕ a b → leq-ℕ (exp-ℕ x a) (exp-ℕ x b)
  preserves-leq-exp-exponent-ℕ x zero-ℕ b H K = leq-one-exp-ℕ x b H
  preserves-leq-exp-exponent-ℕ x (succ-ℕ a) zero-ℕ H ()
  preserves-leq-exp-exponent-ℕ x (succ-ℕ a) (succ-ℕ b) H K =
    preserves-leq-left-mul-ℕ x (exp-ℕ x a) (exp-ℕ x b)
      ( preserves-leq-exp-exponent-ℕ x a b H K)
```

## 狭義の不等式

```agda
abstract
  leq-one-le-ℕ : (x y : ℕ) → le-ℕ x y → leq-ℕ 1 y
  leq-one-le-ℕ x y H =
    leq-succ-le-ℕ 0 y (concatenate-leq-le-ℕ {0} {x} {y} star H)

  preserves-le-left-mul-positive-ℕ :
    (k a b : ℕ) → leq-ℕ 1 k → le-ℕ a b → le-ℕ (k *ℕ a) (k *ℕ b)
  preserves-le-left-mul-positive-ℕ k a b H K =
    le-leq-succ-ℕ (k *ℕ a) (k *ℕ b)
      ( concatenate-leq-ℕ (succ-ℕ (k *ℕ a)) (k *ℕ succ-ℕ a) (k *ℕ b)
        ( concatenate-leq-eq-ℕ
          ( succ-ℕ (k *ℕ a))
          ( preserves-leq-right-add-ℕ (k *ℕ a) 1 k H)
          ( ( commutative-add-ℕ (k *ℕ a) k) ∙
            ( inv (right-successor-law-mul-ℕ k a))))
        ( preserves-leq-right-mul-ℕ k (succ-ℕ a) b (leq-succ-le-ℕ a b K)))

  reflects-le-right-add-ℕ :
    (z x y : ℕ) → le-ℕ (x +ℕ z) (y +ℕ z) → le-ℕ x y
  reflects-le-right-add-ℕ zero-ℕ x y H = H
  reflects-le-right-add-ℕ (succ-ℕ z) x y H = reflects-le-right-add-ℕ z x y H

  preserves-le-exp-base-ℕ :
    (k x y : ℕ) → leq-ℕ 1 k → le-ℕ x y → le-ℕ (exp-ℕ x k) (exp-ℕ y k)
  preserves-le-exp-base-ℕ zero-ℕ x y () K
  preserves-le-exp-base-ℕ (succ-ℕ k) x y H K =
    concatenate-leq-le-ℕ
      { exp-ℕ x k *ℕ x}
      { exp-ℕ y k *ℕ x}
      { exp-ℕ y k *ℕ y}
      ( preserves-leq-left-mul-ℕ x (exp-ℕ x k) (exp-ℕ y k)
        ( preserves-leq-exp-base-ℕ k x y (leq-le-ℕ x y K)))
      ( preserves-le-left-mul-positive-ℕ (exp-ℕ y k) x y
        ( leq-one-exp-ℕ y k (leq-one-le-ℕ x y K))
        ( K))
```

## 階乗

$(n+1)! = n!\,(n+1) \le n^n (n+1) \le (n+1)^n (n+1) = (n+1)^{n+1}$．

```agda
abstract
  leq-factorial-exp-ℕ : (n : ℕ) → leq-ℕ (factorial-ℕ n) (exp-ℕ n n)
  leq-factorial-exp-ℕ zero-ℕ = refl-leq-ℕ 1
  leq-factorial-exp-ℕ (succ-ℕ n) =
    preserves-leq-left-mul-ℕ (succ-ℕ n) (factorial-ℕ n) (exp-ℕ (succ-ℕ n) n)
      ( concatenate-leq-ℕ
        ( factorial-ℕ n) (exp-ℕ n n) (exp-ℕ (succ-ℕ n) n)
        ( leq-factorial-exp-ℕ n)
        ( preserves-leq-exp-base-ℕ n n (succ-ℕ n) (succ-leq-ℕ n)))
```

## $M$ の冪による上界の計算

```agda
abstract
  leq-mul-exp-ℕ :
    (M a b x y : ℕ) → leq-ℕ x (exp-ℕ M a) → leq-ℕ y (exp-ℕ M b) →
    leq-ℕ (x *ℕ y) (exp-ℕ M (a +ℕ b))
  leq-mul-exp-ℕ M a b x y H K =
    concatenate-leq-eq-ℕ (x *ℕ y)
      ( preserves-leq-mul-ℕ x (exp-ℕ M a) y (exp-ℕ M b) H K)
      ( inv (left-distributive-exp-add-ℕ M a b))

  leq-exp-exp-ℕ :
    (M j e f x : ℕ) → leq-ℕ 1 M → leq-ℕ x (exp-ℕ M j) → leq-ℕ (j *ℕ e) f →
    leq-ℕ (exp-ℕ x e) (exp-ℕ M f)
  leq-exp-exp-ℕ M j e f x H K L =
    concatenate-leq-ℕ (exp-ℕ x e) (exp-ℕ M (j *ℕ e)) (exp-ℕ M f)
      ( concatenate-leq-eq-ℕ (exp-ℕ x e)
        ( preserves-leq-exp-base-ℕ e x (exp-ℕ M j) K)
        ( inv (exp-mul-ℕ M j e)))
      ( preserves-leq-exp-exponent-ℕ M (j *ℕ e) f H L)

  leq-exp-one-ℕ :
    (M a : ℕ) → leq-ℕ 1 M → leq-ℕ 1 a → leq-ℕ M (exp-ℕ M a)
  leq-exp-one-ℕ M a H K =
    concatenate-eq-leq-ℕ (exp-ℕ M a)
      ( inv (left-unit-law-mul-ℕ M))
      ( preserves-leq-exp-exponent-ℕ M 1 a H K)

  leq-add-mul-ℕ :
    (a b P x y : ℕ) → leq-ℕ x (a *ℕ P) → leq-ℕ y (b *ℕ P) →
    leq-ℕ (x +ℕ y) ((a +ℕ b) *ℕ P)
  leq-add-mul-ℕ a b P x y H K =
    concatenate-leq-eq-ℕ (x +ℕ y)
      ( preserves-leq-add-ℕ {x} {a *ℕ P} {y} {b *ℕ P} H K)
      ( inv (right-distributive-mul-add-ℕ a b P))

  leq-mul-exp-mul-ℕ :
    (M P a b x y : ℕ) →
    leq-ℕ x (exp-ℕ M (a *ℕ P)) → leq-ℕ y (exp-ℕ M (b *ℕ P)) →
    leq-ℕ (x *ℕ y) (exp-ℕ M ((a +ℕ b) *ℕ P))
  leq-mul-exp-mul-ℕ M P a b x y H K =
    concatenate-leq-eq-ℕ (x *ℕ y)
      ( leq-mul-exp-ℕ M (a *ℕ P) (b *ℕ P) x y H K)
      ( ap (exp-ℕ M) (inv (right-distributive-mul-add-ℕ a b P)))
```

$x + 1 \le 2y \le My \le M^P y = M^{(a+1)P}$（$y = M^{aP} \ge 1$）．

```agda
abstract
  leq-succ-exp-mul-ℕ :
    (M P a x : ℕ) → leq-ℕ 2 M → leq-ℕ 1 P →
    leq-ℕ x (exp-ℕ M (a *ℕ P)) →
    leq-ℕ (succ-ℕ x) (exp-ℕ M (succ-ℕ a *ℕ P))
  leq-succ-exp-mul-ℕ M P a x H K L =
    concatenate-leq-ℕ (succ-ℕ x) (y *ℕ 2) (exp-ℕ M (succ-ℕ a *ℕ P))
      ( concatenate-leq-eq-ℕ
        ( succ-ℕ x)
        ( preserves-leq-add-ℕ {x} {y} {1} {y} L (leq-one-exp-ℕ M (a *ℕ P) H1))
        ( inv (right-two-law-mul-ℕ y)))
      ( concatenate-leq-ℕ (y *ℕ 2) (y *ℕ M) (exp-ℕ M (succ-ℕ a *ℕ P))
        ( preserves-leq-right-mul-ℕ y 2 M H)
        ( concatenate-leq-eq-ℕ
          ( y *ℕ M)
          ( preserves-leq-right-mul-ℕ y M (exp-ℕ M P) (leq-exp-one-ℕ M P H1 K))
          ( inv (left-distributive-exp-add-ℕ M (a *ℕ P) P))))
    where
    y : ℕ
    y = exp-ℕ M (a *ℕ P)

    H1 : leq-ℕ 1 M
    H1 = transitive-leq-ℕ 1 2 M H star
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（自然数の初等的な不等式）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`（`left-distributive-exp-add-ℕ`，`right-distributive-exp-mul-ℕ`，`exp-mul-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-mul-ℕ` など），
  `elementary-number-theory/strict-inequality-natural-numbers`（`concatenate-leq-le-ℕ`，`le-leq-succ-ℕ` など），
  `elementary-number-theory/factorials`（`factorial-ℕ`）．
