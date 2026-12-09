# 整数係数多項式の等号の決定可能性

整数係数の多変数多項式（`GelfondSchneider.Polynomials.Multivariate`）の等号が決定可能であることを示す．
代数的独立 $\Leftrightarrow$ $\neg$ 従属の証明（`GelfondSchneider.Transcendence.Basic`）に使う．

方針：一般に，可換環 $R$ の等号が決定可能なら，$R[x]$ の等号も決定可能である
（`has-decidable-equality-polynomial-Commutative-Ring`）．
$\mathbb{Z}$ の等号は決定可能なので，$n$ についての帰納法で $\mathbb{Z}[x_1, \ldots, x_n]$ の等号も決定可能になる．

$R[x]$ の場合の証明：

- 多項式 $p, q$ の次数の上界 $N, M$ は命題切り捨て（∃）の中にあるが，
  `is-decidable (p ＝ q)` は命題なので（多項式の型は集合），切り捨てを外してよい．
- $K = N + M$ とおくと，$K \le n$ なら $p_n = 0 = q_n$．
  よって「$K$ 以上のすべての $n$ で $p_n = q_n$」が成り立ち，`is-decidable-Π-ℕ` により
  「すべての $n$ で $p_n = q_n$」が決定可能になる（実際には $n < K$ の有限個を調べる）．
- 係数がすべて等しければ $p = q$（`eq-polynomial-Commutative-Ring` と函数外延性）．
  逆に $p = q$ なら係数はすべて等しい．

```agda
module GelfondSchneider.Polynomials.DecidableEquality where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.coproduct-types
open import foundation.decidable-types
open import foundation.decidable-equality
open import foundation.decidable-propositions
open import foundation.dependent-products-propositions
open import foundation.function-extensionality
open import foundation.propositional-truncations
open import foundation.sets

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.decidable-types
open import elementary-number-theory.equality-integers
open import elementary-number-theory.ring-of-integers

open import commutative-algebra.commutative-rings
open import commutative-algebra.formal-power-series-commutative-semirings
open import commutative-algebra.polynomials-commutative-rings

open import GelfondSchneider.Polynomials.Multivariate
```

</details>

## 一般の補題：$R$ の等号が決定可能なら $R[x]$ の等号も決定可能

```agda
module _
  {l : Level} (R : Commutative-Ring l)
  (dR : has-decidable-equality (type-Commutative-Ring R))
  where

  is-decidable-htpy-coefficient-polynomial-Commutative-Ring :
    (p q : polynomial-Commutative-Ring R) →
    is-decidable
      ( (n : ℕ) →
        coefficient-polynomial-Commutative-Ring R p n ＝
        coefficient-polynomial-Commutative-Ring R q n)
  is-decidable-htpy-coefficient-polynomial-Commutative-Ring p q =
    apply-twice-universal-property-trunc-Prop
      ( is-polynomial-formal-power-series-polynomial-Commutative-Ring R p)
      ( is-polynomial-formal-power-series-polynomial-Commutative-Ring R q)
      ( is-decidable-Prop (Π-Prop ℕ (λ n → Id-Prop (set-Commutative-Ring R) _ _)))
      ( λ (N , HN) (M , HM) →
        is-decidable-Π-ℕ
          ( λ n →
            coefficient-polynomial-Commutative-Ring R p n ＝
            coefficient-polynomial-Commutative-Ring R q n)
          ( λ n → dR _ _)
          ( N +ℕ M)
          ( inl
            ( λ n K≤n →
              ( HN n
                ( transitive-leq-ℕ N (N +ℕ M) n K≤n (leq-add-ℕ N M))) ∙
              ( inv
                ( HM n
                  ( transitive-leq-ℕ M (N +ℕ M) n K≤n (leq-add-ℕ' M N)))))))

  has-decidable-equality-polynomial-Commutative-Ring :
    has-decidable-equality (polynomial-Commutative-Ring R)
  has-decidable-equality-polynomial-Commutative-Ring p q
    with is-decidable-htpy-coefficient-polynomial-Commutative-Ring p q
  ... | inl H =
    inl
      ( eq-polynomial-Commutative-Ring R
        ( ap formal-power-series-coefficients-Commutative-Semiring (eq-htpy H)))
  ... | inr nH =
    inr
      ( λ e →
        nH (λ n → ap (λ r → coefficient-polynomial-Commutative-Ring R r n) e))
```

## 整数係数の多変数多項式

```agda
has-decidable-equality-integer-polynomial :
  (n : ℕ) → has-decidable-equality (integer-polynomial n)
has-decidable-equality-integer-polynomial zero-ℕ = has-decidable-equality-ℤ
has-decidable-equality-integer-polynomial (succ-ℕ n) =
  has-decidable-equality-polynomial-Commutative-Ring
    ( integer-polynomial-Commutative-Ring n)
    ( has-decidable-equality-integer-polynomial n)
```

## 参考文献

- agda-unimath, *Polynomials in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-semirings.html
  （ソース `commutative-algebra/polynomials-commutative-semirings.lagda.md`）
  — 多項式を「次数の上界が存在する（∃）形式的冪級数」とする定義（`is-degree-bound-prop-formal-power-series-Commutative-Semiring`，
  `polynomial-Commutative-Semiring`）と，`eq-polynomial-Commutative-Semiring`．
  `is-decidable-htpy-coefficient-polynomial-Commutative-Ring` で次数の上界を使う部分に対応．
- agda-unimath, *Polynomials in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.polynomials-commutative-rings.html
  — `coefficient-polynomial-Commutative-Ring`，`eq-polynomial-Commutative-Ring`．
  `has-decidable-equality-polynomial-Commutative-Ring` に使用．
- agda-unimath, *Formal power series in commutative semirings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.formal-power-series-commutative-semirings.html
  — 形式的冪級数が係数の列を包むレコードであること
  （`formal-power-series-coefficients-Commutative-Semiring`）．係数の列の等式から多項式の等式を作る部分に使用．
- agda-unimath, *Decidable types in elementary number theory*,
  https://unimath.github.io/agda-unimath/elementary-number-theory.decidable-types.html
  — `is-decidable-Π-ℕ`（ある $m$ 以上で成り立つことが決定できれば，ℕ 全体での ∀ も決定可能）．
- 証明の組み立て（次数の上界の和 $N + M$ より下の有限個の係数を比べる）は自前の構成で，特定の文献には依っていない．
