# 外挿の一段：座標系の側（Liouville に渡すベクトル）

$t, h$ を固定し，座標系の整数ベクトル

$$
W = \sum_{a,b \le L} p(a,b)\, w(t,h,a,b)
$$

を作る（$w$ は `coordinate-term-auxiliary`）．次を示す．

- $\mathrm{ev}(W) = D_{t,h} \cdot F_t(h)$（`ev-vector-auxiliary`）．
- 成分が $\lvert p\rvert \le B$，$\lvert w_l\rvert \le A$ なら $\max_l \lvert W_l\rvert \le nBA$（`leq-sup-norm-vector-auxiliary`）．
- $t < T$，$h < H$ なら $\lvert w(t,h,a,b)_l\rvert \le A_0(L,T,H)$（`leq-coordinate-term-max-coefficient-auxiliary`）．
- $D_{t,h} \le c^{T_1 + 2LM}$（$t \le T_1$，$h \le M$）（`leq-denominator-auxiliary`）．
- $k \ge 1$ で $kz = 0$ なら $z = 0$（`is-zero-is-zero-mul-complex-ℕ`）．

```agda
module GelfondSchneider.Gelfond.Extrapolation.LowerBound where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.binary-transport
open import foundation.function-types

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.maximum-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.multiplication-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.sums-of-finite-sequences-of-natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.positive-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.nonzero-complex-numbers
open import complex-numbers.field-of-complex-numbers
open import complex-numbers.multiplicative-inverses-nonzero-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.CoordinateArithmetic
  using
    ( eq-zero-commutative-ring-ℂ₀
    ; ev-sum-vector-coordinate-system-ℂ
    ; ev-linear-combination-vector-coordinate-system-ℂ
    ; ev-coordinate-term-auxiliary)
open import GelfondSchneider.Sums.Inequalities
  using (leq-abs-sum-fin-sequence-ℤ ; leq-bound-sum-fin-sequence-ℕ)
open import GelfondSchneider.Transcendence.Complex.FiniteSequences
  using (fin-le-ℕ)
open import GelfondSchneider.Combinatorics.Vandermonde
  using (is-zero-is-zero-mul-invertible-Heyting-Field)
open import GelfondSchneider.Gelfond.Liouville.Norms
  using (leq-max-Fin-ℕ ; leq-bound-max-Fin-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
```

</details>

## ベクトル $W$ とその値

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  (L : ℕ) (p : coefficient-auxiliary L) (t h : ℕ)
  where

  vector-auxiliary : vector-coordinate-system-ℂ S
  vector-auxiliary l =
    sum-ℤ (succ-ℕ L)
      ( λ a →
        sum-ℤ (succ-ℕ L)
          ( λ b → mul-ℤ (p a b) (coordinate-term-auxiliary S L t h a b l)))

  abstract
    ev-vector-auxiliary :
      ev-coordinate-system-ℂ S vector-auxiliary ＝
      mul-ℂ
        ( complex-ℕ (denominator-auxiliary S L t h))
        ( auxiliary-value-ℂ L p α β γ t h)
    ev-vector-auxiliary =
      ( ev-sum-vector-coordinate-system-ℂ S (succ-ℕ L)
        ( λ a l →
          sum-ℤ (succ-ℕ L)
            ( λ b → mul-ℤ (p a b) (coordinate-term-auxiliary S L t h a b l)))) ∙
      ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
        ( succ-ℕ L)
        ( λ a →
          ( ev-linear-combination-vector-coordinate-system-ℂ S (succ-ℕ L)
            ( p a)
            ( coordinate-term-auxiliary S L t h a)) ∙
          ( htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
            ( succ-ℕ L)
            ( λ b →
              ( ap
                ( mul-ℂ (complex-ℤ (p a b)))
                ( ev-coordinate-term-auxiliary S L t h a b)) ∙
              ( left-swap-mul-Commutative-Ring commutative-ring-ℂ₀
                ( complex-ℤ (p a b))
                ( D)
                ( _)))) ∙
          ( inv
            ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
              ( commutative-ring-ℂ₀)
              ( succ-ℕ L)
              ( D)
              ( term-auxiliary-ℂ L p α β γ t h a))))) ∙
      ( inv
        ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
          ( commutative-ring-ℂ₀)
          ( succ-ℕ L)
          ( D)
          ( λ a → sum-ℂ₀ (succ-ℕ L) (term-auxiliary-ℂ L p α β γ t h a))))
      where
      D : ℂ lzero
      D = complex-ℕ (denominator-auxiliary S L t h)
```

## $W$ の成分の大きさ

$\lvert W_l\rvert \le \sum_a \sum_b \lvert p(a,b)\rvert\lvert w_l\rvert \le (L+1)(L+1)BA = nBA$．

```agda
  abstract
    leq-sup-norm-vector-auxiliary :
      (B A : ℕ) →
      ((a b : Fin (succ-ℕ L)) → abs-ℤ (p a b) ≤-ℕ B) →
      ( (a b : Fin (succ-ℕ L)) (l : Fin (dim-coordinate-system-ℂ S)) →
        abs-ℤ (coordinate-term-auxiliary S L t h a b l) ≤-ℕ A) →
      sup-norm-vector-coordinate-system-ℂ S vector-auxiliary ≤-ℕ
      (number-of-unknowns-auxiliary L *ℕ B) *ℕ A
    leq-sup-norm-vector-auxiliary B A HB HA =
      leq-bound-max-Fin-ℕ
        ( dim-coordinate-system-ℂ S)
        ( λ l → abs-ℤ (vector-auxiliary l))
        ( (number-of-unknowns-auxiliary L *ℕ B) *ℕ A)
        ( λ l →
          concatenate-leq-eq-ℕ
            ( abs-ℤ (vector-auxiliary l))
            ( transitive-leq-ℕ
              ( abs-ℤ (vector-auxiliary l))
              ( sum-fin-sequence-ℕ (succ-ℕ L) (λ a → abs-ℤ (f l a)))
              ( s *ℕ (s *ℕ (B *ℕ A)))
              ( leq-bound-sum-fin-sequence-ℕ s
                ( λ a → abs-ℤ (f l a))
                ( s *ℕ (B *ℕ A))
                ( λ a →
                  transitive-leq-ℕ
                    ( abs-ℤ (f l a))
                    ( sum-fin-sequence-ℕ s (λ b → abs-ℤ (g l a b)))
                    ( s *ℕ (B *ℕ A))
                    ( leq-bound-sum-fin-sequence-ℕ s
                      ( λ b → abs-ℤ (g l a b))
                      ( B *ℕ A)
                      ( λ b →
                        concatenate-eq-leq-ℕ
                          ( B *ℕ A)
                          ( multiplicative-abs-ℤ
                            ( p a b)
                            ( coordinate-term-auxiliary S L t h a b l))
                          ( preserves-leq-mul-ℕ
                            ( abs-ℤ (p a b))
                            ( B)
                            ( abs-ℤ (coordinate-term-auxiliary S L t h a b l))
                            ( A)
                            ( HB a b)
                            ( HA a b l))))
                    ( leq-abs-sum-fin-sequence-ℤ s (g l a))))
              ( leq-abs-sum-fin-sequence-ℤ s (f l)))
            ( E))
      where
      s : ℕ
      s = succ-ℕ L
      g : Fin (dim-coordinate-system-ℂ S) → Fin s → Fin s → ℤ
      g l a b = mul-ℤ (p a b) (coordinate-term-auxiliary S L t h a b l)
      f : Fin (dim-coordinate-system-ℂ S) → Fin s → ℤ
      f l a = sum-ℤ s (g l a)
      E :
        s *ℕ (s *ℕ (B *ℕ A)) ＝ (number-of-unknowns-auxiliary L *ℕ B) *ℕ A
      E =
        ( inv (associative-mul-ℕ s s (B *ℕ A))) ∙
        ( inv (associative-mul-ℕ (s *ℕ s) B A)) ∙
        ( ap
          ( λ m → (m *ℕ s *ℕ B) *ℕ A)
          ( inv (left-unit-law-mul-ℕ s)))
```

## 成分は $A_0$ 以下

```agda
module _
  {α β γ : ℂ lzero} (S : coordinate-system-ℂ 3 (triple-ℂ α β γ))
  (L : ℕ)
  where

  abstract
    leq-coordinate-term-max-coefficient-auxiliary-Fin :
      (T H : ℕ) (i : Fin T) (j : Fin H) (a b : Fin (succ-ℕ L))
      (l : Fin (dim-coordinate-system-ℂ S)) →
      abs-ℤ
        ( coordinate-term-auxiliary S L (nat-Fin T i) (nat-Fin H j) a b l) ≤-ℕ
      max-coefficient-auxiliary S L T H
    leq-coordinate-term-max-coefficient-auxiliary-Fin T H i j a b l =
      transitive-leq-ℕ
        ( abs-ℤ (w a b l))
        ( sup-norm-vector-coordinate-system-ℂ S (w a b))
        ( max-coefficient-auxiliary S L T H)
        ( transitive-leq-ℕ
          ( sup-norm-vector-coordinate-system-ℂ S (w a b))
          ( max-Fin-ℕ (succ-ℕ L)
            ( λ b' → sup-norm-vector-coordinate-system-ℂ S (w a b')))
          ( max-coefficient-auxiliary S L T H)
          ( transitive-leq-ℕ
            ( max-Fin-ℕ (succ-ℕ L)
              ( λ b' → sup-norm-vector-coordinate-system-ℂ S (w a b')))
            ( m-h j)
            ( max-coefficient-auxiliary S L T H)
            ( transitive-leq-ℕ
              ( m-h j)
              ( m-t i)
              ( max-coefficient-auxiliary S L T H)
              ( leq-max-Fin-ℕ T m-t i)
              ( leq-max-Fin-ℕ H m-h j))
            ( leq-max-Fin-ℕ (succ-ℕ L)
              ( λ a' →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b' → sup-norm-vector-coordinate-system-ℂ S (w a' b')))
              ( a)))
          ( leq-max-Fin-ℕ (succ-ℕ L)
            ( λ b' → sup-norm-vector-coordinate-system-ℂ S (w a b'))
            ( b)))
        ( leq-max-Fin-ℕ (dim-coordinate-system-ℂ S)
          ( λ l' → abs-ℤ (w a b l'))
          ( l))
      where
      w :
        Fin (succ-ℕ L) → Fin (succ-ℕ L) → vector-coordinate-system-ℂ S
      w =
        coordinate-term-auxiliary S L (nat-Fin T i) (nat-Fin H j)
      m-t : Fin T → ℕ
      m-t i' =
        max-Fin-ℕ H
          ( λ j' →
            max-Fin-ℕ (succ-ℕ L)
              ( λ a' →
                max-Fin-ℕ (succ-ℕ L)
                  ( λ b' →
                    sup-norm-vector-coordinate-system-ℂ S
                      ( coordinate-term-auxiliary S L
                        ( nat-Fin T i')
                        ( nat-Fin H j')
                        ( a')
                        ( b')))))
      m-h : Fin H → ℕ
      m-h j' =
        max-Fin-ℕ (succ-ℕ L)
          ( λ a' →
            max-Fin-ℕ (succ-ℕ L)
              ( λ b' →
                sup-norm-vector-coordinate-system-ℂ S
                  ( coordinate-term-auxiliary S L
                    ( nat-Fin T i)
                    ( nat-Fin H j')
                    ( a')
                    ( b'))))

    leq-coordinate-term-max-coefficient-auxiliary :
      (T H t h : ℕ) → le-ℕ t T → le-ℕ h H → (a b : Fin (succ-ℕ L))
      (l : Fin (dim-coordinate-system-ℂ S)) →
      abs-ℤ (coordinate-term-auxiliary S L t h a b l) ≤-ℕ
      max-coefficient-auxiliary S L T H
    leq-coordinate-term-max-coefficient-auxiliary T H t h Ht Hh a b l =
      binary-tr
        ( λ t' h' →
          abs-ℤ (coordinate-term-auxiliary S L t' h' a b l) ≤-ℕ
          max-coefficient-auxiliary S L T H)
        ( pr2 (fin-le-ℕ T t Ht))
        ( pr2 (fin-le-ℕ H h Hh))
        ( leq-coordinate-term-max-coefficient-auxiliary-Fin T H
          ( pr1 (fin-le-ℕ T t Ht))
          ( pr1 (fin-le-ℕ H h Hh))
          ( a)
          ( b)
          ( l))
```

## 分母 $D_{t,h}$ の上界

$c = \max_i c_i \ge 1$ として，$c_\beta^{t}(c_\alpha c_\gamma)^{Lh} \le c^{T_1}\,(c^2)^{Lh} = c^{T_1} c^{Lh + Lh} \le c^{T_1 + 2LM}$．

```agda
  abstract
    leq-denominator-auxiliary :
      (t h T₁ M : ℕ) → t ≤-ℕ T₁ → h ≤-ℕ M →
      denominator-auxiliary S L t h ≤-ℕ
      exp-ℕ
        ( max-denominator-coordinate-system-ℂ S)
        ( T₁ +ℕ 2 *ℕ (L *ℕ M))
    leq-denominator-auxiliary t h T₁ M Ht Hh =
      concatenate-leq-eq-ℕ
        ( denominator-auxiliary S L t h)
        ( preserves-leq-mul-ℕ
          ( exp-ℕ cβ t)
          ( exp-ℕ c T₁)
          ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
          ( exp-ℕ c (2 *ℕ (L *ℕ M)))
          ( transitive-leq-ℕ
            ( exp-ℕ cβ t)
            ( exp-ℕ c t)
            ( exp-ℕ c T₁)
            ( preserves-leq-exponent-exp-ℕ c H1 t T₁ Ht)
            ( preserves-leq-base-exp-ℕ t cβ c (Hc index-β-Fin-3)))
          ( transitive-leq-ℕ
            ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
            ( exp-ℕ c (L *ℕ h +ℕ L *ℕ h))
            ( exp-ℕ c (2 *ℕ (L *ℕ M)))
            ( preserves-leq-exponent-exp-ℕ c H1
              ( L *ℕ h +ℕ L *ℕ h)
              ( 2 *ℕ (L *ℕ M))
              ( concatenate-leq-eq-ℕ
                ( L *ℕ h +ℕ L *ℕ h)
                ( preserves-leq-add-ℕ
                  { L *ℕ h} {L *ℕ M} {L *ℕ h} {L *ℕ M} HLh HLh)
                ( inv (left-two-law-mul-ℕ (L *ℕ M)))))
            ( concatenate-leq-eq-ℕ
              ( exp-ℕ (cα *ℕ cγ) (L *ℕ h))
              ( preserves-leq-base-exp-ℕ (L *ℕ h) (cα *ℕ cγ) (c *ℕ c)
                ( preserves-leq-mul-ℕ cα c cγ c
                  ( Hc index-α-Fin-3)
                  ( Hc index-γ-Fin-3)))
              ( ( right-distributive-exp-mul-ℕ c c (L *ℕ h)) ∙
                ( inv (left-distributive-exp-add-ℕ c (L *ℕ h) (L *ℕ h)))))))
        ( inv (left-distributive-exp-add-ℕ c T₁ (2 *ℕ (L *ℕ M))))
      where
      c cα cβ cγ : ℕ
      c = max-denominator-coordinate-system-ℂ S
      cα = denominator-α-coordinate-system-ℂ S
      cβ = denominator-β-coordinate-system-ℂ S
      cγ = denominator-γ-coordinate-system-ℂ S
      Hc : (i : Fin 3) → denominator-coordinate-system-ℂ S i ≤-ℕ c
      Hc = leq-max-Fin-ℕ 3 (denominator-coordinate-system-ℂ S)
      H1 : 1 ≤-ℕ c
      H1 =
        transitive-leq-ℕ 1 cα c
          ( Hc index-α-Fin-3)
          ( is-positive-denominator-coordinate-system-ℂ S index-α-Fin-3)
      HLh : L *ℕ h ≤-ℕ L *ℕ M
      HLh = preserves-leq-mul-ℕ L L h M (refl-leq-ℕ L) Hh

    leq-one-denominator-auxiliary :
      (t h : ℕ) → 1 ≤-ℕ denominator-auxiliary S L t h
    leq-one-denominator-auxiliary t h =
      preserves-leq-mul-ℕ 1 (exp-ℕ cβ t) 1 (exp-ℕ (cα *ℕ cγ) (L *ℕ h))
        ( preserves-leq-exponent-exp-ℕ cβ
          ( is-positive-denominator-coordinate-system-ℂ S index-β-Fin-3)
          ( 0)
          ( t)
          ( leq-zero-ℕ t))
        ( preserves-leq-exponent-exp-ℕ (cα *ℕ cγ)
          ( preserves-leq-mul-ℕ 1 cα 1 cγ
            ( is-positive-denominator-coordinate-system-ℂ S index-α-Fin-3)
            ( is-positive-denominator-coordinate-system-ℂ S index-γ-Fin-3))
          ( 0)
          ( L *ℕ h)
          ( leq-zero-ℕ (L *ℕ h)))
      where
      cα cβ cγ : ℕ
      cα = denominator-α-coordinate-system-ℂ S
      cβ = denominator-β-coordinate-system-ℂ S
      cγ = denominator-γ-coordinate-system-ℂ S
```

## 正の自然数を掛けて $0$ なら $0$

```agda
abstract
  is-zero-is-zero-mul-complex-ℕ :
    (k : ℕ) → 1 ≤-ℕ k → (z : ℂ lzero) →
    mul-ℂ (complex-ℕ k) z ＝ zero-ℂ → z ＝ zero-ℂ
  is-zero-is-zero-mul-complex-ℕ k H z q =
    ( is-zero-is-zero-mul-invertible-Heyting-Field
      ( heyting-field-ℂ lzero)
      ( z)
      ( complex-ℕ k)
      ( is-invertible-is-nonzero-ℂ
        ( complex-ℕ k)
        ( is-nonzero-is-positive-magnitude-ℂ
          ( complex-ℕ k)
          ( tr
            ( is-positive-ℝ)
            ( inv (magnitude-complex-ℕ k))
            ( is-positive-real-is-nonzero-ℕ (is-nonzero-leq-one-ℕ k H)))))
      ( commutative-mul-ℂ z (complex-ℕ k) ∙ q ∙
        inv eq-zero-commutative-ring-ℂ₀)) ∙
    ( eq-zero-commutative-ring-ℂ₀)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（`Gelfond/Definitions` の `extrapolation-inequality` の説明
  「$D_{\max}$」「$(c_0(nBA+1))^{c_0}$」の項にある議論を，そのまま書いた）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`（`left-distributive-exp-add-ℕ`，`right-distributive-exp-mul-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-mul-ℕ`，`concatenate-leq-eq-ℕ`），
  `complex-numbers/multiplicative-inverses-nonzero-complex-numbers`（`is-invertible-is-nonzero-ℂ`）．
- このプロジェクトの `Gelfond/CoordinateArithmetic`（`ev-coordinate-term-auxiliary` など），
  `Sums/Inequalities`，`Gelfond/Liouville/Norms`（`leq-max-Fin-ℕ`），
  `Combinatorics/Vandermonde`（`is-zero-is-zero-mul-invertible-Heyting-Field`）．
