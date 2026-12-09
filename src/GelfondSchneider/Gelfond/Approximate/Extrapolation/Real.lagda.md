# 外挿の一段（段階 B）：実数の不等式の組み立て

`approximate-extrapolation-step`（`Gelfond.Approximate.Extrapolation`）の手順 3–6 の実数の部分を，数を抽象した形で示す．
実数は $y = \lvert F_{t_1}(h_1)\rvert$，$e = \lvert\mathrm{ev}\,W\rvert$，$\eta$ の三つだけで，
ほかは自然数（`real-ℕ` で埋め込む）．割り算を避け，正の自然数を掛けて比べてから約す．

| 名前 | 内容 |
|---|---|
| `reflects-leq-left-mul-real-ℕ` | $k \ge 1$，$kx \le ky \Rightarrow x \le y$ |
| `leq-one-leq-one-power-ℝ` | $x \ge 0$，$d \ge 1$，$x^d \le 1 \Rightarrow x \le 1$ |
| `leq-coefficient-real-ℕ` | $k \le m$，$m\eta \le 1$，$\eta \ge 0 \Rightarrow k\eta \le 1$ |
| `leq-two-liouville-extrapolation-ℝ` | $y Q \le 2Z$，$(D\ell^\ast)Z \le \mathrm{left} < Q \Rightarrow D\ell^\ast y \le 2$ |
| `leq-approximate-extrapolation-ℝ` | 手順 3–6 をまとめたもの：$\Delta y \le 1$ |

```agda
module GelfondSchneider.Gelfond.Approximate.Extrapolation.Real where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers

open import order-theory.large-posets

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.positive-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers
open import real-numbers.multiplication-positive-real-numbers

open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using (eq-mul-real-ℕ ; eq-power-real-ℕ)
open import GelfondSchneider.Gelfond.Parameters.Inequalities
  using (left-swap-mul-ℕ)
```

</details>

## 自然数を掛ける

```agda
abstract
  reflects-leq-left-mul-real-ℕ :
    (k : ℕ) → leq-ℕ 1 k → (x y : ℝ lzero) →
    leq-ℝ (real-ℕ k *ℝ x) (real-ℕ k *ℝ y) → leq-ℝ x y
  reflects-leq-left-mul-real-ℕ k H =
    reflects-leq-left-mul-ℝ⁺ (positive-real-ℕ⁺ (k , is-nonzero-leq-one-ℕ k H))

  preserves-leq-left-mul-real-ℕ :
    (k : ℕ) {x y : ℝ lzero} → leq-ℝ x y →
    leq-ℝ (real-ℕ k *ℝ x) (real-ℕ k *ℝ y)
  preserves-leq-left-mul-real-ℕ k =
    preserves-leq-left-mul-ℝ⁰⁺ (nonnegative-real-ℕ k)

  preserves-leq-coefficient-real-ℕ :
    (a b : ℕ) (x : ℝ lzero) → is-nonnegative-ℝ x → leq-ℕ a b →
    leq-ℝ (real-ℕ a *ℝ x) (real-ℕ b *ℝ x)
  preserves-leq-coefficient-real-ℕ a b x Hx H =
    preserves-leq-right-mul-ℝ⁰⁺ (x , Hx) (preserves-leq-real-ℕ H)

  associative-mul-real-ℕ :
    (a b : ℕ) (x : ℝ lzero) →
    real-ℕ (a *ℕ b) *ℝ x ＝ real-ℕ a *ℝ (real-ℕ b *ℝ x)
  associative-mul-real-ℕ a b x =
    ap (_*ℝ x) (inv (eq-mul-real-ℕ a b)) ∙ associative-mul-ℝ _ _ x

  is-nonnegative-mul-real-ℕ :
    (k : ℕ) (x : ℝ lzero) → is-nonnegative-ℝ x →
    is-nonnegative-ℝ (real-ℕ k *ℝ x)
  is-nonnegative-mul-real-ℕ k x Hx =
    is-nonnegative-real-ℝ⁰⁺ (nonnegative-real-ℕ k *ℝ⁰⁺ (x , Hx))

  leq-coefficient-real-ℕ :
    (k m : ℕ) (η : ℝ lzero) → is-nonnegative-ℝ η → leq-ℕ k m →
    leq-ℝ (real-ℕ m *ℝ η) one-ℝ → leq-ℝ (real-ℕ k *ℝ η) one-ℝ
  leq-coefficient-real-ℕ k m η Hη H K =
    transitive-leq-ℝ
      ( real-ℕ k *ℝ η)
      ( real-ℕ m *ℝ η)
      ( one-ℝ)
      ( K)
      ( preserves-leq-coefficient-real-ℕ k m η Hη H)
```

## $x^d \le 1$ なら $x \le 1$

$1 < x$ とすると $x^{d-1} \ge 1$ なので $x^d = x^{d-1}x \ge x > 1$．

```agda
abstract
  leq-one-leq-one-power-ℝ :
    (d : ℕ) → leq-ℕ 1 d → (x : ℝ lzero) → is-nonnegative-ℝ x →
    leq-ℝ (power-ℝ d x) one-ℝ → leq-ℝ x one-ℝ
  leq-one-leq-one-power-ℝ (succ-ℕ d) H x Hx K =
    leq-not-le-ℝ one-ℝ x
      ( λ 1<x →
        not-leq-le-ℝ one-ℝ (power-ℝ (succ-ℕ d) x)
          ( concatenate-le-leq-ℝ one-ℝ x (power-ℝ (succ-ℕ d) x)
            ( 1<x)
            ( leq-power (leq-le-ℝ 1<x)))
          ( K))
    where
    leq-power : leq-ℝ one-ℝ x → leq-ℝ x (power-ℝ (succ-ℕ d) x)
    leq-power 1≤x =
      let
        open inequality-reasoning-Large-Poset ℝ-Large-Poset
      in
        chain-of-inequalities
        x
        ≤ one-ℝ *ℝ x
          by leq-eq-ℝ (inv (left-unit-law-mul-ℝ x))
        ≤ power-ℝ d x *ℝ x
          by
            preserves-leq-right-mul-ℝ⁰⁺ (x , Hx)
              ( transitive-leq-ℝ
                ( one-ℝ)
                ( power-ℝ d one-ℝ)
                ( power-ℝ d x)
                ( preserves-leq-power-real-ℝ⁰⁺ d one-ℝ⁰⁺ (x , Hx) 1≤x)
                ( leq-eq-ℝ (inv (power-one-ℝ d))))
        ≤ power-ℝ (succ-ℕ d) x
          by leq-eq-ℝ (inv (power-succ-ℝ d x))
```

## 手順 3：$D\ell^\ast y \le 2$

$yQ \le 2Z$，$(D\ell^\ast)Z \le \mathrm{left} < Q$ なら，
$Q\cdot(D\ell^\ast y) = D\ell^\ast(yQ) \le 2(D\ell^\ast)Z \le 2Q$ で，$Q \ge 1$ で約す．

```agda
abstract
  leq-two-liouville-extrapolation-ℝ :
    (y : ℝ lzero) (Q Z D ℓ* left : ℕ) →
    leq-ℝ (y *ℝ real-ℕ Q) (real-ℕ (2 *ℕ Z)) →
    leq-ℕ ((D *ℕ ℓ*) *ℕ Z) left → le-ℕ left Q →
    leq-ℝ (real-ℕ (D *ℕ ℓ*) *ℝ y) (real-ℕ 2)
  leq-two-liouville-extrapolation-ℝ y Q Z D ℓ* left H K K' =
    reflects-leq-left-mul-real-ℕ Q
      ( leq-succ-le-ℕ 0 Q
        ( concatenate-leq-le-ℕ {0} {left} {Q} (leq-zero-ℕ left) K'))
      ( _)
      ( _)
      ( chain-of-inequalities
        real-ℕ Q *ℝ (real-ℕ (D *ℕ ℓ*) *ℝ y)
        ≤ real-ℕ (D *ℕ ℓ*) *ℝ (y *ℝ real-ℕ Q)
          by
            leq-eq-ℝ
              ( ( left-swap-mul-ℝ (real-ℕ Q) (real-ℕ (D *ℕ ℓ*)) y) ∙
                ( ap (real-ℕ (D *ℕ ℓ*) *ℝ_) (commutative-mul-ℝ (real-ℕ Q) y)))
        ≤ real-ℕ (D *ℕ ℓ*) *ℝ real-ℕ (2 *ℕ Z)
          by preserves-leq-left-mul-real-ℕ (D *ℕ ℓ*) H
        ≤ real-ℕ Q *ℝ real-ℕ 2
          by
            binary-leq
              ( eq-mul-real-ℕ (D *ℕ ℓ*) (2 *ℕ Z))
              ( eq-mul-real-ℕ Q 2)
              ( concatenate-eq-leq-ℕ
                ( Q *ℕ 2)
                ( left-swap-mul-ℕ (D *ℕ ℓ*) 2 Z)
                ( concatenate-leq-eq-ℕ
                  ( 2 *ℕ ((D *ℕ ℓ*) *ℕ Z))
                  ( preserves-leq-right-mul-ℕ 2 ((D *ℕ ℓ*) *ℕ Z) Q
                    ( transitive-leq-ℕ ((D *ℕ ℓ*) *ℕ Z) left Q
                      ( leq-le-ℕ left Q K')
                      ( K)))
                  ( commutative-mul-ℕ 2 Q))))
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset
    binary-leq :
      {a b : ℕ} {x y : ℝ lzero} → x ＝ real-ℕ a → y ＝ real-ℕ b → leq-ℕ a b →
      leq-ℝ x y
    binary-leq refl refl H' = preserves-leq-real-ℕ H'
```

## 手順 3–6 のまとめ

記号：$E = nB\,\mathrm{Err}$，$\ell = \ell'$（近似 Liouville の上界），$\ell^\ast \ge 27\ell$．

1. $D\ell^\ast y \le 2$ と $27\ell \le \ell^\ast$ から $8D\ell y \le 3$（$27$ を掛けて比べる）．
2. $e \le E\eta + Dy$ と（c3）$8E\ell\eta \le 1$ から $4\cdot 2e\ell \le 8\ell(E\eta + Dy) \le 1 + 3$，よって $2e\ell \le 1$．
3. 近似 Liouville で $e^d \le \ell\eta$．（c2）から $(2\Delta e)^d = (2\Delta)^d e^d \le \ell(2\Delta)^d\eta \le 1$，$d \ge 1$ で $2\Delta e \le 1$．
4. $Dy \le e + E\eta$，$D \ge 1$，（c5）$2\Delta E\eta \le 1$ から $2\Delta y \le 2\Delta Dy \le 2\Delta e + 2\Delta E\eta \le 2$．

```agda
abstract
  leq-eight-liouville-extrapolation-ℝ :
    (y : ℝ lzero) → is-nonnegative-ℝ y → (D ℓ ℓ* : ℕ) →
    leq-ℕ (27 *ℕ ℓ) ℓ* →
    leq-ℝ (real-ℕ (D *ℕ ℓ*) *ℝ y) (real-ℕ 2) →
    leq-ℝ (real-ℕ (8 *ℕ (D *ℕ ℓ)) *ℝ y) (real-ℕ 3)
  leq-eight-liouville-extrapolation-ℝ y Hy D ℓ ℓ* H K =
    reflects-leq-left-mul-real-ℕ 27 star _ _
      ( chain-of-inequalities
        real-ℕ 27 *ℝ (real-ℕ (8 *ℕ (D *ℕ ℓ)) *ℝ y)
        ≤ real-ℕ (27 *ℕ (8 *ℕ (D *ℕ ℓ))) *ℝ y
          by leq-eq-ℝ (inv (associative-mul-real-ℕ 27 (8 *ℕ (D *ℕ ℓ)) y))
        ≤ real-ℕ (8 *ℕ (D *ℕ ℓ*)) *ℝ y
          by
            preserves-leq-coefficient-real-ℕ _ _ y Hy
              ( concatenate-eq-leq-ℕ
                ( 8 *ℕ (D *ℕ ℓ*))
                ( ( left-swap-mul-ℕ 27 8 (D *ℕ ℓ)) ∙
                  ( ap (8 *ℕ_) (left-swap-mul-ℕ 27 D ℓ)))
                ( preserves-leq-right-mul-ℕ 8 (D *ℕ (27 *ℕ ℓ)) (D *ℕ ℓ*)
                  ( preserves-leq-right-mul-ℕ D (27 *ℕ ℓ) ℓ* H)))
        ≤ real-ℕ 8 *ℝ (real-ℕ (D *ℕ ℓ*) *ℝ y)
          by leq-eq-ℝ (associative-mul-real-ℕ 8 (D *ℕ ℓ*) y)
        ≤ real-ℕ 8 *ℝ real-ℕ 2
          by preserves-leq-left-mul-real-ℕ 8 K
        ≤ real-ℕ 27 *ℝ real-ℕ 3
          by
            transitive-leq-ℝ
              ( real-ℕ 8 *ℝ real-ℕ 2)
              ( real-ℕ 81)
              ( real-ℕ 27 *ℝ real-ℕ 3)
              ( leq-eq-ℝ (inv (eq-mul-real-ℕ 27 3)))
              ( transitive-leq-ℝ
                ( real-ℕ 8 *ℝ real-ℕ 2)
                ( real-ℕ 16)
                ( real-ℕ 81)
                ( preserves-leq-real-ℕ {16} {81} star)
                ( leq-eq-ℝ (eq-mul-real-ℕ 8 2))))
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset

  leq-liouville-hypothesis-extrapolation-ℝ :
    (y e η : ℝ lzero) → is-nonnegative-ℝ y → is-nonnegative-ℝ η →
    (D ℓ E : ℕ) →
    leq-ℝ (real-ℕ (8 *ℕ (D *ℕ ℓ)) *ℝ y) (real-ℕ 3) →
    leq-ℝ e (real-ℕ E *ℝ η +ℝ real-ℕ D *ℝ y) →
    leq-ℝ (real-ℕ (8 *ℕ (E *ℕ ℓ)) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ 2 *ℝ (e *ℝ real-ℕ ℓ)) one-ℝ
  leq-liouville-hypothesis-extrapolation-ℝ y e η Hy Hη D ℓ E H He K =
    reflects-leq-left-mul-real-ℕ 4 star _ _
      ( chain-of-inequalities
        real-ℕ 4 *ℝ (real-ℕ 2 *ℝ (e *ℝ real-ℕ ℓ))
        ≤ real-ℕ (8 *ℕ ℓ) *ℝ e
          by
            leq-eq-ℝ
              ( ( inv (associative-mul-real-ℕ 4 2 (e *ℝ real-ℕ ℓ))) ∙
                ( ap (real-ℕ 8 *ℝ_) (commutative-mul-ℝ e (real-ℕ ℓ))) ∙
                ( inv (associative-mul-real-ℕ 8 ℓ e)))
        ≤ real-ℕ (8 *ℕ ℓ) *ℝ (real-ℕ E *ℝ η +ℝ real-ℕ D *ℝ y)
          by preserves-leq-left-mul-real-ℕ (8 *ℕ ℓ) He
        ≤ real-ℕ (8 *ℕ (E *ℕ ℓ)) *ℝ η +ℝ real-ℕ (8 *ℕ (D *ℕ ℓ)) *ℝ y
          by
            leq-eq-ℝ
              ( ( left-distributive-mul-add-ℝ (real-ℕ (8 *ℕ ℓ)) _ _) ∙
                ( ap-add-ℝ (swap E η) (swap D y)))
        ≤ one-ℝ +ℝ real-ℕ 3
          by preserves-leq-add-ℝ K H
        ≤ real-ℕ 4 *ℝ one-ℝ
          by
            leq-eq-ℝ
              ( ( add-real-ℕ 1 3) ∙
                ( inv (right-unit-law-mul-ℝ (real-ℕ 4)))))
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset
    swap :
      (a : ℕ) (x : ℝ lzero) →
      real-ℕ (8 *ℕ ℓ) *ℝ (real-ℕ a *ℝ x) ＝ real-ℕ (8 *ℕ (a *ℕ ℓ)) *ℝ x
    swap a x =
      ( inv (associative-mul-real-ℕ (8 *ℕ ℓ) a x)) ∙
      ( ap
        ( λ m → real-ℕ m *ℝ x)
        ( ( associative-mul-ℕ 8 ℓ a) ∙
          ( ap (8 *ℕ_) (commutative-mul-ℕ ℓ a))))

  leq-snap-extrapolation-ℝ :
    (e η : ℝ lzero) → is-nonnegative-ℝ e → (ℓ Δ d : ℕ) → leq-ℕ 1 d →
    leq-ℝ (power-ℝ d e) (real-ℕ ℓ *ℝ η) →
    leq-ℝ (real-ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ (2 *ℕ Δ) *ℝ e) one-ℝ
  leq-snap-extrapolation-ℝ e η He ℓ Δ d Hd H K =
    leq-one-leq-one-power-ℝ d Hd
      ( real-ℕ (2 *ℕ Δ) *ℝ e)
      ( is-nonnegative-mul-real-ℕ (2 *ℕ Δ) e He)
      ( chain-of-inequalities
        power-ℝ d (real-ℕ (2 *ℕ Δ) *ℝ e)
        ≤ real-ℕ (exp-ℕ (2 *ℕ Δ) d) *ℝ power-ℝ d e
          by
            leq-eq-ℝ
              ( ( distributive-power-mul-ℝ d) ∙
                ( ap (_*ℝ power-ℝ d e) (eq-power-real-ℕ d (2 *ℕ Δ))))
        ≤ real-ℕ (exp-ℕ (2 *ℕ Δ) d) *ℝ (real-ℕ ℓ *ℝ η)
          by preserves-leq-left-mul-real-ℕ (exp-ℕ (2 *ℕ Δ) d) H
        ≤ real-ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d) *ℝ η
          by
            leq-eq-ℝ
              ( ( inv (associative-mul-real-ℕ (exp-ℕ (2 *ℕ Δ) d) ℓ η)) ∙
                ( ap
                  ( λ m → real-ℕ m *ℝ η)
                  ( commutative-mul-ℕ (exp-ℕ (2 *ℕ Δ) d) ℓ)))
        ≤ one-ℝ
          by K)
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset

  leq-final-extrapolation-ℝ :
    (y e η : ℝ lzero) → is-nonnegative-ℝ y →
    (D Δ E : ℕ) → leq-ℕ 1 D →
    leq-ℝ (real-ℕ D *ℝ y) (e +ℝ real-ℕ E *ℝ η) →
    leq-ℝ (real-ℕ (2 *ℕ Δ) *ℝ e) one-ℝ →
    leq-ℝ (real-ℕ (2 *ℕ (Δ *ℕ E)) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ Δ *ℝ y) one-ℝ
  leq-final-extrapolation-ℝ y e η Hy D Δ E HD H K K' =
    reflects-leq-left-mul-real-ℕ 2 star _ _
      ( chain-of-inequalities
        real-ℕ 2 *ℝ (real-ℕ Δ *ℝ y)
        ≤ real-ℕ (2 *ℕ Δ) *ℝ (real-ℕ 1 *ℝ y)
          by
            leq-eq-ℝ
              ( ( inv (associative-mul-real-ℕ 2 Δ y)) ∙
                ( ap (real-ℕ (2 *ℕ Δ) *ℝ_) (inv (left-unit-law-mul-ℝ y))))
        ≤ real-ℕ (2 *ℕ Δ) *ℝ (real-ℕ D *ℝ y)
          by
            preserves-leq-left-mul-real-ℕ (2 *ℕ Δ)
              ( preserves-leq-coefficient-real-ℕ 1 D y Hy HD)
        ≤ real-ℕ (2 *ℕ Δ) *ℝ (e +ℝ real-ℕ E *ℝ η)
          by preserves-leq-left-mul-real-ℕ (2 *ℕ Δ) H
        ≤ real-ℕ (2 *ℕ Δ) *ℝ e +ℝ real-ℕ (2 *ℕ (Δ *ℕ E)) *ℝ η
          by
            leq-eq-ℝ
              ( ( left-distributive-mul-add-ℝ (real-ℕ (2 *ℕ Δ)) e _) ∙
                ( ap
                  ( real-ℕ (2 *ℕ Δ) *ℝ e +ℝ_)
                  ( ( inv (associative-mul-real-ℕ (2 *ℕ Δ) E η)) ∙
                    ( ap
                      ( λ m → real-ℕ m *ℝ η)
                      ( associative-mul-ℕ 2 Δ E)))))
        ≤ one-ℝ +ℝ one-ℝ
          by preserves-leq-add-ℝ K K'
        ≤ real-ℕ 2 *ℝ one-ℝ
          by
            leq-eq-ℝ
              ( ( add-real-ℕ 1 1) ∙
                ( inv (right-unit-law-mul-ℝ (real-ℕ 2)))))
    where
    open inequality-reasoning-Large-Poset ℝ-Large-Poset
```

### まとめ

```agda
abstract
  leq-approximate-extrapolation-ℝ :
    (y e η : ℝ lzero) →
    is-nonnegative-ℝ y → is-nonnegative-ℝ e → is-nonnegative-ℝ η →
    (D ℓ ℓ* E Δ d : ℕ) → leq-ℕ 1 D → leq-ℕ 1 d →
    leq-ℕ (27 *ℕ ℓ) ℓ* →
    leq-ℝ (real-ℕ (D *ℕ ℓ*) *ℝ y) (real-ℕ 2) →
    leq-ℝ e (real-ℕ E *ℝ η +ℝ real-ℕ D *ℝ y) →
    leq-ℝ (real-ℕ D *ℝ y) (e +ℝ real-ℕ E *ℝ η) →
    ( leq-ℝ (real-ℕ 2 *ℝ (e *ℝ real-ℕ ℓ)) one-ℝ →
      leq-ℝ (power-ℝ d e) (real-ℕ ℓ *ℝ η)) →
    leq-ℝ (real-ℕ (ℓ *ℕ exp-ℕ (2 *ℕ Δ) d) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ (8 *ℕ (E *ℕ ℓ)) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ (2 *ℕ (Δ *ℕ E)) *ℝ η) one-ℝ →
    leq-ℝ (real-ℕ Δ *ℝ y) one-ℝ
  leq-approximate-extrapolation-ℝ
    y e η Hy He Hη D ℓ ℓ* E Δ d HD Hd Hℓ H1 He₁ He₂ Liouville c2 c3 c5 =
    leq-final-extrapolation-ℝ y e η Hy D Δ E HD He₂
      ( leq-snap-extrapolation-ℝ e η He ℓ Δ d Hd
        ( Liouville
          ( leq-liouville-hypothesis-extrapolation-ℝ y e η Hy Hη D ℓ E
            ( leq-eight-liouville-extrapolation-ℝ y Hy D ℓ ℓ* Hℓ H1)
            ( He₁)
            ( c3)))
        ( c2))
      ( c5)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（`Gelfond.Approximate.Extrapolation` の手順 3–6 の計算を，
  割り算を使わない形に書き直した）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-positive-real-numbers`（`reflects-leq-left-mul-ℝ⁺`），
  `real-numbers/powers-real-numbers`（`preserves-leq-power-real-ℝ⁰⁺`，`distributive-power-mul-ℝ`，`power-succ-ℝ`），
  `real-numbers/strict-inequality-real-numbers`（`leq-not-le-ℝ`，`not-leq-le-ℝ`，`concatenate-le-leq-ℝ`），
  `order-theory/large-posets`（`inequality-reasoning-Large-Poset`）．
