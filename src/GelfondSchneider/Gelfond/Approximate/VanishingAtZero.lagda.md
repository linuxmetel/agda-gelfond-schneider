# $h = 0$ での最終のスナップ

$\alpha, \beta$ が代数的なら，$L, B, T$ ごとに $\Delta_0$ があって，$\Delta \ge \Delta_0$，$\lvert p\rvert \le B$，
$t < T$ のすべてで $\Delta\lvert F_t(0)\rvert \le 1$ なら，$t < T$ のすべてで $F_t(0) = 0$（`vanishes-zero-approximate`）．

$F_t(0) = \sum p(a,b)(a+b\beta)^t$ は $\gamma$ によらないので，$\gamma$ を $\alpha$ に置き換え，
$(\alpha,\beta,\alpha)$ の**厳密な**座標系 $S'$ に戻ってスナップする（多項式は $f_\alpha, f_\beta, f_\alpha$ なので，$x - 1$ を作らなくて済む）．

## 方針

段階 A の補題だけを使う．

1. `auxiliary-value-ℂ L p α β γ t 0 ＝ auxiliary-value-ℂ L p α β α t 0`（`b *ℕ 0` を `right-zero-law-mul-ℕ` で $0$ に．
   `eq-auxiliary-value-zero-ℂ`）．
2. 段階 A の `exists-coordinate-system-ℂ` を $(\alpha, \beta, \alpha)$，多項式 $(f_\alpha, f_\beta, f_\alpha)$ に使い $S'$
   （`Gelfond.Core` の `polynomial-triple` などを使う）．段階 A の `liouville-coordinate-system-ℂ` で $c_0''$．
3. $X = nB\,\mathrm{bound}(U',L,T,1)$，$\ell = (c_0''(X+1))^{c_0''}$，
   $\Delta_0 := c'^{\,T + 2(L\cdot 0)}\,\ell + 1$（$c'$ = `max-denominator-coordinate-system-ℂ S'`．`precision-vanishes-zero`）．
4. $t < T$：$W' = $ `vector-auxiliary S' L p t 0`，`ev-vector-auxiliary` で $\mathrm{ev}(W') = D\,F_t(0)$（$D = D_{t,0} \le c'^{\,T+2L\cdot0}$），
   `leq-sup-norm-vector-auxiliary` と段階 A の $A_0$ の上界で $\lVert W'\rVert_\infty \le X$．
   $x = \lvert\mathrm{ev}(W')\rvert\ell$ について $x\Delta = D\ell\cdot\Delta\lvert F_t(0)\rvert \le D\ell < \Delta_0 \le \Delta$ なので $x < 1$
   （`le-one-leq-mul-real-ℕ`）．
   段階 A の Liouville から $\mathrm{ev}(W') = 0$，$D \ge 1$ で $F_t(0) = 0$．

```agda
module GelfondSchneider.Gelfond.Approximate.VanishingAtZero where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.transport-along-identifications
open import foundation.unit-type

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions

open import GelfondSchneider.Gelfond.Coordinates
  using (exists-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Liouville
  using (liouville-coordinate-system-ℂ)
open import GelfondSchneider.Gelfond.Siegel
  using (leq-bound-coefficient-auxiliary)
open import GelfondSchneider.Gelfond.Core
  using
    ( polynomial-triple
    ; is-nonzero-polynomial-triple
    ; is-root-polynomial-triple)
open import GelfondSchneider.Gelfond.Extrapolation.LowerBound
  using
    ( vector-auxiliary
    ; ev-vector-auxiliary
    ; leq-sup-norm-vector-auxiliary
    ; leq-coordinate-term-max-coefficient-auxiliary
    ; leq-denominator-auxiliary
    ; leq-one-denominator-auxiliary
    ; is-zero-is-zero-mul-complex-ℕ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
  using
    ( eq-mul-real-ℕ
    ; le-one-leq-mul-real-ℕ
    ; magnitude-mul-complex-ℕ)
```

</details>

## $F_t(0)$ は $\gamma$ によらない

$h = 0$ では $\alpha^{a\cdot 0}\gamma^{b\cdot 0}$ の指数が `right-zero-law-mul-ℕ` で $0$ になり，
$\gamma^0 = 1$ は $\gamma$ によらない（`power-Commutative-Ring` の定義から）．

```agda
abstract
  eq-auxiliary-value-zero-ℂ :
    (L : ℕ) (p : coefficient-auxiliary L) (α β γ γ' : ℂ lzero) (t : ℕ) →
    auxiliary-value-ℂ L p α β γ t 0 ＝ auxiliary-value-ℂ L p α β γ' t 0
  eq-auxiliary-value-zero-ℂ L p α β γ γ' t =
    htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
      ( succ-ℕ L)
      ( λ a →
        htpy-sum-fin-sequence-type-Commutative-Ring commutative-ring-ℂ₀
          ( succ-ℕ L)
          ( λ b →
            ap
              ( λ z →
                mul-ℂ
                  ( complex-ℤ (p a b))
                  ( mul-ℂ
                    ( power-ℂ₀ t (node-auxiliary-ℂ L β a b))
                    ( mul-ℂ
                      ( power-ℂ₀ (nat-Fin (succ-ℕ L) a *ℕ 0) α)
                      ( z))))
              ( ( ap
                  ( λ k → power-ℂ₀ k γ)
                  ( right-zero-law-mul-ℕ (nat-Fin (succ-ℕ L) b))) ∙
                ( inv
                  ( ap
                    ( λ k → power-ℂ₀ k γ')
                    ( right-zero-law-mul-ℕ (nat-Fin (succ-ℕ L) b)))))))
```

## 座標系と Liouville 定数を固定したあとの議論

```agda
module _
  (α β γ : ℂ lzero)
  (S : coordinate-system-ℂ 3 (triple-ℂ α β α))
  (c₀ : ℕ) (H-c₀ : is-liouville-constant-coordinate-system-ℂ S c₀)
  (L B T : ℕ)
  where

  sup-bound-vanishes-zero : ℕ
  sup-bound-vanishes-zero =
    ( number-of-unknowns-auxiliary L *ℕ B) *ℕ
    ( bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T 1)

  liouville-factor-vanishes-zero : ℕ
  liouville-factor-vanishes-zero =
    exp-ℕ (c₀ *ℕ succ-ℕ sup-bound-vanishes-zero) c₀

  max-denominator-vanishes-zero : ℕ
  max-denominator-vanishes-zero =
    exp-ℕ (max-denominator-coordinate-system-ℂ S) (T +ℕ 2 *ℕ (L *ℕ 0))

  precision-vanishes-zero : ℕ
  precision-vanishes-zero =
    succ-ℕ (max-denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero)

  module _
    (Δ : ℕ) (HΔ : leq-ℕ precision-vanishes-zero Δ)
    (p : coefficient-auxiliary L)
    (Hp : (a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B)
    (HF :
      (t : ℕ) → le-ℕ t T →
      leq-ℝ
        ( mul-ℝ (real-ℕ Δ) (magnitude-ℂ (auxiliary-value-ℂ L p α β γ t 0)))
        ( one-ℝ))
    (t : ℕ) (Ht : le-ℕ t T)
    where

    value-vanishes-zero : ℂ lzero
    value-vanishes-zero = auxiliary-value-ℂ L p α β α t 0

    vector-vanishes-zero : vector-coordinate-system-ℂ S
    vector-vanishes-zero = vector-auxiliary S L p t 0

    denominator-vanishes-zero : ℕ
    denominator-vanishes-zero = denominator-auxiliary S L t 0

    eq-value-vanishes-zero :
      auxiliary-value-ℂ L p α β γ t 0 ＝ value-vanishes-zero
    eq-value-vanishes-zero = eq-auxiliary-value-zero-ℂ L p α β γ α t

    leq-sup-norm-vanishes-zero :
      leq-ℕ
        ( sup-norm-vector-coordinate-system-ℂ S vector-vanishes-zero)
        ( sup-bound-vanishes-zero)
    leq-sup-norm-vanishes-zero =
      leq-sup-norm-vector-auxiliary S L p t 0 B
        ( bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T 1)
        ( Hp)
        ( λ a b l →
          transitive-leq-ℕ
            ( abs-ℤ (coordinate-term-auxiliary S L t 0 a b l))
            ( max-coefficient-auxiliary S L T 1)
            ( bound-coefficient-auxiliary (size-coordinate-system-ℂ S) L T 1)
            ( leq-bound-coefficient-auxiliary α β α S L T 1)
            ( leq-coordinate-term-max-coefficient-auxiliary S L T 1 t 0
              ( Ht)
              ( star)
              ( a)
              ( b)
              ( l)))

    le-precision-vanishes-zero :
      le-ℕ (denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero) Δ
    le-precision-vanishes-zero =
      concatenate-le-leq-ℕ
        { denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero}
        { precision-vanishes-zero}
        { Δ}
        ( le-succ-leq-ℕ
          ( denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero)
          ( max-denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero)
          ( preserves-leq-left-mul-ℕ liouville-factor-vanishes-zero
            ( denominator-vanishes-zero)
            ( max-denominator-vanishes-zero)
            ( leq-denominator-auxiliary S L t 0 T 0
              ( leq-le-ℕ t T Ht)
              ( refl-leq-ℕ 0))))
        ( HΔ)
```

$x = \lvert\mathrm{ev}(W')\rvert\,\ell$ として $x\Delta = (D\ell)(\Delta\lvert F_t(0)\rvert) \le D\ell$．

```agda
    leq-mul-vanishes-zero :
      leq-ℝ
        ( ( magnitude-ℂ (ev-coordinate-system-ℂ S vector-vanishes-zero) *ℝ
            real-ℕ liouville-factor-vanishes-zero) *ℝ
          real-ℕ Δ)
        ( real-ℕ (denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero))
    leq-mul-vanishes-zero =
      tr
        ( λ u →
          leq-ℝ u
            ( real-ℕ
              ( denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero)))
        ( inv E)
        ( tr
          ( leq-ℝ (real-ℕ Dℓ *ℝ (real-ℕ Δ *ℝ magnitude-ℂ y)))
          ( right-unit-law-mul-ℝ (real-ℕ Dℓ))
          ( preserves-leq-left-mul-ℝ⁰⁺
            ( nonnegative-real-ℕ Dℓ)
            ( tr
              ( λ z → leq-ℝ (real-ℕ Δ *ℝ magnitude-ℂ z) one-ℝ)
              ( eq-value-vanishes-zero)
              ( HF t Ht))))
      where
      D ℓ Dℓ : ℕ
      D = denominator-vanishes-zero
      ℓ = liouville-factor-vanishes-zero
      Dℓ = D *ℕ ℓ
      y : ℂ lzero
      y = value-vanishes-zero
      E :
        ( magnitude-ℂ (ev-coordinate-system-ℂ S vector-vanishes-zero) *ℝ
          real-ℕ ℓ) *ℝ
        real-ℕ Δ ＝
        real-ℕ Dℓ *ℝ (real-ℕ Δ *ℝ magnitude-ℂ y)
      E =
        ( ap
          ( λ u → (u *ℝ real-ℕ ℓ) *ℝ real-ℕ Δ)
          ( ( ap magnitude-ℂ (ev-vector-auxiliary S L p t 0)) ∙
            ( magnitude-mul-complex-ℕ D y))) ∙
        ( ap
          ( _*ℝ real-ℕ Δ)
          ( right-swap-mul-ℝ (real-ℕ D) (magnitude-ℂ y) (real-ℕ ℓ))) ∙
        ( associative-mul-ℝ
          ( real-ℕ D *ℝ real-ℕ ℓ)
          ( magnitude-ℂ y)
          ( real-ℕ Δ)) ∙
        ( ap-mul-ℝ
          ( eq-mul-real-ℕ D ℓ)
          ( commutative-mul-ℝ (magnitude-ℂ y) (real-ℕ Δ)))

    ev-vector-vanishes-zero :
      ev-coordinate-system-ℂ S vector-vanishes-zero ＝ zero-ℂ
    ev-vector-vanishes-zero =
      H-c₀ sup-bound-vanishes-zero vector-vanishes-zero
        ( leq-sup-norm-vanishes-zero)
        ( le-one-leq-mul-real-ℕ
          ( magnitude-ℂ (ev-coordinate-system-ℂ S vector-vanishes-zero) *ℝ
            real-ℕ liouville-factor-vanishes-zero)
          ( denominator-vanishes-zero *ℕ liouville-factor-vanishes-zero)
          ( Δ)
          ( le-precision-vanishes-zero)
          ( leq-mul-vanishes-zero))

    vanishes-zero-coordinate-system :
      auxiliary-value-ℂ L p α β γ t 0 ＝ zero-ℂ
    vanishes-zero-coordinate-system =
      ( eq-value-vanishes-zero) ∙
      ( is-zero-is-zero-mul-complex-ℕ denominator-vanishes-zero
        ( leq-one-denominator-auxiliary S L t 0)
        ( value-vanishes-zero)
        ( inv (ev-vector-auxiliary S L p t 0) ∙ ev-vector-vanishes-zero))
```

## $h = 0$ での最終のスナップ

```agda
opaque
  vanishes-zero-approximate :
    (α β γ : ℂ lzero) (fα fβ : integer-polynomial 1) →
    is-nonzero-integer-polynomial-one-variable fα →
    is-root-integer-polynomial-ℂ fα α →
    is-nonzero-integer-polynomial-one-variable fβ →
    is-root-integer-polynomial-ℂ fβ β →
    (L B T : ℕ) →
    Σ ℕ
      ( λ Δ₀ →
        (Δ : ℕ) → leq-ℕ Δ₀ Δ →
        (p : coefficient-auxiliary L) →
        ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
        ( (t : ℕ) → le-ℕ t T →
          leq-ℝ
            ( mul-ℝ (real-ℕ Δ) (magnitude-ℂ (auxiliary-value-ℂ L p α β γ t 0)))
            ( one-ℝ)) →
        (t : ℕ) → le-ℕ t T → auxiliary-value-ℂ L p α β γ t 0 ＝ zero-ℂ)
  vanishes-zero-approximate α β γ fα fβ Hfα Rα Hfβ Rβ L B T =
    ( precision-vanishes-zero α β γ S c₀ H-c₀ L B T ,
      vanishes-zero-coordinate-system α β γ S c₀ H-c₀ L B T)
    where
    x : Fin 3 → ℂ lzero
    x = triple-ℂ α β α

    S : coordinate-system-ℂ 3 x
    S =
      exists-coordinate-system-ℂ 3 x
        ( polynomial-triple fα fβ fα)
        ( is-nonzero-polynomial-triple α β α fα fβ fα Hfα Hfβ Hfα)
        ( is-root-polynomial-triple α β α fα fβ fα Rα Rβ Rα)

    c₀ : ℕ
    c₀ = pr1 (liouville-coordinate-system-ℂ 3 x S)

    H-c₀ : is-liouville-constant-coordinate-system-ℂ S c₀
    H-c₀ = pr2 (liouville-coordinate-system-ℂ 3 x S)
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（STRUCTURE.md §5.3）— $h = 0$ で厳密な座標系に戻ること．
  $(\alpha,\beta,\alpha)$ を使うこと，$\Delta_0$ の形と，$x\Delta \le D\ell < \Delta$ から $x < 1$ を出す議論も自前の構成．
- 段階 A の `Gelfond.Extrapolation.Step`（`ev-W-zero` の議論の形をそのまま使った），
  `Gelfond.Extrapolation.LowerBound`，`Gelfond.Extrapolation.Arithmetic`，`Gelfond.Core`，`Gelfond.Coordinates`，
  `Gelfond.Liouville`，`Gelfond.Siegel`（自前の構成）．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/multiplication-natural-numbers`（`right-zero-law-mul-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`preserves-leq-left-mul-ℕ`，`transitive-leq-ℕ`），
  `elementary-number-theory/strict-inequality-natural-numbers`（`le-succ-leq-ℕ`，`concatenate-le-leq-ℕ`，`leq-le-ℕ`），
  `real-numbers/multiplication-real-numbers`（`right-swap-mul-ℝ`，`associative-mul-ℝ`，`commutative-mul-ℝ`，`right-unit-law-mul-ℝ`），
  `real-numbers/multiplication-nonnegative-real-numbers`（`preserves-leq-left-mul-ℝ⁰⁺`），
  `real-numbers/nonnegative-real-numbers`（`nonnegative-real-ℕ`）．
