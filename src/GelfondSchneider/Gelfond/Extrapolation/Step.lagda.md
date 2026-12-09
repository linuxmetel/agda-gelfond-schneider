# 外挿の一段の証明

外挿の一段 `extrapolation-step` を，補助函数の冪級数 `auxiliary-series-ℂ`（`Gelfond.AuxiliarySeries`）と
冪級数の評価 `schwarz-cauchy-series-ℂ`（`Gelfond.Schwarz`）から証明する．
この二つは `opaque` なので，ここでの型検査で定義は展開されない．

$t_1 < T_1 = (M+1)^6$，$h_1 < M+1$ を固定し，$n = (L+1)^2$，$\nu = M^7$，$K = L(1+\Lambda)$，
$Q = M^3 - M\Lambda$，$P = 2M\Lambda + 1$ とおく．

1. **上界**（`upper-bound-extrapolation`）：`auxiliary-series-ℂ` で係数列 $F$ を得て，`schwarz-cauchy-series-ℂ` を
   $\zeta_i = i\lambda$（$i < M$），位数 $M^6$，$\rho = M\Lambda$，$r = M\Lambda + 1$，$R = M^3$，
   $X = nB\,3^{KM^3}$，$w = h_1\lambda$ に使う：$\lvert F_{t_1}(h_1)\rvert\,Q^\nu \le t_1!\,X\,P^\nu$．
2. **下界の準備**：$W = \sum p(a,b)\,w(t_1,h_1,a,b)$，$\mathrm{ev}(W) = D\,F_{t_1}(h_1)$，
   $\max\lvert W_l\rvert \le nBA$（`Extrapolation/LowerBound`）．
3. **組み合わせ**：$\ell = (c_0(nBA+1))^{c_0}$ として
   $\lvert\mathrm{ev}(W)\rvert\,\ell\,Q^\nu = (D\ell)(\lvert F\rvert Q^\nu) \le D\,\ell\,t_1!\,X\,P^\nu \le (\text{外挿の不等式の左辺}) < Q^\nu$．
   よって $\lvert\mathrm{ev}(W)\rvert\,\ell < 1$，Liouville で $\mathrm{ev}(W) = 0$，$D \ge 1$ で $F_{t_1}(h_1) = 0$．

```agda
module GelfondSchneider.Gelfond.Extrapolation.Step where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.empty-types
open import foundation.negation
open import foundation.transport-along-identifications
open import foundation.binary-transport

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.distance-natural-numbers
open import elementary-number-theory.factorials
open import elementary-number-theory.integers
open import elementary-number-theory.absolute-value-integers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.addition-real-numbers
open import real-numbers.difference-real-numbers
open import real-numbers.multiplication-real-numbers
open import real-numbers.powers-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.inequalities-addition-and-subtraction-real-numbers
open import real-numbers.nonnegative-real-numbers
open import real-numbers.multiplication-nonnegative-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.addition-complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.apartness-complex-numbers
open import complex-numbers.nonzero-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Gelfond.AuxiliarySeries
  using (auxiliary-series-ℂ)
open import GelfondSchneider.Gelfond.Schwarz
  using (schwarz-cauchy-series-ℂ)
open import GelfondSchneider.Analysis.Magnitude
  using (triangle-inequality-magnitude-ℂ)
open import GelfondSchneider.Gelfond.Extrapolation.Arithmetic
open import GelfondSchneider.Gelfond.Extrapolation.LowerBound
```

</details>

## 自然数の並べ替え

```agda
abstract
  rearrange-left-side-extrapolation :
    (D ℓ f nB e P : ℕ) →
    (D *ℕ ℓ) *ℕ (f *ℕ ((nB *ℕ e) *ℕ P)) ＝
    D *ℕ (f *ℕ (nB *ℕ (e *ℕ (P *ℕ ℓ))))
  rearrange-left-side-extrapolation D ℓ f nB e P =
    ( associative-mul-ℕ D ℓ (f *ℕ ((nB *ℕ e) *ℕ P))) ∙
    ( ap (D *ℕ_) (commutative-mul-ℕ ℓ (f *ℕ ((nB *ℕ e) *ℕ P)))) ∙
    ( ap (D *ℕ_) (associative-mul-ℕ f ((nB *ℕ e) *ℕ P) ℓ)) ∙
    ( ap (λ u → D *ℕ (f *ℕ u)) (associative-mul-ℕ (nB *ℕ e) P ℓ)) ∙
    ( ap (λ u → D *ℕ (f *ℕ u)) (associative-mul-ℕ nB e (P *ℕ ℓ)))
```

## 節点の大きさ

$\lvert a + b\beta\rvert \le a + b\lvert\beta\rvert \le L + L\Lambda = L(1+\Lambda)$．

```agda
abstract
  leq-magnitude-node-auxiliary-ℂ :
    (L Λ : ℕ) (β : ℂ lzero) → leq-ℝ (magnitude-ℂ β) (real-ℕ Λ) →
    (a b : Fin (succ-ℕ L)) →
    leq-ℝ
      ( magnitude-ℂ (node-auxiliary-ℂ L β a b))
      ( real-ℕ (L *ℕ succ-ℕ Λ))
  leq-magnitude-node-auxiliary-ℂ L Λ β Hβ a b =
    transitive-leq-ℝ
      ( magnitude-ℂ (node-auxiliary-ℂ L β a b))
      ( magnitude-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) a)) +ℝ
        magnitude-ℂ (mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β))
      ( real-ℕ (L *ℕ succ-ℕ Λ))
      ( tr
        ( leq-ℝ
          ( magnitude-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) a)) +ℝ
            magnitude-ℂ (mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β)))
        ( ( add-real-ℕ L (L *ℕ Λ)) ∙
          ( ap real-ℕ (inv (right-successor-law-mul-ℕ L Λ))))
        ( preserves-leq-add-ℝ
          ( tr
            ( λ x → leq-ℝ x (real-ℕ L))
            ( inv (magnitude-complex-ℕ (nat-Fin (succ-ℕ L) a)))
            ( preserves-leq-real-ℕ (upper-bound-nat-Fin L a)))
          ( leq-magnitude-mul-complex-ℕ (nat-Fin (succ-ℕ L) b) L Λ β
            ( upper-bound-nat-Fin L b)
            ( Hβ))))
      ( triangle-inequality-magnitude-ℂ
        ( complex-ℕ (nat-Fin (succ-ℕ L) a))
        ( mul-ℂ (complex-ℕ (nat-Fin (succ-ℕ L) b)) β))
```

## 零点 $i\lambda$ は互いに離れている

```agda
abstract
  apart-zeros-extrapolation :
    (λ' : ℂ lzero) → is-nonzero-ℂ λ' → (M : ℕ) (i j : Fin M) → ¬ (i ＝ j) →
    apart-ℂ
      ( mul-ℂ (complex-ℕ (nat-Fin M i)) λ')
      ( mul-ℂ (complex-ℕ (nat-Fin M j)) λ')
  apart-zeros-extrapolation λ' H M i j n =
    rec-coproduct
      ( λ K →
        symmetric-apart-ℂ _ _
          ( apart-mul-complex-ℕ-le-ℕ λ' H (nat-Fin M i) (nat-Fin M j) K))
      ( rec-coproduct
        ( λ e → ex-falso (n (is-injective-nat-Fin M e)))
        ( apart-mul-complex-ℕ-le-ℕ λ' H (nat-Fin M j) (nat-Fin M i)))
      ( linear-le-ℕ (nat-Fin M i) (nat-Fin M j))
```

## 外挿の一段

$\lambda \mathrel{\#} 0$，$E$ は指数函数，$S$ は $(E(\lambda), \beta, E(\beta\lambda))$ の座標系，$c_0$ はその Liouville 定数，
$\lvert\lambda\rvert, \lvert\beta\rvert \le \Lambda$，$\lvert p\rvert \le B$，$A_0(L,(M+1)^6,M+1) \le A$，
外挿の不等式が成り立つなら，$(\mathrm{II})_M \Rightarrow (\mathrm{II})_{M+1}$．

証明の筋道は `extrapolation-inequality`（`Gelfond/Definitions`）の説明のとおりである：
`auxiliary-series-ℂ` で $F$ を作り，`schwarz-cauchy-series-ℂ` を $\zeta_h = h\lambda$（$h < M$，位数 $M^6$．$\lambda \mathrel{\#} 0$ で互いに離れる），
$\rho = M\Lambda$，$r = M\Lambda+1$，$R = M^3$，$w = h_1\lambda$，$X = nB\,3^{L(1+\Lambda)M^3}$ に使い，Liouville 型の不等式と組み合わせる．
$h_1 < M+1$ の全部（$h_1 = M$ を含む）をこれで扱う．

```agda
opaque
  extrapolation-step :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (λ' β : ℂ lzero) → is-nonzero-ℂ λ' →
    (S : coordinate-system-ℂ 3 (triple-ℂ (E λ') β (E (mul-ℂ β λ')))) →
    (c₀ : ℕ) → is-liouville-constant-coordinate-system-ℂ S c₀ →
    (Λ : ℕ) →
    leq-ℝ (magnitude-ℂ λ') (real-ℕ Λ) →
    leq-ℝ (magnitude-ℂ β) (real-ℕ Λ) →
    (L : ℕ) (p : coefficient-auxiliary L) (B : ℕ) →
    ((a b : Fin (succ-ℕ L)) → leq-ℕ (abs-ℤ (p a b)) B) →
    (M A : ℕ) →
    leq-ℕ
      ( max-coefficient-auxiliary S L (exp-ℕ (succ-ℕ M) 6) (succ-ℕ M))
      ( A) →
    extrapolation-inequality
      ( max-denominator-coordinate-system-ℂ S) c₀ Λ L M B A →
    vanishes-auxiliary-ℂ L p (E λ') β (E (mul-ℂ β λ')) M →
    vanishes-auxiliary-ℂ L p (E λ') β (E (mul-ℂ β λ')) (succ-ℕ M)
  extrapolation-step
    E HE λ' β Hλ S c₀ Hc₀ Λ Hλ' Hβ L p B HB M A HA (H< , Hineq) HM
    t₁ h₁ Ht₁ Hh₁ =
    is-zero-is-zero-mul-complex-ℕ D
      ( leq-one-denominator-auxiliary S L t₁ h₁)
      ( y)
      ( inv (ev-vector-auxiliary S L p t₁ h₁) ∙ ev-W-zero)
    where
    α γ : ℂ lzero
    α = E λ'
    γ = E (mul-ℂ β λ')

    n K T₁ ν MΛ M³ Q P X : ℕ
    n = number-of-unknowns-auxiliary L
    K = L *ℕ succ-ℕ Λ
    T₁ = exp-ℕ (succ-ℕ M) 6
    ν = exp-ℕ M 7
    MΛ = M *ℕ Λ
    M³ = exp-ℕ M 3
    Q = dist-ℕ M³ MΛ
    P = succ-ℕ (2 *ℕ MΛ)
    X = (n *ℕ B) *ℕ exp-ℕ 3 (K *ℕ M³)

    y : ℂ lzero
    y = auxiliary-value-ℂ L p α β γ t₁ h₁

    Hh₁' : h₁ ≤-ℕ M
    Hh₁' = leq-le-succ-ℕ h₁ M Hh₁

    -- 上界
    series :
      Σ ( ℕ → ℂ lzero)
        ( λ F →
          ( is-exponential-type-sequence-ℂ F (n *ℕ B) K) ×
          ( ( (t h : ℕ) →
              is-value-series-ℂ
                ( iterated-derivative-series-ℂ t F)
                ( mul-ℂ (complex-ℕ h) λ')
                ( auxiliary-value-ℂ L p α β γ t h)) ×
            ( (R : ℕ) →
              leq-norm-series-ℂ F
                ( real-ℕ R)
                ( real-ℕ ((n *ℕ B) *ℕ exp-ℕ 3 (K *ℕ R))))))
    series =
      auxiliary-series-ℂ E HE λ' β L p B HB K (leq-magnitude-node-auxiliary-ℂ L Λ β Hβ)

    F : ℕ → ℂ lzero
    F = pr1 series

    ζ : Fin M → ℂ lzero
    ζ i = mul-ℂ (complex-ℕ (nat-Fin M i)) λ'

    eq-ν : M *ℕ exp-ℕ M 6 ＝ ν
    eq-ν = commutative-mul-ℕ M (exp-ℕ M 6)

    leq-MΛ-M³ : MΛ ≤-ℕ M³
    leq-MΛ-M³ = leq-le-ℕ MΛ M³ H<

    eq-diff :
      diff-ℝ (real-ℕ M³) (real-ℕ MΛ) ＝ real-ℕ Q
    eq-diff =
      ( ap
        ( λ x → diff-ℝ (real-ℕ x) (real-ℕ MΛ))
        ( inv (is-additive-right-inverse-dist-ℕ MΛ M³ leq-MΛ-M³))) ∙
      ( eq-diff-real-ℕ MΛ (dist-ℕ MΛ M³)) ∙
      ( ap real-ℕ (commutative-dist-ℕ MΛ M³))

    eq-add :
      add-ℝ (real-ℕ (succ-ℕ MΛ)) (real-ℕ MΛ) ＝ real-ℕ P
    eq-add =
      ( add-real-ℕ (succ-ℕ MΛ) MΛ) ∙
      ( ap real-ℕ
        ( ( left-successor-law-add-ℕ MΛ MΛ) ∙
          ( ap succ-ℕ (inv (left-two-law-mul-ℕ MΛ)))))

    leq-w :
      leq-ℝ
        ( add-ℝ (magnitude-ℂ (mul-ℂ (complex-ℕ h₁) λ')) one-ℝ)
        ( real-ℕ (succ-ℕ MΛ))
    leq-w =
      tr
        ( leq-ℝ (add-ℝ (magnitude-ℂ (mul-ℂ (complex-ℕ h₁) λ')) one-ℝ))
        ( add-real-ℕ MΛ 1)
        ( preserves-leq-right-add-ℝ one-ℝ _ _
          ( leq-magnitude-mul-complex-ℕ h₁ M Λ λ' Hh₁' Hλ'))

    schwarz :
      leq-ℝ
        ( mul-ℝ
          ( magnitude-ℂ y)
          ( power-ℝ (M *ℕ exp-ℕ M 6) (diff-ℝ (real-ℕ M³) (real-ℕ MΛ))))
        ( mul-ℝ
          ( real-ℕ (factorial-ℕ t₁))
          ( mul-ℝ
            ( real-ℕ X)
            ( power-ℝ (M *ℕ exp-ℕ M 6)
              ( add-ℝ (real-ℕ (succ-ℕ MΛ)) (real-ℕ MΛ)))))
    schwarz =
      schwarz-cauchy-series-ℂ F (n *ℕ B) K (pr1 (pr2 series)) M (exp-ℕ M 6) ζ
        ( apart-zeros-extrapolation λ' Hλ M)
        ( λ i k Hk →
          tr
            ( is-value-series-ℂ (iterated-derivative-series-ℂ k F) (ζ i))
            ( HM k (nat-Fin M i) Hk (strict-upper-bound-nat-Fin M i))
            ( pr1 (pr2 (pr2 series)) k (nat-Fin M i)))
        ( real-ℕ MΛ)
        ( real-ℕ (succ-ℕ MΛ))
        ( real-ℕ M³)
        ( real-ℕ X)
        ( λ i →
          leq-magnitude-mul-complex-ℕ (nat-Fin M i) M Λ λ'
            ( leq-le-ℕ (nat-Fin M i) M (strict-upper-bound-nat-Fin M i))
            ( Hλ'))
        ( le-real-ℕ MΛ M³ H<)
        ( pr2 (pr2 (pr2 series)) M³)
        ( mul-ℂ (complex-ℕ h₁) λ')
        ( leq-w)
        ( preserves-leq-real-ℕ {succ-ℕ MΛ} {M³} (leq-succ-le-ℕ MΛ M³ H<))
        ( t₁)
        ( y)
        ( pr1 (pr2 (pr2 series)) t₁ h₁)

    upper-bound-extrapolation :
      leq-ℝ
        ( magnitude-ℂ y *ℝ real-ℕ (exp-ℕ Q ν))
        ( real-ℕ (factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν)))
    upper-bound-extrapolation =
      binary-tr leq-ℝ
        ( ap
          ( magnitude-ℂ y *ℝ_)
          ( ( ap (power-ℝ (M *ℕ exp-ℕ M 6)) eq-diff) ∙
            ( eq-power-real-ℕ (M *ℕ exp-ℕ M 6) Q) ∙
            ( ap (λ e → real-ℕ (exp-ℕ Q e)) eq-ν)))
        ( ( ap
            ( λ u → real-ℕ (factorial-ℕ t₁) *ℝ (real-ℕ X *ℝ u))
            ( ( ap (power-ℝ (M *ℕ exp-ℕ M 6)) eq-add) ∙
              ( eq-power-real-ℕ (M *ℕ exp-ℕ M 6) P) ∙
              ( ap (λ e → real-ℕ (exp-ℕ P e)) eq-ν))) ∙
          ( ap (real-ℕ (factorial-ℕ t₁) *ℝ_) (eq-mul-real-ℕ X (exp-ℕ P ν))) ∙
          ( eq-mul-real-ℕ (factorial-ℕ t₁) (X *ℕ exp-ℕ P ν)))
        ( schwarz)

    -- 下界
    D : ℕ
    D = denominator-auxiliary S L t₁ h₁

    W : vector-coordinate-system-ℂ S
    W = vector-auxiliary S L p t₁ h₁

    sup-W : sup-norm-vector-coordinate-system-ℂ S W ≤-ℕ (n *ℕ B) *ℕ A
    sup-W =
      leq-sup-norm-vector-auxiliary S L p t₁ h₁ B A HB
        ( λ a b l →
          transitive-leq-ℕ
            ( abs-ℤ (coordinate-term-auxiliary S L t₁ h₁ a b l))
            ( max-coefficient-auxiliary S L T₁ (succ-ℕ M))
            ( A)
            ( HA)
            ( leq-coordinate-term-max-coefficient-auxiliary S L
              T₁ (succ-ℕ M) t₁ h₁ Ht₁ Hh₁ a b l))

    ℓ : ℕ
    ℓ = exp-ℕ (c₀ *ℕ succ-ℕ ((n *ℕ B) *ℕ A)) c₀

    left-side : ℕ
    left-side =
      left-side-extrapolation-inequality
        ( max-denominator-coordinate-system-ℂ S) c₀ Λ L M B A

    leq-ℕ-left-side :
      (D *ℕ ℓ) *ℕ (factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν)) ≤-ℕ left-side
    leq-ℕ-left-side =
      concatenate-eq-leq-ℕ
        ( left-side)
        ( rearrange-left-side-extrapolation D ℓ (factorial-ℕ t₁) (n *ℕ B)
          ( exp-ℕ 3 (K *ℕ M³))
          ( exp-ℕ P ν))
        ( preserves-leq-mul-ℕ D
          ( max-denominator-extrapolation
            ( max-denominator-coordinate-system-ℂ S) L M)
          ( _)
          ( _)
          ( leq-denominator-auxiliary S L t₁ h₁ T₁ M
            ( leq-le-ℕ t₁ T₁ Ht₁)
            ( Hh₁'))
          ( preserves-leq-mul-ℕ
            ( factorial-ℕ t₁)
            ( factorial-ℕ T₁)
            ( _)
            ( _)
            ( leq-factorial-leq-ℕ t₁ T₁ (leq-le-ℕ t₁ T₁ Ht₁))
            ( leq-eq-ℕ _ _
              ( ap
                ( λ e →
                  (n *ℕ B) *ℕ (exp-ℕ 3 e *ℕ (exp-ℕ P ν *ℕ ℓ)))
                ( associative-mul-ℕ L (succ-ℕ Λ) M³)))))

    magnitude-ev-W :
      magnitude-ℂ (ev-coordinate-system-ℂ S W) ＝ real-ℕ D *ℝ magnitude-ℂ y
    magnitude-ev-W =
      ( ap magnitude-ℂ (ev-vector-auxiliary S L p t₁ h₁)) ∙
      ( magnitude-mul-complex-ℕ D y)

    leq-mul :
      leq-ℝ
        ( (magnitude-ℂ (ev-coordinate-system-ℂ S W) *ℝ real-ℕ ℓ) *ℝ
          real-ℕ (exp-ℕ Q ν))
        ( real-ℕ left-side)
    leq-mul =
      tr
        ( λ u → leq-ℝ u (real-ℕ left-side))
        ( inv
          ( ( ap
              ( λ u → (u *ℝ real-ℕ ℓ) *ℝ real-ℕ (exp-ℕ Q ν))
              ( magnitude-ev-W)) ∙
            ( ap
              ( _*ℝ real-ℕ (exp-ℕ Q ν))
              ( right-swap-mul-ℝ (real-ℕ D) (magnitude-ℂ y) (real-ℕ ℓ))) ∙
            ( associative-mul-ℝ
              ( real-ℕ D *ℝ real-ℕ ℓ)
              ( magnitude-ℂ y)
              ( real-ℕ (exp-ℕ Q ν)))))
        ( transitive-leq-ℝ
          ( (real-ℕ D *ℝ real-ℕ ℓ) *ℝ (magnitude-ℂ y *ℝ real-ℕ (exp-ℕ Q ν)))
          ( (real-ℕ D *ℝ real-ℕ ℓ) *ℝ
            real-ℕ (factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν)))
          ( real-ℕ left-side)
          ( tr
            ( λ u → leq-ℝ u (real-ℕ left-side))
            ( inv
              ( ( ap
                  ( _*ℝ real-ℕ (factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν)))
                  ( eq-mul-real-ℕ D ℓ)) ∙
                ( eq-mul-real-ℕ
                  ( D *ℕ ℓ)
                  ( factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν)))))
            ( preserves-leq-real-ℕ leq-ℕ-left-side))
          ( tr
            ( λ u →
              leq-ℝ
                ( u *ℝ (magnitude-ℂ y *ℝ real-ℕ (exp-ℕ Q ν)))
                ( u *ℝ real-ℕ (factorial-ℕ t₁ *ℕ (X *ℕ exp-ℕ P ν))))
            ( inv (eq-mul-real-ℕ D ℓ))
            ( preserves-leq-left-mul-ℝ⁰⁺
              ( nonnegative-real-ℕ (D *ℕ ℓ))
              ( upper-bound-extrapolation))))

    ev-W-zero : ev-coordinate-system-ℂ S W ＝ zero-ℂ
    ev-W-zero =
      Hc₀ ((n *ℕ B) *ℕ A) W sup-W
        ( le-one-leq-mul-real-ℕ
          ( magnitude-ℂ (ev-coordinate-system-ℂ S W) *ℝ real-ℕ ℓ)
          ( left-side)
          ( exp-ℕ Q ν)
          ( Hineq)
          ( leq-mul))
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, Queen's Papers 52 (1979),
  https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/QueensPaper52.pdf,
  §2.1 pp. 2.1–2.5 の外挿の段（`extrapolation-step`）（**未確認**）．
- 証明の組み立て（因子の割り当て）は `Gelfond/Definitions` の `extrapolation-inequality` の説明に従った自前の構成．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `real-numbers/multiplication-real-numbers`（`right-swap-mul-ℝ`），
  `elementary-number-theory/strict-inequality-natural-numbers`（`linear-le-ℕ`，`leq-le-succ-ℕ`）．
