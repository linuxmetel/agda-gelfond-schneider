# 核の定理

## 方針

1. $\Lambda \in \mathbb{N}$ を $\lvert\lambda\rvert, \lvert\beta\rvert \le \Lambda$ となるように取る（実数のアルキメデス性）．
2. `exists-coordinate-system-ℂ` で $(E(\lambda), \beta, E(\beta\lambda))$ の座標系 $S$，`liouville-coordinate-system-ℂ` で $c_0$ を得る．
3. `parameters-gelfond` を $d = \dim S$，$c$ = `max-denominator-coordinate-system-ℂ S`，$c_0$，$\Lambda$，$U$ = `size-coordinate-system-ℂ S` に使い，
   $N \ge \max(N_0, 2)$ を取る．$L = N^4$．
4. `siegel-auxiliary-ℂ`（$T = N^6$，$H = N$）で $p \ne 0$，$(\mathrm{II})_N$．$A_0$ の上界で $\lvert p\rvert \le B$．
5. $M = N, \dots, N^2-1$ で `extrapolation-step`（$A = \mathrm{bound}(U, L, (M+1)^6, M+1)$，$A_0$ の上界で仮定を満たす）．$(\mathrm{II})_{N^2}$．
6. $h = 0 < N^2$，$t < (L+1)^2 \le N^{12}$ で $F_t(0) = 0$．`conclusion-vandermonde` で $p = 0$，$p \ne 0$ と矛盾．

実際には $N = N_0 + 1$ とした（$N \ge 1$ で足りる：$1 \le N^6$，$1 \le N$，$N \le N^2$，$0 < N^2$）．
第 5 段は $M$ についての帰納法 `vanishes-iterate-core`：$N \le M \le N^2$ なら $(\mathrm{II})_M$．
$M = N$ は `siegel-auxiliary-ℂ` の結論，$N \le M < N^2$ からの一段は `extrapolation-step`．
$A$ を $\mathrm{bound}(U, L, (M+1)^6, M+1)$ そのものに取るので，`extrapolation-step` の仮定 $A_0(L,(M+1)^6,M+1) \le A$ は
`leq-bound-coefficient-auxiliary` そのままで，単調性の補題は要らない．

使う補題はすべて `opaque` なので，ここでの型検査でそれらの定義は展開されない（STRUCTURE.md §3）．

```agda
module GelfondSchneider.Gelfond.Core where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.transport-along-identifications
open import foundation.negation
open import foundation.dependent-pair-types
open import foundation.cartesian-product-types
open import foundation.coproduct-types
open import foundation.unit-type
open import foundation.empty-types
open import foundation.propositional-truncations

open import elementary-number-theory.natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.exponentiation-natural-numbers
open import elementary-number-theory.inequality-natural-numbers
open import elementary-number-theory.strict-inequality-natural-numbers
open import elementary-number-theory.integers
open import elementary-number-theory.nonzero-integers
open import elementary-number-theory.absolute-value-integers
open import elementary-number-theory.rational-numbers

open import real-numbers.dedekind-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.inequality-real-numbers

open import complex-numbers.complex-numbers
open import complex-numbers.multiplication-complex-numbers
open import complex-numbers.magnitude-complex-numbers
open import complex-numbers.nonzero-complex-numbers

open import univalent-combinatorics.standard-finite-types

open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Gelfond.Definitions

open import GelfondSchneider.Gelfond.Coordinates
open import GelfondSchneider.Gelfond.Liouville
open import GelfondSchneider.Gelfond.Siegel
open import GelfondSchneider.Gelfond.Extrapolation
open import GelfondSchneider.Gelfond.Parameters
open import GelfondSchneider.Gelfond.Conclusion
open import GelfondSchneider.Gelfond.Core.Archimedean
```

</details>

## 三つの多項式の族

`exists-coordinate-system-ℂ` には `Fin 3` で添字づけた多項式の族を渡す．添字の順は `triple-ℂ` と同じ．

```agda
polynomial-triple :
  (fα fβ fγ : integer-polynomial 1) → Fin 3 → integer-polynomial 1
polynomial-triple fα fβ fγ (inl (inl (inr _))) = fα
polynomial-triple fα fβ fγ (inl (inr _)) = fβ
polynomial-triple fα fβ fγ (inr _) = fγ

module _
  (α β γ : ℂ lzero) (fα fβ fγ : integer-polynomial 1)
  where

  is-nonzero-polynomial-triple :
    is-nonzero-integer-polynomial-one-variable fα →
    is-nonzero-integer-polynomial-one-variable fβ →
    is-nonzero-integer-polynomial-one-variable fγ →
    (i : Fin 3) →
    is-nonzero-integer-polynomial-one-variable (polynomial-triple fα fβ fγ i)
  is-nonzero-polynomial-triple Hα Hβ Hγ (inl (inl (inr _))) = Hα
  is-nonzero-polynomial-triple Hα Hβ Hγ (inl (inr _)) = Hβ
  is-nonzero-polynomial-triple Hα Hβ Hγ (inr _) = Hγ

  is-root-polynomial-triple :
    is-root-integer-polynomial-ℂ fα α →
    is-root-integer-polynomial-ℂ fβ β →
    is-root-integer-polynomial-ℂ fγ γ →
    (i : Fin 3) →
    is-root-integer-polynomial-ℂ
      ( polynomial-triple fα fβ fγ i)
      ( triple-ℂ α β γ i)
  is-root-polynomial-triple Hα Hβ Hγ (inl (inl (inr _))) = Hα
  is-root-polynomial-triple Hα Hβ Hγ (inl (inr _)) = Hβ
  is-root-polynomial-triple Hα Hβ Hγ (inr _) = Hγ
```

## パラメータの条件の形

`parameters-gelfond` の，$N$ ごとの結論部分．

```agda
parameters-conclusion-core : (d c c₀ Λ U N : ℕ) → UU lzero
parameters-conclusion-core d c c₀ Λ U N =
  ( leq-ℕ
      ( 2 *ℕ (d *ℕ (exp-ℕ N 6 *ℕ N)))
      ( number-of-unknowns-auxiliary (exp-ℕ N 4))) ×
  ( ( (M : ℕ) → leq-ℕ N M → le-ℕ M (exp-ℕ N 2) →
      extrapolation-inequality c c₀ Λ (exp-ℕ N 4) M
        ( number-of-unknowns-auxiliary (exp-ℕ N 4) *ℕ
          bound-coefficient-auxiliary U (exp-ℕ N 4) (exp-ℕ N 6) N)
        ( bound-coefficient-auxiliary U (exp-ℕ N 4)
          ( exp-ℕ (succ-ℕ M) 6)
          ( succ-ℕ M))) ×
    ( leq-ℕ (number-of-unknowns-auxiliary (exp-ℕ N 4)) (exp-ℕ N 12)))
```

## 座標系・Liouville 定数・$\Lambda$・$N_0$ を固定したあとの議論

`parameters-gelfond`・`siegel-auxiliary-ℂ` の出力は，`pr1 (parameters-gelfond …)` のような式のままにせず，モジュールの引数として受け取る．

```agda
module _
  (E : ℂ lzero → ℂ lzero) (H-E : is-exponential-function-ℂ E)
  (λ' β : ℂ lzero) (H-λ : is-nonzero-ℂ λ')
  (H-β : (q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q)))
  (S : coordinate-system-ℂ 3 (triple-ℂ (E λ') β (E (mul-ℂ β λ'))))
  (c₀ : ℕ) (H-c₀ : is-liouville-constant-coordinate-system-ℂ S c₀)
  (Λ : ℕ)
  (H-λΛ : leq-ℝ (magnitude-ℂ λ') (real-ℕ Λ))
  (H-βΛ : leq-ℝ (magnitude-ℂ β) (real-ℕ Λ))
  (N₀ : ℕ)
  (H-N₀ :
    (N : ℕ) → leq-ℕ N₀ N →
    parameters-conclusion-core
      ( dim-coordinate-system-ℂ S)
      ( max-denominator-coordinate-system-ℂ S)
      ( c₀)
      ( Λ)
      ( size-coordinate-system-ℂ S)
      ( N))
  where

  α-core : ℂ lzero
  α-core = E λ'

  γ-core : ℂ lzero
  γ-core = E (mul-ℂ β λ')

  U-core : ℕ
  U-core = size-coordinate-system-ℂ S
```

### パラメータ

```agda
  N-core : ℕ
  N-core = succ-ℕ N₀

  L-core : ℕ
  L-core = exp-ℕ N-core 4

  parameters-core :
    parameters-conclusion-core
      ( dim-coordinate-system-ℂ S)
      ( max-denominator-coordinate-system-ℂ S)
      ( c₀)
      ( Λ)
      ( U-core)
      ( N-core)
  parameters-core = H-N₀ N-core (succ-leq-ℕ N₀)

  leq-one-exp-six-core : leq-ℕ 1 (exp-ℕ N-core 6)
  leq-one-exp-six-core =
    leq-one-is-nonzero-ℕ
      ( exp-ℕ N-core 6)
      ( is-nonzero-exp-ℕ N-core 6 (is-nonzero-succ-ℕ N₀))
```

### 補助函数の係数

`siegel-auxiliary-ℂ` の出力 $(p, (a, b, p(a,b) \ne 0), \lvert p\rvert \le nA_0, (\mathrm{II})_N)$ も引数として受け取る．

```agda
  module _
    (p-core : coefficient-auxiliary L-core)
    (nonzero-core :
      Σ ( Fin (succ-ℕ L-core))
        ( λ a →
          Σ (Fin (succ-ℕ L-core)) (λ b → is-nonzero-ℤ (p-core a b))))
    (leq-max-coefficient-core :
      (a b : Fin (succ-ℕ L-core)) →
      leq-ℕ
        ( abs-ℤ (p-core a b))
        ( number-of-unknowns-auxiliary L-core *ℕ
          max-coefficient-auxiliary S L-core (exp-ℕ N-core 6) N-core))
    (vanishes-N-core :
      vanishes-auxiliary-ℂ L-core p-core α-core β γ-core N-core)
    where

    B-core : ℕ
    B-core =
      number-of-unknowns-auxiliary L-core *ℕ
      bound-coefficient-auxiliary U-core L-core (exp-ℕ N-core 6) N-core

    leq-B-core :
      (a b : Fin (succ-ℕ L-core)) → leq-ℕ (abs-ℤ (p-core a b)) B-core
    leq-B-core a b =
      transitive-leq-ℕ
        ( abs-ℤ (p-core a b))
        ( number-of-unknowns-auxiliary L-core *ℕ
          max-coefficient-auxiliary S L-core (exp-ℕ N-core 6) N-core)
        ( B-core)
        ( preserves-leq-right-mul-ℕ
          ( number-of-unknowns-auxiliary L-core)
          ( max-coefficient-auxiliary S L-core (exp-ℕ N-core 6) N-core)
          ( bound-coefficient-auxiliary U-core L-core (exp-ℕ N-core 6) N-core)
          ( leq-bound-coefficient-auxiliary α-core β γ-core S
            ( L-core)
            ( exp-ℕ N-core 6)
            ( N-core)))
        ( leq-max-coefficient-core a b)
```

### 外挿の繰り返し

$N \le M \le N^2$ なら $(\mathrm{II})_M$．

```agda
    vanishes-iterate-core :
      (M : ℕ) → leq-ℕ N-core M → leq-ℕ M (exp-ℕ N-core 2) →
      vanishes-auxiliary-ℂ L-core p-core α-core β γ-core M
    vanishes-iterate-core zero-ℕ N≤M M≤N² = ex-falso N≤M
    vanishes-iterate-core (succ-ℕ M) N≤M+1 M+1≤N² =
      rec-coproduct
        ( λ N≤M →
          extrapolation-step E H-E λ' β H-λ S c₀ H-c₀ Λ H-λΛ H-βΛ
            ( L-core)
            ( p-core)
            ( B-core)
            ( leq-B-core)
            ( M)
            ( bound-coefficient-auxiliary U-core L-core
              ( exp-ℕ (succ-ℕ M) 6)
              ( succ-ℕ M))
            ( leq-bound-coefficient-auxiliary α-core β γ-core S
              ( L-core)
              ( exp-ℕ (succ-ℕ M) 6)
              ( succ-ℕ M))
            ( pr1 (pr2 parameters-core) M N≤M
              ( le-leq-succ-ℕ M (exp-ℕ N-core 2) M+1≤N²))
            ( vanishes-iterate-core M N≤M
              ( transitive-leq-ℕ M (succ-ℕ M) (exp-ℕ N-core 2)
                ( M+1≤N²)
                ( succ-leq-ℕ M))))
        ( λ N=M+1 →
          tr
            ( vanishes-auxiliary-ℂ L-core p-core α-core β γ-core)
            ( N=M+1)
            ( vanishes-N-core))
        ( decide-leq-succ-ℕ N-core M N≤M+1)
```

### 結論

```agda
    leq-N-square-core : leq-ℕ N-core (exp-ℕ N-core 2)
    leq-N-square-core =
      transitive-leq-ℕ
        ( N-core)
        ( exp-ℕ N-core 1)
        ( exp-ℕ N-core 2)
        ( leq-mul-ℕ N₀ (exp-ℕ N-core 1))
        ( leq-eq-ℕ N-core (exp-ℕ N-core 1) (inv (left-unit-law-mul-ℕ N-core)))

    vanishes-zero-core :
      (t : ℕ) → le-ℕ t (number-of-unknowns-auxiliary L-core) →
      auxiliary-value-ℂ L-core p-core α-core β γ-core t 0 ＝ zero-ℂ
    vanishes-zero-core t t<n =
      vanishes-iterate-core
        ( exp-ℕ N-core 2)
        ( leq-N-square-core)
        ( refl-leq-ℕ (exp-ℕ N-core 2))
        ( t)
        ( 0)
        ( concatenate-le-leq-ℕ
          { t}
          { number-of-unknowns-auxiliary L-core}
          { exp-ℕ (exp-ℕ N-core 2) 6}
          ( t<n)
          ( tr
            ( leq-ℕ (number-of-unknowns-auxiliary L-core))
            ( exp-mul-ℕ N-core 2 6)
            ( pr2 (pr2 parameters-core))))
        ( le-is-nonzero-ℕ
          ( exp-ℕ N-core 2)
          ( is-nonzero-exp-ℕ N-core 2 (is-nonzero-succ-ℕ N₀)))

    empty-core : empty
    empty-core =
      pr2 (pr2 nonzero-core)
        ( conclusion-vandermonde L-core p-core α-core β γ-core H-β
          ( vanishes-zero-core)
          ( pr1 nonzero-core)
          ( pr1 (pr2 nonzero-core)))
```

### Siegel の補題を適用する

```agda
  empty-siegel-core : empty
  empty-siegel-core =
    rec-Σ
      ( λ p (nonzero-p , leq-p , vanishes-p) →
        empty-core p nonzero-p leq-p vanishes-p)
      ( siegel-auxiliary-ℂ α-core β γ-core S L-core (exp-ℕ N-core 6) N-core
        ( leq-one-exp-six-core)
        ( star)
        ( pr1 parameters-core))
```

## 核の定理

$E$ は指数函数，$\lambda \mathrel{\#} 0$，$\beta$ は有理数でなく，
$E(\lambda)$，$\beta$，$E(\beta\lambda)$ それぞれを根にもつ $0$ でない整数係数多項式が**具体的に**与えられているなら，矛盾．

$\Lambda$ は命題切断の中にしかないが，結論が `empty`（命題）なので取り出してよい．

```agda
opaque
  gelfond-core :
    (E : ℂ lzero → ℂ lzero) → is-exponential-function-ℂ E →
    (λ' β : ℂ lzero) → is-nonzero-ℂ λ' →
    ((q : ℚ) → ¬ (β ＝ complex-ℝ (real-ℚ q))) →
    (fα fβ fγ : integer-polynomial 1) →
    is-nonzero-integer-polynomial-one-variable fα →
    is-root-integer-polynomial-ℂ fα (E λ') →
    is-nonzero-integer-polynomial-one-variable fβ →
    is-root-integer-polynomial-ℂ fβ β →
    is-nonzero-integer-polynomial-one-variable fγ →
    is-root-integer-polynomial-ℂ fγ (E (mul-ℂ β λ')) →
    empty
  gelfond-core E H-E λ' β H-λ H-β fα fβ fγ Hfα Rα Hfβ Rβ Hfγ Rγ =
    rec-trunc-Prop
      ( empty-Prop)
      ( λ (Λ , H-λΛ , H-βΛ) →
        rec-Σ
          ( λ c₀ H-c₀ →
            rec-Σ
              ( empty-siegel-core E H-E λ' β H-λ H-β S c₀ H-c₀ Λ H-λΛ H-βΛ)
              ( parameters-gelfond
                ( dim-coordinate-system-ℂ S)
                ( max-denominator-coordinate-system-ℂ S)
                ( c₀)
                ( Λ)
                ( size-coordinate-system-ℂ S)))
          ( liouville-coordinate-system-ℂ 3 x S))
      ( exists-leq-real-ℕ-pair-ℝ (magnitude-ℂ λ') (magnitude-ℂ β))
    where
    x : Fin 3 → ℂ lzero
    x = triple-ℂ (E λ') β (E (mul-ℂ β λ'))

    S : coordinate-system-ℂ 3 x
    S =
      exists-coordinate-system-ℂ 3 x
        ( polynomial-triple fα fβ fγ)
        ( is-nonzero-polynomial-triple (E λ') β (E (mul-ℂ β λ')) fα fβ fγ
          Hfα Hfβ Hfγ)
        ( is-root-polynomial-triple (E λ') β (E (mul-ℂ β λ')) fα fβ fγ
          Rα Rβ Rγ)
```

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, §2.1 Thm 2.1.1 pp. 2.1–2.5（未確認）— 全体の流れ．
- 各補題（座標系，Liouville 定数，Siegel の補題，$A_0$ の上界，外挿，パラメータ，Vandermonde）を組み合わせる順序と，
  指数の勘定（$N = N_0 + 1$，$M$ の帰納法，$(L+1)^2 \le N^{12} = (N^2)^6$）は自前の構成．
- agda-unimath のソース（使った版は HTML 版のドキュメントに含まれている）：
  `elementary-number-theory/exponentiation-natural-numbers`（`exp-mul-ℕ`，`is-nonzero-exp-ℕ`），
  `elementary-number-theory/inequality-natural-numbers`（`decide-leq-succ-ℕ`，`leq-mul-ℕ`，`preserves-leq-right-mul-ℕ`），
  `elementary-number-theory/strict-inequality-natural-numbers`（`le-leq-succ-ℕ`，`concatenate-le-leq-ℕ`，`le-is-nonzero-ℕ`）．
