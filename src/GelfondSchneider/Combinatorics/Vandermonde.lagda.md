# Vandermonde 型の一意性

Heyting field $F$ の中で，互いに離れている（アパートな）点 $w_0, \ldots, w_{N-1}$ について，

$$
\sum_{j < N} c_j\, w_j^{\,t} = 0 \quad (t = 0, \ldots, N-1)
$$

なら $c = 0$ である．Vandermonde 行列式 $\prod_{i<j}(w_j - w_i)$ が可逆であることに対応する．

段階 A の結論（`GelfondSchneider.Gelfond.Conclusion`）で，節点 $a + b\beta$ が互いに離れていることから
補助函数の係数 $p(a,b)$ が $0$ であることを導くのに使う（STRUCTURE.md §4.2）．

方針：行列式も Lagrange 補間も使わず，$N$ についての帰納法で節点を 1 つずつ消去する．

$w_* = w_N$（最後の節点）とし，$j < N$ について $c'_j = c_j (w_j - w_*)$ とおくと，各 $k$ について

$$
\sum_{j < N} c'_j\, w_j^{\,k}
= \sum_{j \le N} c_j\, w_j^{\,k+1} + (-w_*) \sum_{j \le N} c_j\, w_j^{\,k}
$$

が成り立つ（$j = N$ の項は $w_* - w_* = 0$ で消える）．$k < N$ なら右辺の 2 つの和はどちらも仮定から $0$ なので，
帰納法の仮定から $c'_j = 0$．$w_j - w_*$ は可逆（節点が離れている）なので $c_j = 0$ $(j < N)$．
最後に $t = 0$ の式 $\sum_j c_j = 0$ から $c_N = 0$．

構成的な注意：$c_j = 0$ は $c_j = (c_j u) u^{-1}$ という等式変形だけで出るので，場合分けは要らない．

```agda
module GelfondSchneider.Combinatorics.Vandermonde where
```

<details><summary>Imports</summary>

```agda
open import foundation.universe-levels
open import foundation.identity-types
open import foundation.action-on-identifications-functions
open import foundation.transport-along-identifications
open import foundation.function-types
open import foundation.unit-type
open import foundation.coproduct-types
open import foundation.equality-coproduct-types
open import foundation.negation

open import elementary-number-theory.natural-numbers

open import commutative-algebra.commutative-rings
open import commutative-algebra.heyting-fields
open import commutative-algebra.invertible-elements-commutative-rings
open import commutative-algebra.powers-of-elements-commutative-rings
open import commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings

open import univalent-combinatorics.standard-finite-types
```

</details>

## 補題

```agda
module _
  {l : Level} (F : Heyting-Field l)
  where

  private
    R : Commutative-Ring l
    R = commutative-ring-Heyting-Field F
```

### 可逆元を掛けて 0 なら 0

```agda
  is-zero-is-zero-mul-invertible-Heyting-Field :
    (x u : type-Heyting-Field F) →
    is-invertible-element-Heyting-Field F u →
    mul-Heyting-Field F x u ＝ zero-Heyting-Field F →
    x ＝ zero-Heyting-Field F
  is-zero-is-zero-mul-invertible-Heyting-Field x u H p =
    equational-reasoning
      x
      ＝ mul-Commutative-Ring R x (one-Commutative-Ring R)
        by inv (right-unit-law-mul-Commutative-Ring R x)
      ＝ mul-Commutative-Ring R x
          ( mul-Commutative-Ring R u
            ( inv-is-invertible-element-Commutative-Ring R H))
        by
          ap
            ( mul-Commutative-Ring R x)
            ( inv (is-right-inverse-inv-is-invertible-element-Commutative-Ring R H))
      ＝ mul-Commutative-Ring R
          ( mul-Commutative-Ring R x u)
          ( inv-is-invertible-element-Commutative-Ring R H)
        by inv (associative-mul-Commutative-Ring R x u _)
      ＝ mul-Commutative-Ring R
          ( zero-Commutative-Ring R)
          ( inv-is-invertible-element-Commutative-Ring R H)
        by ap (λ z → mul-Commutative-Ring R z _) p
      ＝ zero-Commutative-Ring R
        by left-zero-law-mul-Commutative-Ring R _
```

### 冪和

$\sum_{j<N} c_j w_j^{\,k}$．`vandermonde-uniqueness-Heyting-Field` の仮定の和と定義上同じもの．

```agda
  power-sum-Heyting-Field :
    (N : ℕ) (w c : Fin N → type-Heyting-Field F) (k : ℕ) →
    type-Heyting-Field F
  power-sum-Heyting-Field N w c k =
    sum-fin-sequence-type-Commutative-Ring R N
      ( λ j → mul-Heyting-Field F (c j) (power-Commutative-Ring R k (w j)))
```

### 1 項ごとの等式

$c (x - a) x^k = c x^{k+1} + (-a)(c x^k)$．

```agda
  vandermonde-step-term-Heyting-Field :
    (a x y : type-Heyting-Field F) (k : ℕ) →
    mul-Heyting-Field F
      ( mul-Heyting-Field F y (diff-Heyting-Field F x a))
      ( power-Commutative-Ring R k x) ＝
    add-Heyting-Field F
      ( mul-Heyting-Field F y (power-Commutative-Ring R (succ-ℕ k) x))
      ( mul-Heyting-Field F
        ( neg-Heyting-Field F a)
        ( mul-Heyting-Field F y (power-Commutative-Ring R k x)))
  vandermonde-step-term-Heyting-Field a x y k =
    equational-reasoning
      mul-Heyting-Field F
        ( mul-Heyting-Field F y (diff-Heyting-Field F x a))
        ( power-Commutative-Ring R k x)
      ＝ mul-Heyting-Field F y
          ( mul-Heyting-Field F
            ( diff-Heyting-Field F x a)
            ( power-Commutative-Ring R k x))
        by associative-mul-Heyting-Field F y _ _
      ＝ mul-Heyting-Field F y
          ( diff-Heyting-Field F
            ( mul-Heyting-Field F x (power-Commutative-Ring R k x))
            ( mul-Heyting-Field F a (power-Commutative-Ring R k x)))
        by
          ap
            ( mul-Heyting-Field F y)
            ( right-distributive-mul-diff-Heyting-Field F x a _)
      ＝ diff-Heyting-Field F
          ( mul-Heyting-Field F y
            ( mul-Heyting-Field F x (power-Commutative-Ring R k x)))
          ( mul-Heyting-Field F y
            ( mul-Heyting-Field F a (power-Commutative-Ring R k x)))
        by left-distributive-mul-diff-Heyting-Field F y _ _
      ＝ add-Heyting-Field F
          ( mul-Heyting-Field F y (power-Commutative-Ring R (succ-ℕ k) x))
          ( mul-Heyting-Field F
            ( neg-Heyting-Field F a)
            ( mul-Heyting-Field F y (power-Commutative-Ring R k x)))
        by
          ap-add-Heyting-Field F
            ( ap
              ( mul-Heyting-Field F y)
              ( ( commutative-mul-Heyting-Field F x _) ∙
                ( inv (power-succ-Commutative-Ring R k x))))
            ( ( ap
                ( neg-Heyting-Field F)
                ( left-swap-mul-Commutative-Ring R y a _)) ∙
              ( inv (left-negative-law-mul-Commutative-Ring R a _)))
```

### 消去の 1 段

$k$ 次と $k+1$ 次の冪和が $0$ なら，$\sum_j c_j (w_j - a) w_j^{\,k} = 0$．

```agda
  is-zero-sum-vandermonde-step-Heyting-Field :
    (N : ℕ) (w c : Fin N → type-Heyting-Field F)
    (a : type-Heyting-Field F) (k : ℕ) →
    power-sum-Heyting-Field N w c (succ-ℕ k) ＝ zero-Heyting-Field F →
    power-sum-Heyting-Field N w c k ＝ zero-Heyting-Field F →
    sum-fin-sequence-type-Commutative-Ring R N
      ( λ j →
        mul-Heyting-Field F
          ( mul-Heyting-Field F (c j) (diff-Heyting-Field F (w j) a))
          ( power-Commutative-Ring R k (w j))) ＝
    zero-Heyting-Field F
  is-zero-sum-vandermonde-step-Heyting-Field N w c a k p q =
    equational-reasoning
      sum-fin-sequence-type-Commutative-Ring R N
        ( λ j →
          mul-Heyting-Field F
            ( mul-Heyting-Field F (c j) (diff-Heyting-Field F (w j) a))
            ( power-Commutative-Ring R k (w j)))
      ＝ sum-fin-sequence-type-Commutative-Ring R N
          ( λ j →
            add-Heyting-Field F
              ( mul-Heyting-Field F (c j)
                ( power-Commutative-Ring R (succ-ℕ k) (w j)))
              ( mul-Heyting-Field F
                ( neg-Heyting-Field F a)
                ( mul-Heyting-Field F (c j)
                  ( power-Commutative-Ring R k (w j)))))
        by
          htpy-sum-fin-sequence-type-Commutative-Ring R N
            ( λ j → vandermonde-step-term-Heyting-Field a (w j) (c j) k)
      ＝ add-Heyting-Field F
          ( power-sum-Heyting-Field N w c (succ-ℕ k))
          ( sum-fin-sequence-type-Commutative-Ring R N
            ( λ j →
              mul-Heyting-Field F
                ( neg-Heyting-Field F a)
                ( mul-Heyting-Field F (c j)
                  ( power-Commutative-Ring R k (w j)))))
        by inv (interchange-add-sum-fin-sequence-type-Commutative-Ring R N _ _)
      ＝ add-Heyting-Field F
          ( power-sum-Heyting-Field N w c (succ-ℕ k))
          ( mul-Heyting-Field F
            ( neg-Heyting-Field F a)
            ( power-sum-Heyting-Field N w c k))
        by
          ap
            ( add-Heyting-Field F _)
            ( inv
              ( left-distributive-mul-sum-fin-sequence-type-Commutative-Ring
                R N (neg-Heyting-Field F a) _))
      ＝ add-Heyting-Field F
          ( zero-Heyting-Field F)
          ( mul-Heyting-Field F
            ( neg-Heyting-Field F a)
            ( zero-Heyting-Field F))
        by ap-add-Heyting-Field F p (ap (mul-Heyting-Field F _) q)
      ＝ zero-Heyting-Field F
        by
          ( left-unit-law-add-Commutative-Ring R _) ∙
          ( right-zero-law-mul-Commutative-Ring R _)
```

## Vandermonde 型の一意性

```agda
  vandermonde-uniqueness-Heyting-Field :
    (N : ℕ) (w c : Fin N → type-Heyting-Field F) →
    ( (i j : Fin N) → ¬ (i ＝ j) → apart-Heyting-Field F (w i) (w j)) →
    ( (t : Fin N) →
      sum-fin-sequence-type-Commutative-Ring
        ( commutative-ring-Heyting-Field F)
        ( N)
        ( λ j →
          mul-Heyting-Field F
            ( c j)
            ( power-Commutative-Ring
              ( commutative-ring-Heyting-Field F)
              ( nat-Fin N t)
              ( w j))) ＝
      zero-Heyting-Field F) →
    (j : Fin N) → c j ＝ zero-Heyting-Field F
  vandermonde-uniqueness-Heyting-Field zero-ℕ w c A H ()
  vandermonde-uniqueness-Heyting-Field (succ-ℕ N) w c A H = is-zero-c
    where
    w* : type-Heyting-Field F
    w* = w (inr star)

    c* : type-Heyting-Field F
    c* = c (inr star)

    c' : Fin N → type-Heyting-Field F
    c' j = mul-Heyting-Field F (c (inl j)) (diff-Heyting-Field F (w (inl j)) w*)

    A' :
      (i j : Fin N) → ¬ (i ＝ j) →
      apart-Heyting-Field F (w (inl i)) (w (inl j))
    A' i j n = A (inl i) (inl j) (λ e → n (is-injective-inl-Fin N e))

    H' :
      (t : Fin N) →
      power-sum-Heyting-Field N (w ∘ inl) c' (nat-Fin N t) ＝
      zero-Heyting-Field F
    H' t =
      ( inv (right-unit-law-add-Commutative-Ring R _)) ∙
      ( ( inv
          ( cons-sum-fin-sequence-type-Commutative-Ring R N
            ( λ j →
              mul-Heyting-Field F
                ( mul-Heyting-Field F (c j) (diff-Heyting-Field F (w j) w*))
                ( power-Commutative-Ring R (nat-Fin N t) (w j)))
            ( ( ap
                ( λ z →
                  mul-Heyting-Field F z
                    ( power-Commutative-Ring R (nat-Fin N t) w*))
                ( ( ap
                    ( mul-Heyting-Field F c*)
                    ( right-inverse-law-add-Heyting-Field F w*)) ∙
                  ( right-zero-law-mul-Commutative-Ring R c*))) ∙
              ( left-zero-law-mul-Commutative-Ring R _)))) ∙
        ( is-zero-sum-vandermonde-step-Heyting-Field (succ-ℕ N) w c w*
          ( nat-Fin N t)
          ( tr
            ( λ m →
              power-sum-Heyting-Field (succ-ℕ N) w c m ＝ zero-Heyting-Field F)
            ( nat-inr-Fin N t)
            ( H (inr-Fin N t)))
          ( H (inl t))))

    is-zero-c' : (j : Fin N) → c' j ＝ zero-Heyting-Field F
    is-zero-c' = vandermonde-uniqueness-Heyting-Field N (w ∘ inl) c' A' H'

    is-zero-c-inl : (j : Fin N) → c (inl j) ＝ zero-Heyting-Field F
    is-zero-c-inl j =
      is-zero-is-zero-mul-invertible-Heyting-Field
        ( c (inl j))
        ( diff-Heyting-Field F (w (inl j)) w*)
        ( A (inl j) (inr star) neq-inl-inr)
        ( is-zero-c' j)

    H0 :
      power-sum-Heyting-Field (succ-ℕ N) w c 0 ＝ zero-Heyting-Field F
    H0 =
      tr
        ( λ m →
          power-sum-Heyting-Field (succ-ℕ N) w c m ＝ zero-Heyting-Field F)
        ( is-zero-nat-zero-Fin {N})
        ( H (zero-Fin N))

    is-zero-c : (j : Fin (succ-ℕ N)) → c j ＝ zero-Heyting-Field F
    is-zero-c (inl j) = is-zero-c-inl j
    is-zero-c (inr star) =
      ( inv (left-unit-law-add-Commutative-Ring R c*)) ∙
      ( ( ap
          ( λ z → add-Heyting-Field F z c*)
          ( inv
            ( ( htpy-sum-fin-sequence-type-Commutative-Ring R N
                ( λ j →
                  ( ap (λ z → mul-Heyting-Field F z _) (is-zero-c-inl j)) ∙
                  ( left-zero-law-mul-Commutative-Ring R _))) ∙
              ( sum-zero-fin-sequence-type-Commutative-Ring R N)))) ∙
        ( ( inv
            ( cons-sum-fin-sequence-type-Commutative-Ring R N
              ( λ j →
                mul-Heyting-Field F (c j) (power-Commutative-Ring R 0 (w j)))
              ( right-unit-law-mul-Commutative-Ring R c*))) ∙
          ( H0)))
```

```agda
vandermonde-uniqueness :
  {l : Level} (F : Heyting-Field l)
  (N : ℕ) (w c : Fin N → type-Heyting-Field F) →
  ( (i j : Fin N) → ¬ (i ＝ j) → apart-Heyting-Field F (w i) (w j)) →
  ( (t : Fin N) →
    sum-fin-sequence-type-Commutative-Ring
      ( commutative-ring-Heyting-Field F)
      ( N)
      ( λ j →
        mul-Heyting-Field F
          ( c j)
          ( power-Commutative-Ring
            ( commutative-ring-Heyting-Field F)
            ( nat-Fin N t)
            ( w j))) ＝
    zero-Heyting-Field F) →
  (j : Fin N) → c j ＝ zero-Heyting-Field F
vandermonde-uniqueness = vandermonde-uniqueness-Heyting-Field
```

## 参考文献

- 自前の構成で，特定の文献には依っていない（最後の節点を消去する帰納法．Vandermonde 行列式の計算でよく使われる「各行から $w_*$ 倍した前の行を引く」操作を，行列式を使わずに一意性の形で書いたもの）．
- agda-unimath, *Heyting fields*,
  https://unimath.github.io/agda-unimath/commutative-algebra.heyting-fields.html
  — `apart-Heyting-Field`（$x - y$ が可逆であること）．定義はソース `commutative-algebra/heyting-fields.lagda.md` で確認した．
- agda-unimath, *Sums of finite sequences of elements in commutative rings*,
  https://unimath.github.io/agda-unimath/commutative-algebra.sums-of-finite-sequences-of-elements-commutative-rings.html
  — `cons-sum-…`，`interchange-add-sum-…`，`left-distributive-mul-sum-…` など（`is-zero-sum-vandermonde-step-Heyting-Field` と `vandermonde-uniqueness-Heyting-Field` で使用）．
- Vandermonde 行列式の公式 $\det(w_j^{\,i}) = \prod_{i<j}(w_j - w_i)$ は標準的なもの（未確認：参照する教科書の箇所は未確認）．
