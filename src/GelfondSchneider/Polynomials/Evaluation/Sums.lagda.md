# 加法を保つ写像は有限和を保つ

可換半環 $R, S$ と，$0$ と和を保つ写像 $f : R \to S$ について，
有限列の和・有限型で添字付けた和を $f$ で写すと，各項を $f$ で写した和になる．

$$
f\Big(\sum_{i \in A} g(i)\Big) = \sum_{i \in A} f(g(i))
$$

$f$ が環準同型である必要はない（$0$ と和を保てばよい）．

補題は共通の層 `GelfondSchneider.Sums.Homomorphisms` に移した．
このモジュールは，これまでの名前のまま再び公開するだけである．

```agda
module GelfondSchneider.Polynomials.Evaluation.Sums where

open import GelfondSchneider.Sums.Homomorphisms public
  using
    ( preserves-sum-fin-sequence-additive-map-Commutative-Semiring
    ; preserves-sum-count-additive-map-Commutative-Semiring
    ; preserves-sum-finite-additive-map-Commutative-Semiring)
```

## 参考文献

- 出典は `GelfondSchneider.Sums.Homomorphisms` の `## 参考文献` 節を見る．
