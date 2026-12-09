# 有限和・有限積の共通の層

有限和と有限積の補題をまとめた層．
有限和の形は unimath のもの（`sum-fin-sequence-type-Commutative-Ring`，`sum-fin-sequence-ℝ` など）に統一し，
添字は `Fin` に統一する．級数の部分和のための `sum-ℕ-Commutative-Ring` だけが例外である．

| モジュール | 内容 |
|---|---|
| `Sums.Homomorphisms` | 準同型・0 と和を保つ写像・実部と虚部・`int-ℕ` と和の交換 |
| `Sums.Reindexing` | `Fin m × Fin n ≃ Fin (m *ℕ n)` に沿った Fubini，二重和の順序の交換，零での延長 |
| `Sums.NaturalIndexed` | 自然数で添字づけた和 `sum-ℕ-Commutative-Ring` と，その性質・二重和 |
| `Sums.Inequalities` | 実数・複素数・整数・自然数の和の不等式 |
| `Sums.Products` | 可換環での有限積（定数列の積は冪，零因子） |

和の補題は，まずこの層で探す．

```agda
module GelfondSchneider.Sums where

open import GelfondSchneider.Sums.Homomorphisms public
open import GelfondSchneider.Sums.Reindexing public
open import GelfondSchneider.Sums.NaturalIndexed public
open import GelfondSchneider.Sums.Inequalities public
open import GelfondSchneider.Sums.Products public
```

## 参考文献

- このモジュールは各モジュールを読み込むだけで，定義を持たない．出典は各モジュールの `## 参考文献` 節を見る．
