# 複素指数函数：存在・一意性・加法公式

三つの性質の証明は互いに独立なので，別々のファイルに分けてある．
このファイルはそれらをまとめて再公開するだけで，証明は書かない．

| ファイル | 補題 |
|---|---|
| `Exponential/Existence` | `exists-exponential-function-ℂ` |
| `Exponential/Uniqueness` | `unique-exponential-function-ℂ` |
| `Exponential/Addition` | `add-exponential-function-ℂ` |

```agda
module GelfondSchneider.Analysis.Exponential where
```

```agda
open import GelfondSchneider.Analysis.Exponential.Existence public
open import GelfondSchneider.Analysis.Exponential.Uniqueness public
open import GelfondSchneider.Analysis.Exponential.Addition public
```

## 参考文献

（このファイルは再公開のみ．各ファイルを参照）
