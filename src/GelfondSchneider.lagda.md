# Gelfond–Schneider の定理の構成的形式化

すべてのモジュールを import する索引．`agda src/GelfondSchneider.lagda.md` で全体を型検査し，
HTML もここから生成する．全体の構造は `STRUCTURE.md` にある．

```agda
module GelfondSchneider where
```

## 主定理

```agda
open import GelfondSchneider.Theorem
open import GelfondSchneider.StrongTheorem
```

## 定義

```agda
open import GelfondSchneider.Polynomials.MapCoefficients
open import GelfondSchneider.Polynomials.Multivariate
open import GelfondSchneider.Transcendence.Definitions
open import GelfondSchneider.Analysis.Exponential.Definitions
open import GelfondSchneider.Series.Definitions
open import GelfondSchneider.Gelfond.Definitions
open import GelfondSchneider.Gelfond.Approximate.Definitions
```

## 共通の補題（和・積，複素数の絶対値）

```agda
open import GelfondSchneider.Sums
open import GelfondSchneider.Analysis.Magnitude
```

## 多項式と超越性

```agda
open import GelfondSchneider.Polynomials.DecidableEquality
open import GelfondSchneider.Polynomials.Evaluation
open import GelfondSchneider.Transcendence.Basic
open import GelfondSchneider.Transcendence.Homomorphisms
open import GelfondSchneider.Transcendence.Complex
```

## 指数函数，Siegel の補題，Vandermonde 型の一意性

```agda
open import GelfondSchneider.Analysis.Exponential
open import GelfondSchneider.Combinatorics.Siegel
open import GelfondSchneider.Combinatorics.Vandermonde
```

## Gelfond の方法（段階 A）

```agda
open import GelfondSchneider.Gelfond.CoordinateArithmetic
open import GelfondSchneider.Gelfond.Coordinates
open import GelfondSchneider.Gelfond.Liouville
open import GelfondSchneider.Gelfond.Siegel
open import GelfondSchneider.Gelfond.AuxiliarySeries
open import GelfondSchneider.Gelfond.Schwarz
open import GelfondSchneider.Gelfond.Extrapolation
open import GelfondSchneider.Gelfond.Parameters
open import GelfondSchneider.Gelfond.Conclusion
open import GelfondSchneider.Gelfond.Core
```

## 近似座標系による Gelfond の方法（段階 B）

```agda
open import GelfondSchneider.Gelfond.Approximate.CoordinateData
open import GelfondSchneider.Gelfond.Approximate.SingleCoordinates
open import GelfondSchneider.Gelfond.Approximate.Coordinates
open import GelfondSchneider.Gelfond.Approximate.Errors
open import GelfondSchneider.Gelfond.Approximate.SmallRoots
open import GelfondSchneider.Gelfond.Approximate.Liouville
open import GelfondSchneider.Gelfond.Approximate.Siegel
open import GelfondSchneider.Gelfond.Approximate.Schwarz
open import GelfondSchneider.Gelfond.Approximate.Extrapolation
open import GelfondSchneider.Gelfond.Approximate.VanishingAtZero
open import GelfondSchneider.Gelfond.Approximate.Precision
open import GelfondSchneider.Gelfond.Approximate.Core
```
