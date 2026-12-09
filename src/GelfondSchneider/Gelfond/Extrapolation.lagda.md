# 外挿の一段

## 方針

$t_1 < (M+1)^6$，$h_1 < M+1$ を固定する．$n = (L+1)^2$，$\nu = M^7$．

1. **上界：** 補助函数の冪級数 `auxiliary-series-ℂ` を $K = L(1+\Lambda)$ で使い（$\lvert a+b\beta\rvert \le L + L\Lambda$），係数列 $F$ を得る．
   冪級数の評価 `schwarz-cauchy-series-ℂ` を $\zeta_h = h\lambda$（$h < M$．$\lambda \mathrel{\#} 0$ から互いに離れる），位数 $T = M^6$
   （$(\mathrm{II})_M$ と $F$ の値の式から），$\rho = M\Lambda$，$r = M\Lambda + 1$，$R = M^3$，
   $X = nB\,3^{KM^3}$，$w = h_1\lambda$ で使う．
   $\lvert F_{t_1}(h_1)\rvert (M^3 - M\Lambda)^\nu \le t_1!\, nB\,3^{KM^3}(2M\Lambda+1)^\nu$．
2. **下界：** $W = \sum_{a,b} p(a,b)\,w(t_1,h_1,a,b)$．`Gelfond.Siegel` で使った値の補題で
   $\mathrm{ev}(W) = D_{t_1,h_1}F_{t_1}(h_1)$，$\max\lvert W_l\rvert \le nBA$．
3. $D_{t_1,h_1} \le c^{T_1 + 2LM}$ と外挿の不等式から
   $\lvert\mathrm{ev}(W)\rvert(c_0(nBA+1))^{c_0} < 1$．Liouville 型の不等式で $\mathrm{ev}(W) = 0$，$D \ge 1$ で $F_{t_1}(h_1) = 0$．

各因子の対応は `extrapolation-inequality`（`Gelfond/Definitions`）の説明を見る．

証明の本体は補助モジュールにあり，このモジュールはそれをまとめて公開する．

| モジュール | 内容 |
|---|---|
| `Extrapolation/Arithmetic` | 自然数・実数・複素数の小さな補題 |
| `Extrapolation/LowerBound` | $W$，$\mathrm{ev}(W) = DF$，$\max\lvert W_l\rvert \le nBA$，$D \le c^{T_1+2LM}$ |
| `Extrapolation/Step` | 外挿の一段 `extrapolation-step` |

```agda
module GelfondSchneider.Gelfond.Extrapolation where
```

<details><summary>Imports</summary>

```agda
open import GelfondSchneider.Gelfond.Extrapolation.Step
  using (extrapolation-step)
  public
```

</details>

## 参考文献

- M. Waldschmidt, *Transcendence Methods*, §2.1 pp. 2.1–2.5（**未確認**）．
- 証明の組み立ては `Gelfond/Definitions` の `extrapolation-inequality` の説明に従った自前の構成．
  補助モジュールの出典はそれぞれのファイルの `## 参考文献` に書いた．
