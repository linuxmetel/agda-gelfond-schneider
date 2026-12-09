# ライセンスと第三者の成果物の表示

## このプロジェクト

このリポジトリのソース（`src/` の Agda のコードと文章，`tools/` のスクリプト，README などの文書）と，
そこから生成したページは，MIT License で提供する．本文は [LICENSE](LICENSE) にある．

## 第三者の成果物

HTML 版のドキュメント（`make html` の出力）には，次の第三者の成果物と，それから生成したページが含まれる．
どれも MIT License で，著作権表示と許諾表示を下のライセンス本文のとおり保持する．

### agda-unimath

- https://github.com/UniMath/agda-unimath（ウェブ版：https://unimath.github.io/agda-unimath/）
- Copyright (c) 2022 Egbert Maarten Rijke．MIT License．本文は [licenses/agda-unimath-LICENSE.md](licenses/agda-unimath-LICENSE.md) にある．
- HTML 版のドキュメントのうち，名前が `GelfondSchneider` で始まらないモジュールのページ（`foundation.*`，`real-numbers.*` など）は，
  agda-unimath のソースを Agda で HTML にしたものである．このプロジェクトの型検査に使った版から生成しており，内容は変更していない．
  <!-- AGDA_UNIMATH_VERSION -->

### Agda

- https://github.com/agda/agda
- Copyright (c) 2005-2026 remains with the authors．MIT License．本文は [licenses/Agda-LICENSE](licenses/Agda-LICENSE) にある．
- HTML 版のドキュメントの `Agda.css`（Agda の既定のスタイルシート）と `Agda.Primitive.html`（Agda に組み込まれたモジュール）は，Agda が出力したものである．

### KaTeX

- https://katex.org/（MIT License）
- 数式の表示のために，HTML 版のドキュメントがブラウザで CDN（jsDelivr）から読み込む．KaTeX のファイルそのものは配布物に含まれない．
