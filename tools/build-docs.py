#!/usr/bin/env python3
"""ブラウザで読める HTML のドキュメントを docs/ に作る．

`agda --html --html-highlight=code` は，文芸的 Agda（.lagda.md）を，コード部分だけを
HTML にした Markdown（.md）として出力する．このスクリプトは次のことをする．

- Agda の出力の .md を .html に変換する（このプロジェクトと agda-unimath の全モジュール）．
- README.md・OUTLINE.md・STRUCTURE.md・NOTICE.md を index.html・outline.html・
  structure.html・licenses.html にする．
- ライセンスの本文を docs/ に置き，各ページの末尾にライセンスを表示する．
- 文中のモジュール名（`real-numbers/foo`，`Gelfond.Core` など）と，agda-unimath の
  ウェブ版へのリンクを，docs の中の同じ版のページへのリンクにする．

数式（$…$）は KaTeX（CDN）で表示する．

使い方: python3 tools/build-docs.py _build/html docs
"""
import html
import os
import pathlib
import re
import shutil
import sys

import markdown
from markdown.extensions.toc import slugify_unicode

ROOT = pathlib.Path(__file__).resolve().parent.parent
MAIN = "GelfondSchneider"

# リポジトリの Markdown 文書 → docs での名前
PAGES = {
    "README.md": "index.html",
    "OUTLINE.md": "outline.html",
    "STRUCTURE.md": "structure.html",
    "NOTICE.md": "licenses.html",
}
# ライセンスの本文 → licenses.html の中のアンカー（見出し）
TEXTS = {
    "LICENSE": ("license-this-project", "このプロジェクト"),
    "licenses/agda-unimath-LICENSE.md": ("license-agda-unimath", "agda-unimath"),
    "licenses/Agda-LICENSE": ("license-agda", "Agda"),
}
LICENSE_PAGE = "licenses.html"

TEMPLATE = """<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<link rel="stylesheet" href="Agda.css">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body, {{delimiters: [
    {{left: '$$', right: '$$', display: true}},
    {{left: '$', right: '$', display: false}}], ignoredTags: ['pre', 'code', 'script']}});"></script>
<style>
body {{ max-width: 60rem; margin: 2rem auto; padding: 0 1rem;
       font-family: system-ui, "Noto Sans CJK JP", sans-serif; line-height: 1.7; }}
pre.Agda {{ overflow-x: auto; background: #fafafa; padding: .6rem; border-radius: 4px;
           font-family: "JuliaMono", "DejaVu Sans Mono", monospace; line-height: 1.4; }}
pre:not(.Agda) {{ overflow-x: auto; background: #f4f4f4; padding: .6rem; border-radius: 4px; }}
table {{ border-collapse: collapse; }}
th, td {{ border: 1px solid #ccc; padding: .2rem .5rem; vertical-align: top; }}
nav.top {{ font-size: .9rem; margin-bottom: 1.5rem; padding-bottom: .5rem; border-bottom: 1px solid #ddd;
           display: flex; flex-wrap: wrap; gap: .3rem .8rem; align-items: baseline; }}
nav.top .repo {{ margin-left: auto; display: inline-flex; align-items: center; gap: .3rem; }}
nav.top .repo svg {{ width: 1.1em; height: 1.1em; fill: currentColor; }}
footer {{ font-size: .85rem; color: #555; margin-top: 3rem; padding-top: .5rem; border-top: 1px solid #ddd; }}
</style>
</head>
<body>
<nav class="top"><a href="index.html">トップ</a>
<a href="outline.html">証明のアウトライン</a>
<a href="structure.html">全体の構造</a>
<a href="GelfondSchneider.Theorem.html">主定理（否定形）</a>
<a href="GelfondSchneider.StrongTheorem.html">主定理（肯定形）</a>
<a href="GelfondSchneider.html">全モジュール</a>{repo}</nav>
{body}
<footer>{footer}</footer>
</body>
</html>
"""

FOOTER_OWN = ('Gelfond–Schneider の定理の構成的形式化．'
              '<a href="licenses.html#license-this-project">MIT License</a>．'
              '第三者の成果物については <a href="licenses.html">ライセンスと表示</a> を参照．')
FOOTER_UNIMATH = ('このページは <a href="https://github.com/UniMath/agda-unimath">agda-unimath</a> のソースを '
                  'Agda で HTML にしたものである（Copyright (c) 2022 Egbert Maarten Rijke，'
                  '<a href="licenses.html#license-agda-unimath">MIT License</a>）．'
                  '<a href="licenses.html">ライセンスと表示</a> を参照．')

PRE = re.compile(r'<pre class="Agda">.*?</pre>', re.S)
MATH = re.compile(r"\$\$.+?\$\$|\$[^$\n]+?\$", re.S)
URL = re.compile(r"(?<![(<\"'])\bhttps?://[^\s)<>（）、，．`]+")
ITEM = re.compile(r"^(>\s?)*\s*([-*+]|\d+\.)\s")
FENCE = re.compile(r"^\s*```")


def add_blank_before_lists(text: str) -> str:
    """python-markdown は段落の直後の箇条書きを認めないので，間に空行を入れる．"""
    out, in_fence = [], False
    for line in text.split("\n"):
        if FENCE.match(line):
            in_fence = not in_fence
        if out and not in_fence and ITEM.match(line):
            prev = out[-1]
            prefix = re.match(r"^(>\s?)*", line).group(0)
            if prev.strip(" >") and not ITEM.match(prev) and not prev.startswith(("    ", "\t")):
                out.append(prefix.rstrip())
        out.append(line)
    return "\n".join(out)


def is_own(module: str) -> bool:
    return module == MAIN or module.startswith(MAIN + ".")


def dir_page(directory: str) -> str:
    return f"dir.{directory}"


class Site:
    def __init__(self, src: pathlib.Path):
        # docs にあるモジュールのページの名前（拡張子なし）と題名
        self.pages = {p.stem for p in src.iterdir() if p.suffix in (".md", ".html")}
        self.titles = {}
        # 定義名 → それを定義しているモジュール（Agda の出力の名前のアンカーから）
        defined = {}
        for p in src.glob("*.md"):
            text = p.read_text(encoding="utf-8")
            m = re.search(r"^#\s+(.+)$", text, re.M)
            self.titles[p.stem] = m.group(1).strip() if m else p.stem
            for name in set(re.findall(r'<a id="([^"0-9][^"]*)"></a>', text)):
                defined.setdefault(html.unescape(name), set()).add(p.stem)
        self.definitions = {}
        for name, mods in defined.items():
            own = {m for m in mods if is_own(m)}
            cands = own or mods
            if len(cands) == 1:  # 曖昧な名前にはリンクしない
                self.definitions[name] = next(iter(cands))
        # このプロジェクトのディレクトリ（GelfondSchneider.Polynomials など）
        self.dirs = set()
        for page in self.pages:
            if is_own(page):
                parts = page.split(".")
                for i in range(2, len(parts)):
                    self.dirs.add(".".join(parts[:i]))

    def module_page(self, name: str):
        """モジュール名・ディレクトリ名らしい文字列を，docs の中のページの名前にする．"""
        name = name.strip()
        is_dir = name.endswith("/")
        name = re.sub(r"\.(lagda\.md|md|html)$", "", name.rstrip("/")).replace("/", ".")
        for cand in (name, f"{MAIN}.{name}"):
            if is_dir and cand in self.dirs:
                return dir_page(cand)
            if not is_dir and cand in self.pages:
                return cand
        return None

    def link_code(self, body: str) -> str:
        """<code>モジュール名</code>，<code>定義名</code> をそのページへのリンクにする．
        すでにリンクの中なら何もしない．"""

        def fix(m):
            if m.group(1):
                return m.group(0)
            text = html.unescape(m.group(2))
            page = self.module_page(text)
            if page is not None:
                return f'<a href="{page}.html"><code>{m.group(2)}</code></a>'
            module = self.definitions.get(text)
            if module is not None:
                # Agda の出力と同じく，' はそのまま書く
                anchor = html.escape(text, quote=False).replace('"', "&quot;")
                return f'<a href="{module}.html#{anchor}"><code>{m.group(2)}</code></a>'
            return m.group(0)

        return re.sub(r'(<a [^>]*>)?<code>([^<]+)</code>', fix, body)

    def directory_index(self, directory: str) -> str:
        """ディレクトリの下のモジュールを並べたページの本文．"""
        path = directory.replace(".", "/") + "/"
        lines = [f"<h1>{html.escape(path)}</h1>",
                 f"<p><code>src/{html.escape(path)}</code> の下のモジュール．</p>", "<ul>"]
        pages = sorted(p for p in self.pages if p.startswith(directory + "."))
        if directory in self.pages:
            pages.insert(0, directory)
        for page in pages:
            depth = max(page.count(".") - directory.count(".") - 1, 0)
            title = re.sub(r"`([^`]+)`", r"<code>\1</code>",
                           html.escape(self.titles.get(page, ""), quote=False))
            lines.append(f'<li style="margin-left: {depth * 1.5}em">'
                         f'<a href="{page}.html"><code>{page}</code></a>：{title}</li>')
        lines.append("</ul>")
        return "\n".join(lines)

    def rewrite_links(self, body: str) -> str:
        """リポジトリの中のファイルと，agda-unimath のウェブ版へのリンクを docs の中に付け替える．"""

        def fix(m):
            url = m.group(1)
            path, _, frag = url.partition("#")
            path = re.sub(r"^\./", "", path)
            web = re.match(r"https://unimath\.github\.io/agda-unimath/([^/]+)\.html$", path)
            if path in PAGES:
                new = PAGES[path]
            elif path in TEXTS:
                new, frag = LICENSE_PAGE, TEXTS[path][0]
            elif path.startswith("src/") and path.endswith(".lagda.md"):
                new = path[len("src/"):-len(".lagda.md")].replace("/", ".") + ".html"
            elif web and web.group(1) in self.pages:
                new = web.group(1) + ".html"
            elif re.fullmatch(r"[A-Za-z][\w.\-]*\.md", path):
                # agda-unimath の文章のモジュール間リンク（foo.bar.md）
                stem = path[:-3]
                new = (stem + ".html" if stem in self.pages
                       else f"https://unimath.github.io/agda-unimath/{stem}.html")
            else:
                return m.group(0)
            return f'href="{new}{"#" + frag if frag else ""}"'

        return re.sub(r'href="([^"]+)"', fix, body)

    def render(self, text: str) -> str:
        """Markdown を HTML にする．Agda のコードと数式は Markdown として解釈させない．"""
        saved = []

        def stash(s):
            saved.append(s)
            return f"\x00{len(saved) - 1}\x00"

        text = PRE.sub(lambda m: "\n\n" + stash(m.group(0)) + "\n\n", text)
        # agda-unimath の文章で使われる mdBook のマクロ
        text = re.sub(r'\{\{#concept "([^"]+)"[^}]*\}\}', r"**\1**", text)
        text = re.sub(r"\{\{#(?:cite|reference) ([^}]+)\}\}", r"[\1]", text)
        text = re.sub(r"\{\{#(bibliography|include|module)[^}]*\}\}", "", text)
        # コードスパン・コードブロックの中は数式・URL として扱わない
        parts = re.split(r"(```.*?```|`[^`\n]*`)", text, flags=re.S)
        for i in range(0, len(parts), 2):
            parts[i] = MATH.sub(lambda m: stash(html.escape(m.group(0), quote=False)), parts[i])
            parts[i] = URL.sub(lambda m: f"<{m.group(0)}>", parts[i])
        text = add_blank_before_lists("".join(parts))
        body = markdown.markdown(
            text, extensions=["tables", "fenced_code", "md_in_html", "attr_list", "toc"],
            extension_configs={"toc": {"slugify": slugify_unicode}})
        body = re.sub(r"<p>\s*(\x00\d+\x00)\s*</p>", r"\1", body)
        body = self.rewrite_links(self.link_code(body))
        return re.sub(r"\x00(\d+)\x00", lambda m: saved[int(m.group(1))], body)


def title_of(text: str, default: str) -> str:
    m = re.search(r"^#\s+(.+)$", text, re.M)
    return html.escape(m.group(1).strip() if m else default)


GITHUB_ICON = (
    '<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 '
    '5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13'
    '-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2'
    '-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 '
    '2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 '
    '3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 '
    '0016 8c0-4.42-3.58-8-8-8z"/></svg>')


def repo_url() -> str:
    """GitHub のリポジトリの URL．環境変数 REPO_URL，なければ git のリモート origin から決める．"""
    url = os.environ.get("REPO_URL", "").strip()
    if not url:
        try:
            config = (ROOT / ".git" / "config").read_text()
            m = re.search(r'\[remote "origin"\][^\[]*?url\s*=\s*(\S+)', config)
            url = m.group(1) if m else ""
        except OSError:
            url = ""
    m = re.match(r"git@github\.com:(.+)$", url)
    if m:
        url = "https://github.com/" + m.group(1)
    return re.sub(r"\.git$", "", url)


def unimath_version() -> str:
    """登録されている agda-unimath の git のコミットを，分かれば返す．"""
    agda_dir = pathlib.Path(os.environ.get("AGDA_DIR", pathlib.Path.home() / ".agda"))
    try:
        for line in (agda_dir / "libraries").read_text().splitlines():
            line = line.strip()
            if not line.endswith("agda-unimath.agda-lib"):
                continue
            git = pathlib.Path(os.path.expanduser(line)).parent / ".git"
            head = (git / "HEAD").read_text().strip()
            if not head.startswith("ref: "):
                return head
            ref = head[5:]
            if (git / ref).exists():
                return (git / ref).read_text().strip()
            for l in (git / "packed-refs").read_text().splitlines():
                if l.endswith(" " + ref):
                    return l.split()[0]
    except OSError:
        pass
    return ""


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    site = Site(src)
    url = repo_url()
    repo = (f'<a class="repo" href="{html.escape(url)}">{GITHUB_ICON}GitHub</a>' if url else "")

    count = 0
    for p in sorted(src.iterdir()):
        if p.suffix == ".md":
            text = p.read_text(encoding="utf-8")
            own = p.stem == MAIN or p.stem.startswith(MAIN + ".")
            page = TEMPLATE.format(title=title_of(text, p.stem), body=site.render(text),
                                   footer=FOOTER_OWN if own else FOOTER_UNIMATH, repo=repo)
            (out / (p.stem + ".html")).write_text(page, encoding="utf-8")
            count += 1
        elif p.suffix in (".html", ".css"):
            shutil.copyfile(p, out / p.name)

    version = unimath_version()
    for name, target in PAGES.items():
        text = (ROOT / name).read_text(encoding="utf-8")
        note = f"使った版は agda-unimath のコミット `{version}` である．" if version else ""
        text = text.replace("<!-- AGDA_UNIMATH_VERSION -->", note)
        body = site.render(text)
        if target == LICENSE_PAGE:
            body += license_texts()
        page = TEMPLATE.format(title=title_of(text, name), body=body, footer=FOOTER_OWN, repo=repo)
        (out / target).write_text(page, encoding="utf-8")

    for directory in sorted(site.dirs):
        page = TEMPLATE.format(title=html.escape(directory.replace(".", "/") + "/"),
                               body=site.directory_index(directory), footer=FOOTER_OWN, repo=repo)
        (out / (dir_page(directory) + ".html")).write_text(page, encoding="utf-8")

    # GitHub Pages で Jekyll の処理を止める
    (out / ".nojekyll").write_text("")
    print(f"{count} 個のモジュールと {len(PAGES)} 個の文書を {out}/ に出力した")
    if not version:
        print("注意：agda-unimath のコミットが分からなかったので，licenses.html に版を書いていない")
    if not url:
        print("注意：リポジトリの URL が分からなかったので，GitHub へのリンクを付けていない（REPO_URL で指定できる）")
    broken = check_links(out)
    for b in broken[:20]:
        print("リンク切れ:", b)
    return 1 if broken else 0


def license_texts() -> str:
    """ライセンスの本文を licenses.html に埋め込む HTML．"""
    parts = ["<h2>ライセンス本文</h2>"]
    for name, (anchor, label) in TEXTS.items():
        text = (ROOT / name).read_text(encoding="utf-8")
        parts.append(f'<h3 id="{anchor}">{html.escape(label)}</h3>')
        parts.append(f"<pre>{html.escape(text)}</pre>")
    return "\n".join(parts)


def check_links(out: pathlib.Path):
    """docs の中のページへのリンク（とアンカー）がすべて存在するかを調べる．"""
    ids = {}
    for p in out.glob("*.html"):
        ids[p.name] = {html.unescape(i)
                       for i in re.findall(r'\bid="([^"]+)"', p.read_text(encoding="utf-8"))}
    broken = []
    for p in sorted(out.glob("*.html")):
        for href in re.findall(r'href="([^"]+)"', p.read_text(encoding="utf-8")):
            if re.match(r"^[a-z]+:", href) or href.startswith("//"):
                continue
            target, _, frag = html.unescape(href).partition("#")
            target = target or p.name
            if not target.endswith(".html"):
                if not (out / target).exists():
                    broken.append(f"{p.name} → {href}")
                continue
            if target not in ids:
                broken.append(f"{p.name} → {href}")
            elif frag and frag not in ids[target]:
                broken.append(f"{p.name} → {href}（アンカーがない）")
    return broken


if __name__ == "__main__":
    sys.exit(main())
