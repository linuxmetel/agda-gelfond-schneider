#!/usr/bin/env python3
"""主定理が依存する公理を，Agda の HTML 出力から調べる．

`agda --html --html-highlight=code` は，型検査したすべてのモジュール（このプロジェクトと
agda-unimath の，import で推移的に読み込まれるもの全部）を出力し，各名前の出現に
その定義へのリンクを付ける．このスクリプトはそれを読んで，次を検査する．

1. 読み込まれるモジュール全体
   - postulate / primitive をすべて列挙する．
   - 型検査の一部を切るプラグマ（TERMINATING など）や，矛盾を導きうるオプション
     （--type-in-type など）があれば失敗する．
   - このプロジェクトのモジュールには，postulate と，--lossy-unification 以外の
     OPTIONS プラグマを置かない．
2. 主定理から実際にたどれる定義
   - 主定理の定義から，本体と型に現れる名前のリンクを推移的にたどる．
   - たどり着いた postulate / primitive が，許可した一覧（HoTT の公理）に入っていなければ失敗する．

使い方: python3 tools/check-axioms.py _build/html
"""
import collections
import html
import pathlib
import re
import sys

MAIN_PREFIX = "GelfondSchneider"
ROOTS = [
    ("GelfondSchneider.Theorem", "gelfond-schneider"),
    ("GelfondSchneider.StrongTheorem", "gelfond-schneider-strong"),
]

# 主定理が依存してよい postulate（モジュール → 名前）．agda-unimath が HoTT の公理として置くもの．
ALLOWED = {
    "foundation.function-extensionality": {
        "eq-htpy", "is-section-eq-htpy", "is-retraction-eq-htpy'", "coh-eq-htpy'",
    },
    "foundation.univalence": {
        "eq-equiv", "is-section-eq-equiv", "is-retraction-eq-equiv'", "coh-eq-equiv'",
    },
    "foundation.truncations": {
        "type-trunc", "is-trunc-type-trunc", "unit-trunc", "is-truncation-trunc",
    },
}

FORBIDDEN_PRAGMAS = [
    "TERMINATING", "NON_TERMINATING", "NO_POSITIVITY_CHECK", "NO_UNIVERSE_CHECK",
    "INJECTIVE", "INJECTIVE_FOR_INFERENCE", "REWRITE", "ETA",
]
FORBIDDEN_OPTIONS = [
    "--type-in-type", "--omega-in-omega", "--allow-unsolved-metas",
    "--allow-incomplete-matches", "--no-positivity-check", "--no-termination-check",
    "--injective-type-constructors", "--rewriting", "--cumulativity", "--with-K",
    "--cubical", "--erased-cubical", "--guardedness", "--sized-types", "--prop",
]
OWN_ALLOWED_OPTIONS = {"--lossy-unification"}

# 排中律とその弱い形．型として定義されているだけなら無害だが，主定理からたどれるかを報告する．
CLASSICAL = re.compile(
    r"(^|-)(LEM|WLPO|LPO|LLPO|MP|[Mm]arkov|excluded-middle|double-negation-elim"
    r"|choice|AC|AC0)(-|$)")

ANCHOR = re.compile(
    r'<a id="(\d+)"(?: href="([^"#]*)#(\d+)")? class="([^"]+)">(.*?)</a>', re.S)
PRE = re.compile(r'<pre class="Agda">(.*?)</pre>', re.S)
DECL = {"Function", "Datatype", "Record", "InductiveConstructor", "CoinductiveConstructor",
        "Field", "Postulate", "Primitive", "Macro", "Module"}
TAG = re.compile(r"<[^>]+>")


class Module:
    def __init__(self, name, text):
        self.name = name
        self.code = "\n".join(PRE.findall(text))
        self.plain = html.unescape(TAG.sub("", self.code))
        # 宣言の位置（定義サイト）で区切った区間．区間 i は starts[i] から starts[i+1] まで．
        self.decls = []          # (位置, 名前, class)
        self.refs = []           # (位置, 参照先モジュール, 参照先 id)
        self.site_index = {}     # 定義サイトの id → 区間の番号
        self.bound_pos = {}      # すべてのアンカー id → 出現位置
        for m in ANCHOR.finditer(self.code):
            aid, href, target, cls, name = m.groups()
            pos = m.start()
            self.bound_pos[aid] = pos
            target_mod = href[:-5] if href and href.endswith(".html") else name
            is_site = href is not None and target_mod == self.name and target == aid
            if is_site and cls in DECL:
                self.decls.append((pos, html.unescape(TAG.sub("", name)), cls, aid))
            elif href is not None and not is_site:
                self.refs.append((pos, target_mod, target))
        self.starts = [p for p, *_ in self.decls]

    def segment_of(self, pos):
        """位置 pos を含む区間の番号（最初の宣言より前は -1）．"""
        lo, hi = 0, len(self.starts)
        while lo < hi:
            mid = (lo + hi) // 2
            if self.starts[mid] <= pos:
                lo = mid + 1
            else:
                hi = mid
        return lo - 1

    def segment_refs(self, i):
        lo = self.starts[i] if i >= 0 else 0
        hi = self.starts[i + 1] if i + 1 < len(self.starts) else len(self.code)
        return [(m, t) for p, m, t in self.refs if lo <= p < hi]


def load(html_dir: pathlib.Path):
    modules = {}
    for p in html_dir.glob("*"):
        if p.suffix in (".md", ".html") and p.stem not in modules:
            modules[p.stem] = Module(p.stem, p.read_text(encoding="utf-8"))
    return modules


def check_closure(modules, failures):
    own = [m for m in modules if m == MAIN_PREFIX or m.startswith(MAIN_PREFIX + ".")]
    print(f"読み込まれるモジュール: {len(modules)} 個（このプロジェクト {len(own)} 個，その他 {len(modules) - len(own)} 個）")
    axioms = collections.defaultdict(list)
    for name, mod in sorted(modules.items()):
        for _, decl, cls, _ in mod.decls:
            if cls in ("Postulate", "Primitive"):
                axioms[name].append(f"{decl}（{cls}）")
        for pragma in re.findall(r"\{-#\s*([A-Z_]+)([^#]*)#-\}", mod.plain):
            kind, rest = pragma
            if kind == "OPTIONS":
                opts = rest.split()
                for o in opts:
                    if o in FORBIDDEN_OPTIONS:
                        failures.append(f"{name}: OPTIONS {o}")
                    if name in own and o not in OWN_ALLOWED_OPTIONS:
                        failures.append(f"{name}: このプロジェクトのモジュールの OPTIONS {o}")
            elif kind in FORBIDDEN_PRAGMAS or (kind == "BUILTIN" and "REWRITE" in rest):
                failures.append(f"{name}: {{-# {kind}{rest}#-}}")
        if name in own and name in axioms:
            failures.append(f"{name}: このプロジェクトのモジュールに postulate がある")
    print("\n読み込まれるモジュールにある postulate / primitive（使われているとは限らない）:")
    for name, items in sorted(axioms.items()):
        print(f"  {name}: {', '.join(items)}")


def check_reachable(modules, failures):
    seen = set()
    todo = []
    for mod_name, decl_name in ROOTS:
        mod = modules[mod_name]
        idx = [i for i, (_, d, _, _) in enumerate(mod.decls) if d == decl_name]
        if not idx:
            failures.append(f"{mod_name}.{decl_name} が見つからない")
            continue
        todo.append((mod_name, idx[0]))
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        mod_name, i = key
        for target_mod, target in modules[mod_name].segment_refs(i):
            tm = modules.get(target_mod)
            if tm is None or target not in tm.bound_pos:
                continue
            todo.append((target_mod, tm.segment_of(tm.bound_pos[target])))

    reached_axioms, classical = [], set()
    for mod_name, i in sorted(seen):
        if i < 0:
            continue
        _, decl, cls, _ = modules[mod_name].decls[i]
        if cls in ("Postulate", "Primitive"):
            reached_axioms.append((mod_name, decl, cls))
        if CLASSICAL.search(decl):
            classical.add(f"{mod_name}.{decl}")
    mods = {m for m, _ in seen}
    print(f"\n主定理からたどれる定義: {len(seen)} 個（{len(mods)} モジュール）")
    print("主定理からたどれる postulate / primitive:")
    for mod_name, decl, cls in reached_axioms:
        ok = decl in ALLOWED.get(mod_name, set())
        print(f"  {'許可' if ok else '不可'}  {mod_name}.{decl}（{cls}）")
        if not ok:
            failures.append(f"主定理が {mod_name}.{decl} に依存している")
    print("主定理からたどれる，古典論理の原理らしい名前（型として現れるだけなら無害）:")
    print("  " + (", ".join(sorted(classical)) if classical else "なし"))


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    modules = load(pathlib.Path(sys.argv[1]))
    failures = []
    check_closure(modules, failures)
    check_reachable(modules, failures)
    if failures:
        print("\n検査に失敗:")
        for f in failures:
            print("  " + f)
        return 1
    print("\nOK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
