AGDA ?= agda
PYTHON ?= python3
MAIN ?= src/GelfondSchneider.lagda.md
AGDA_HTML ?= _build/html
# HTML の右上に出す GitHub のリポジトリ
REPO_URL ?= https://github.com/linuxmetel/agda-gelfond-schneider

.PHONY: check axioms html doc-commit clean

# すべてのモジュールを型検査する
check:
	$(AGDA) $(MAIN)

SOURCES := $(shell find src -name '*.lagda.md')
STAMP := $(AGDA_HTML)/.stamp

# Agda の HTML 出力（コード部分だけを HTML にした .md）を作る
$(STAMP): $(SOURCES) GelfondSchneider.agda-lib
	$(AGDA) --html --html-highlight=code --html-dir=$(AGDA_HTML) $(MAIN)
	@touch $(STAMP)

# 主定理が依存する公理を調べる
axioms: $(STAMP)
	$(PYTHON) tools/check-axioms.py $(AGDA_HTML)

# docs/ にブラウザで読める HTML を作る
html: $(STAMP) README.md OUTLINE.md STRUCTURE.md NOTICE.md LICENSE
	rm -rf docs
	REPO_URL=$(REPO_URL) $(PYTHON) tools/build-docs.py $(AGDA_HTML) docs

# docs/ の中身を，ブランチ $(DOC_BRANCH) の新しいコミットにする（作業ツリーは切り替えない．push はしない）
DOC_BRANCH ?= doc
doc-commit: html
	@set -e; idx=$$(mktemp); trap 'rm -f $$idx' EXIT; \
	GIT_INDEX_FILE=$$idx git -C docs --git-dir=../.git --work-tree=. add -A; \
	tree=$$(GIT_INDEX_FILE=$$idx git write-tree); \
	parent=$$(git rev-parse -q --verify refs/heads/$(DOC_BRANCH) || true); \
	commit=$$(git commit-tree $$tree $${parent:+-p $$parent} \
	  -m "docs: update the HTML documentation for $$(git rev-parse --short HEAD)"); \
	git update-ref refs/heads/$(DOC_BRANCH) $$commit; \
	echo "$(DOC_BRANCH) を $$commit にした"

clean:
	rm -rf _build docs
