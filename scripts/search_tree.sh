#!/bin/sh
# scripts/search_tree.sh ['pattern' | @idea] ...: search everything on disk in this repository for any of the patterns (each one as it
# stands and as a ripgrep regular expression, case ignored) and print every folder that has a match: the Lean first, then the notes, Sage and Python. The folders where the most
# different forms meet come first; start reading there. Left out: .git, build output, and Mathlib's packages. A few seconds. Nothing is cut off.
#
# @idea stands for every form of that idea in docs/SEARCH_VOCABULARY.md; @ alone lists the ideas.
#   sh scripts/search_tree.sh @gap @running 'your own form'
# Tom, 2026-12-30: "tell every agent to search the entire tree and how to search and make sure things are called differently". Your own forms: the
# formula as Lean writes it, its types, its key numbers, its names in the other subjects, its older names.
#   sh scripts/search_tree.sh 'n 0 * n 5 + n 1 * n 4' 'pfaffian' 'hard twist' 'Fin 6 → ZMod 2'
# Then open the hits:  rg --no-ignore -n -i -e 'pattern' <folder>
[ $# -gt 0 ] || { sed -n 2,12p "$0"; exit 64; }
cd "$(dirname "$0")/.." || exit 1
V=docs/SEARCH_VOCABULARY.md
if [ "$1" = @ ]; then sed -n 's/^### \(@[a-z0-9]*\): \(.*\)/\1	\2/p' "$V"; exit 0; fi
forms() {  # the forms of one idea, one to a line: everything in backticks under its heading
  awk -v k="### $1:" 'index($0, "#") == 1 { on = (index($0, k) == 1); next } on { n = split($0, p, "`"); for (i = 2; i <= n; i += 2) if (p[i] != "") print p[i] }' "$V"
}
n=$#
while [ "$n" -gt 0 ]; do
  p=$1; shift; n=$((n - 1))
  case $p in
    @*) f=$(forms "$p"); [ -n "$f" ] || { echo "search_tree: no idea $p in $V; the ideas are:" >&2; sh "$0" @ >&2; exit 65; }
        while IFS= read -r q; do set -- "$@" -e "$q"; done <<LIST
$f
LIST
        ;;
    *) # your own form, as it stands and as a regular expression: 'n 0 * n 5' and 'Continuous (f' need no escaping
       set -- "$@" -e "$(printf '%s' "$p" | sed 's/[][\\.*^$+?(){}|]/\\&/g')"
       # as a regular expression only when it is one, and not one that a single character meets, as '[A, B]' is
       printf 'a\nb\ne\nx\n1\n \n,\n(\n' | rg -q -i -e "$p" 2>/dev/null; [ $? -eq 1 ] && set -- "$@" -e "$p" ;;
  esac
done
look() {  # look TITLE GLOB PATTERNS...
  title=$1; g=$2; shift 2
  echo "== $title: different forms met, matches, files, folder"
  rg --no-ignore --hidden -i -o --no-line-number --field-match-separator '	' -g "$g" -g '!.git' -g '!.lake/build' -g '!.lake/packages' -g '!.lake/intake_build*' \
    -g '!docs/SEARCH_VOCABULARY.md' "$@" . 2>"$E" | LC_ALL=C awk -F'	' '
    { if ($1 != last) { last = $1; m = split($1, p, "/"); k = ""
        d = (p[2] == "Vendor" && p[3] == "Whole") || p[2] == "intake" || p[2] == "Ports" ? 5 : (p[2] == ".lake" || p[2] == "Vendor" || p[2] == "docs" || p[2] == "dag" ? 4 : 3)
        for (i = 2; i < m && i <= d; i++) k = k p[i] "/"; if (k == "") k = p[m] }
      h[k]++; if (!((k, $1) in fs)) { fs[k, $1]; f[k]++ }; t = tolower($2); if (!((k, t) in w)) { w[k, t]; n[k]++ } }
    END { if (NR == 0) print "   nothing under these names: try its formula, its types, its numbers, its name in another subject"
      for (k in h) printf "%4d %7d %5d  %s\n", n[k], h[k], f[k], k }' | sort -k1,1nr -k2,2nr
  [ -s "$E" ] && { echo "search_tree: ripgrep reported this, so the list above may be incomplete:" >&2; sed -n 1,12p "$E" >&2; bad=1; }
}
E=$(mktemp) || exit 1; trap 'rm -f "$E"' EXIT; bad=0
look 'Lean' '*.lean' "$@"
look 'notes, Sage, Python, data' '*.{md,tex,txt,py,sage,ipynb,tsv,yaml,sh}' "$@"
exit $bad
