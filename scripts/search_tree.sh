#!/bin/sh
# scripts/search_tree.sh 'pattern' ['pattern' ...]: search everything on disk in this repository for any of the patterns (ripgrep
# regular expressions, case ignored) and print how many lines match in every folder that has a match: the Lean first, then the notes, Sage and
# Python. Left out: .git, build output, and Mathlib's packages. A few seconds. Nothing is cut off, so do not pipe it into head.
#
# Tom, 2026-12-30: "tell every agent to search the entire tree and how to search and make sure things are called differently".
# Give it the thing in every form at once: its formula as Lean writes it, its types, its key numbers, its names in the other subjects, its older names.
#   sh scripts/search_tree.sh 'n 0 \* n 5 \+ n 1 \* n 4' 'pfaffian' 'hard twist' 'Fin 6 → ZMod 2'
# Then open the hits:  rg --no-ignore -n -i -e 'pattern' <folder>
[ $# -gt 0 ] || { sed -n 2,9p "$0"; exit 64; }
cd "$(dirname "$0")/.." || exit 1
n=$#; while [ "$n" -gt 0 ]; do p=$1; shift; set -- "$@" -e "$p"; n=$((n - 1)); done
look() {  # look TITLE DEPTH GLOB PATTERNS...
  title=$1; g=$2; shift 2
  echo "== $title"
  rg --no-ignore --hidden -i -c -g "$g" -g '!.git' -g '!.lake/build' -g '!.lake/packages' -g '!.lake/intake_build*' "$@" . | awk -F: '
    { m = split($1, p, "/"); k = ""; d = (p[2] == "Vendor" && p[3] == "Whole") || p[2] == "intake" || p[2] == "Ports" ? 5 : (p[2] == ".lake" || p[2] == "Vendor" || p[2] == "docs" || p[2] == "dag" ? 4 : 3)
      for (i = 2; i < m && i <= d; i++) k = k p[i] "/"; if (k == "") k = p[m]; h[k] += $NF; f[k]++ }
    END { if (NR == 0) print "   nothing under these names: try its formula, its types, its numbers, its name in another subject"
      for (k in h) printf "%6d lines %5d files  %s\n", h[k], f[k], k }' | sort -rn
}
look 'Lean' '*.lean' "$@"
look 'notes, Sage, Python, data' '*.{md,tex,txt,py,sage,ipynb,tsv,yaml,sh}' "$@"
