#!/bin/sh
# sieve_run.sh: job B of rank33_search, boxes A, B, C one after another, each through sieve_cascade.py.
#   A: |a| <= 1e6,            1 <= b <= 1e6          (2.0e12 pairs)
#   B: 1e6 < |a| <= 3e6,      1 <= b <= 1e6          (4.0e12 pairs, two runs: a < 0 and a > 0)
#   C: |a| <= 3e6,            1e6 < b <= 3e6         (1.2e13 pairs)
# Order B, C, A (2026-12-25 night: the rank-32 fibers sit at the scale of B and C). 12 threads by default.
# Sieve: S1 over 211 < p <= 1e4, stage 1 over 211 < p <= 3000 at z >= 3.0, out at z >= 4.5 (z from each run's pilot),
# 8 threads. Raw survivors and work files in RANK33_WORK (scratchpad); the record folder gets candidates.tsv,
# candidates_sieve.tsv, calibration.tsv, sieve_run.log and the NOTES.md lines. A box whose raw file is marked done is not
# sieved again, so the script can be restarted.
# Usage: nohup sh scripts/rank33/sieve_run.sh > "$RANK33_WORK/run.out" 2>&1 &
cd "$(dirname "$0")/../.." || exit 1
W=${RANK33_WORK:-/private/tmp/claude-501/s/196955477348/scratchpad/rank33_work}
BIN=${RANK33_SIEVE:-/private/tmp/claude-501/s/196955477348/scratchpad/sieve_box}
REC=intake/raw/plans_2026-12-25/rank33_search
PY=/opt/homebrew/bin/python3
export RANK33_WORK=$W RANK33_SIEVE=$BIN
mkdir -p "$W"
[ -x "$BIN" ] || clang -O3 -mcpu=native -o "$BIN" scripts/rank33/sieve_box.c -lm -lpthread || exit 1
say() { echo "$(date '+%Y-%m-%d %H:%M:%S') $*" | tee -a "$REC/sieve_run.log"; }

[ -f "$REC/calibration.tsv" ] || $PY scripts/rank33/sieve_cascade.py background || exit 1

sieve() { # name amin amax bmin bmax
  n=$1
  if [ -f "$W/raw_$n.done" ]; then say "sieve $n: already done"; return 0; fi
  say "sieve $n: a in [$2,$3], b in [$4,$5]"
  "$BIN" mode=box P=10000 cut=211 PV=3000 PG=10000 zV=3.0 thG=-100 zF=4.5 npilot=400000 threads=${RANK33_THREADS:-12} \
    amin="$2" amax="$3" bmin="$4" bmax="$5" out="$W/raw_$n.tsv" log="$W/sieve_$n.log" || { say "sieve $n failed"; exit 1; }
  grep '^done' "$W/sieve_$n.log" | tail -1 > "$W/raw_$n.done"
  cat "$W/sieve_$n.log" >> "$REC/sieve_run.log"
  say "sieve $n: $(cat "$W/raw_$n.done")"
}
wall() { # sum of the sieve times of the runs given, as "N pairs, X h"
  cat "$@" | awk '{for(i=1;i<=NF;i++){if($i=="(sieve"){s+=$(i+1)+0} if($i=="pairs,"){p+=$(i-1)+0}}} END {printf "%.2e pairs, sieve %.2f h on 8 threads", p, s/3600}'
}

sieve Bm -3000000 -1000001 1 1000000
sieve Bp 1000001 3000000 1 1000000
wall "$W/raw_Bm.done" "$W/raw_Bp.done" > "$W/B_sieve_wall.txt"
[ -f "$W/B.cascade.done" ] || { $PY scripts/rank33/sieve_cascade.py box B "10⁶ < |a| ≤ 3·10⁶, 1 ≤ b ≤ 10⁶" "$W/raw_Bm.tsv" "$W/raw_Bp.tsv" && touch "$W/B.cascade.done"; }

sieve C -3000000 3000000 1000001 3000000
wall "$W/raw_C.done" > "$W/C_sieve_wall.txt"
[ -f "$W/C.cascade.done" ] || { $PY scripts/rank33/sieve_cascade.py box C "1 ≤ |a| ≤ 3·10⁶, 10⁶ < b ≤ 3·10⁶" "$W/raw_C.tsv" && touch "$W/C.cascade.done"; }
sieve A -1000000 1000000 1 1000000
wall "$W/raw_A.done" > "$W/A_sieve_wall.txt"
[ -f "$W/A.cascade.done" ] || { $PY scripts/rank33/sieve_cascade.py box A "|a| ≤ 10⁶, 1 ≤ b ≤ 10⁶" "$W/raw_A.tsv" && touch "$W/A.cascade.done"; }
say "all boxes done"
