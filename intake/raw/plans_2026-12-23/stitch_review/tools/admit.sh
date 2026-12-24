#!/bin/sh
# admit.sh NEED_GB LIMIT_MB SECONDS cmd...: wait (up to 40 min) until the machine has NEED_GB available
# (free + inactive + speculative + purgeable pages), then run cmd under kronecker_fill/guard.sh with LIMIT_MB and SECONDS.
# Several sessions compile Lean on one 48 GB machine; an OOM stops all of them. Admissions are one at a time and 60 s
# apart (the lock directory .lake/admit.lock), so two compiles do not both start on the same free memory.
need=$1; shift
here=$(cd "$(dirname "$0")" && pwd)
guard="$here/../../kronecker_fill/guard.sh"
root=$(cd "$here/../../../../.." && pwd)
lock="$root/.lake/admit.lock"
w=0
while :; do
  if mkdir "$lock" 2>/dev/null; then
    avail=$(vm_stat | awk '/Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*16384/1e9)}')
    if [ "$avail" -ge "$need" ]; then
      ( sleep 60; rmdir "$lock" 2>/dev/null ) >/dev/null 2>&1 &
      break
    fi
    rmdir "$lock" 2>/dev/null
  else
    # a lock older than 3 minutes is stale
    [ -n "$(find "$lock" -maxdepth 0 -mmin +3 2>/dev/null)" ] && rmdir "$lock" 2>/dev/null
  fi
  [ $w -ge 2400 ] && { echo "admit: not admitted after 40 min (${avail:-?} GB available)" >&2; exit 125; }
  sleep 20; w=$((w+20))
done
echo "admit: ${avail} GB available, started after ${w} s" >&2
exec sh "$guard" "$@"
