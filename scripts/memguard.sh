#!/bin/sh
# memguard.sh FLOOR_MB CAP_MB SECONDS cmd...: run cmd and stop it, with all its descendants, as soon as
#   - the machine's available memory (free, inactive, speculative and purgeable pages, from vm_stat) falls under FLOOR_MB, or
#   - any one Lean process among cmd's descendants has more than CAP_MB resident, or
#   - SECONDS have passed.
# Checked every 0.2 s. A floor alone lets one Lean process grow by several GB between two checks of a busy machine; the cap
# stops a single runaway compile (a kernel check with no heartbeat limit) before it takes the machine. Prints the lowest
# available memory and the largest Lean process seen. Exit status: the command's, or 124 when stopped.
# Usage: sh scripts/memguard.sh 8000 12000 3600 lake build Some.Module
floor=$1; cap=$2; secs=$3; shift 3
"$@" <&0 & pid=$!
low=999999; big=0; t=0; stopped=""
avail() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1048576)}'; }
desc() { for c in $(pgrep -P "$1"); do echo "$c"; desc "$c"; done; }
leanmax() {
  m=0
  for p in $(desc "$pid"); do
    case "$(ps -o comm= -p "$p" 2>/dev/null)" in
      *lean) r=$(ps -o rss= -p "$p" 2>/dev/null); r=$(( ${r:-0} / 1024 )); [ "$r" -gt "$m" ] && m=$r ;;
    esac
  done
  echo $m
}
while kill -0 $pid 2>/dev/null; do
  a=$(avail); l=$(leanmax)
  [ "$a" -lt "$low" ] && low=$a
  [ "$l" -gt "$big" ] && big=$l
  if [ "$a" -lt "$floor" ]; then stopped="available memory ${a} MB under ${floor} MB"
  elif [ "$l" -gt "$cap" ]; then stopped="a Lean process at ${l} MB over ${cap} MB"
  elif [ $t -ge $((secs*5)) ]; then stopped="time limit ${secs} s"
  fi
  if [ -n "$stopped" ]; then
    for p in $(desc $pid); do kill "$p" 2>/dev/null; done
    kill $pid 2>/dev/null
    break
  fi
  sleep 0.2; t=$((t+1))
done
wait $pid; st=$?
echo "memguard: lowest available ${low} MB, largest Lean process ${big} MB, $((t/5)) s, $( [ -n "$stopped" ] && echo "STOPPED: $stopped" || echo done )" >&2
[ -n "$stopped" ] && exit 124
exit $st
