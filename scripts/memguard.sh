#!/bin/sh
# memguard.sh FLOOR_MB CAP_MB SECONDS cmd...: run cmd and stop it, with all its descendants, only when the machine is about
# to run out of memory while cmd is compiling, or when cmd has been compiling for SECONDS.
#
# Tom, 2026-12-25: "stop putting 15gb rules", "you're never going to have it". With several sessions on this Mac the free
# memory never reaches the floors and caps that callers were writing (6000 to 8000 MB free, 10000 to 14000 MB for one
# process), so compiles were stopped as soon as they started and nothing ran. So:
#   - the floor a caller passes is clamped to at most MEMGUARD_MAXFLOOR (default 1500 MB available);
#   - the cap on one Lean process is ignored unless MEMGUARD_CAP (MB) is set in the environment;
#   - both are checked only while a lake or lean process is running under cmd;
#   - SECONDS counts only that time too, so waiting for a slot in scripts/lean_queue.sh does not use it up.
# Checked every 0.5 s. Prints the lowest available memory and the largest Lean process seen. Exit status: the command's, or
# 124 when stopped.
# Usage: sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh Some.Module
# The braces make sh read the whole script before it runs, so replacing this file does not break the guards already running.
{
floor=$1; secs=$3; shift 3
maxfloor=${MEMGUARD_MAXFLOOR:-1500}
case "$floor" in ''|*[!0-9]*) floor=$maxfloor ;; esac
[ "$floor" -gt "$maxfloor" ] && floor=$maxfloor
cap=${MEMGUARD_CAP:-0}
"$@" <&0 & pid=$!
low=999999; big=0; t=0; stopped=""
avail() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1048576)}'; }
desc() { for c in $(pgrep -P "$1"); do echo "$c"; desc "$c"; done; }
while kill -0 $pid 2>/dev/null; do
  l=0; busy=0
  for p in $(desc "$pid"); do
    case "$(ps -o comm= -p "$p" 2>/dev/null)" in
      *lean) busy=1; r=$(ps -o rss= -p "$p" 2>/dev/null); r=$(( ${r:-0} / 1024 )); [ "$r" -gt "$l" ] && l=$r ;;
      *lake) busy=1 ;;
    esac
  done
  if [ "$busy" = 1 ]; then
    a=$(avail)
    [ "$a" -lt "$low" ] && low=$a
    [ "$l" -gt "$big" ] && big=$l
    if [ "$a" -lt "$floor" ]; then stopped="available memory ${a} MB under ${floor} MB"
    elif [ "$cap" -gt 0 ] && [ "$l" -gt "$cap" ]; then stopped="a Lean process at ${l} MB over ${cap} MB"
    elif [ $t -ge $((secs*2)) ]; then stopped="time limit ${secs} s of compiling"
    fi
    t=$((t+1))
  fi
  if [ -n "$stopped" ]; then
    for p in $(desc $pid); do kill "$p" 2>/dev/null; done
    kill $pid 2>/dev/null
    break
  fi
  sleep 0.5
done
wait $pid; st=$?
echo "memguard: lowest available ${low} MB, largest Lean process ${big} MB, $((t/2)) s compiling, $( [ -n "$stopped" ] && echo "STOPPED: $stopped" || echo done )" >&2
[ -n "$stopped" ] && exit 124
exit $st
}
