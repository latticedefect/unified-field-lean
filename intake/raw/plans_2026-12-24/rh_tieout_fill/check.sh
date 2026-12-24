#!/bin/sh
# check.sh TARGET...: compile each TARGET (a .lean file with lake env lean, a module name with lake build) one at a time,
# after waiting (up to 20 min) for 9 GB of available memory, under the alpoge_zeros_port memory guard (stops the compile
# when available memory falls under 2.5 GB). Exit status is Lean's or Lake's (124 when stopped).
cd "$(dirname "$0")/../../../.." || exit 2
avail_gb() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1073741824)}'; }
G=intake/raw/plans_2026-12-23/alpoge_zeros_port/tools/sysguard.sh
status=0
for target in "$@"; do
  w=0; while [ "$(avail_gb)" -lt 9 ] && [ $w -lt 1200 ]; do sleep 15; w=$((w+15)); done
  echo "check: $target (waited ${w} s, $(avail_gb) GB available)" >&2
  case "$target" in
    *.lean) sh $G 2500 2400 lake env lean "$target" || status=$? ;;
    *)      sh $G 2500 3600 lake build "$target" || status=$? ;;
  esac
done
exit $status
