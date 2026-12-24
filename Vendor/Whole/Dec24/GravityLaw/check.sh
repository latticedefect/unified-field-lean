#!/bin/sh
# Compile for the GravityLaw agents: at most SLOTS compiles at a time across all callers, and only when memory is free.
#   sh Vendor/Whole/Dec24/GravityLaw/check.sh Vendor/Whole/Dec24/GravityLaw/Foo.lean   -> lake env lean on the file
#   sh Vendor/Whole/Dec24/GravityLaw/check.sh Vendor.Whole.Dec24.GravityLaw.Foo        -> lake build of the module
# Exit status is Lean's. Output is Lean's.
cd "$(dirname "$0")/../../../.." || exit 2
SLOTS=${SLOTS:-4}
DIR=Vendor/Whole/Dec24/GravityLaw/.slots
mkdir -p "$DIR"
free_gb() { vm_stat | awk '/Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {printf "%d", s*16384/1073741824}'; }
slot=""
waited=0
while [ -z "$slot" ]; do
  i=1
  while [ "$i" -le "$SLOTS" ]; do
    s="$DIR/slot_$i"
    if [ -d "$s" ]; then
      pid=$(cat "$s/pid" 2>/dev/null)
      if [ -n "$pid" ] && ! kill -0 "$pid" 2>/dev/null; then rm -rf "$s"; fi
    fi
    if mkdir "$s" 2>/dev/null; then echo $$ > "$s/pid"; slot="$s"; break; fi
    i=$((i + 1))
  done
  [ -z "$slot" ] && sleep 7
done
trap 'rm -rf "$slot"' EXIT INT TERM
while [ "$(free_gb)" -lt 5 ] && [ "$waited" -lt 1200 ]; do sleep 15; waited=$((waited + 15)); done
status=0
for target in "$@"; do
  case "$target" in
    *.lean) perl -e 'alarm shift; exec @ARGV' 2400 lake env lean "$target" || status=$? ;;
    *)      perl -e 'alarm shift; exec @ARGV' 3600 lake build "$target" || status=$? ;;
  esac
done
exit $status
