#!/bin/sh
# sysguard.sh FLOOR_MB SECONDS cmd...: run cmd, and stop it (with its children) when the machine's available memory (free,
# inactive and speculative pages, from vm_stat) falls under FLOOR_MB, or after SECONDS. Unlike ../../kronecker_fill/guard.sh,
# which sums resident sizes and so counts the memory-mapped .olean files once per Lean process, this measures what the
# machine has left. Prints the lowest available memory seen. Exit status: the command's, or 124 when stopped.
floor=$1; secs=$2; shift 2
"$@" & pid=$!
low=999999; t=0; stopped=0
avail() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1048576)}'; }
while kill -0 $pid 2>/dev/null; do
  a=$(avail)
  [ "$a" -lt "$low" ] && low=$a
  if [ "$a" -lt "$floor" ] || [ $t -ge $((secs*2)) ]; then
    for k in $(pgrep -P $pid); do pkill -P $k 2>/dev/null; kill $k 2>/dev/null; done
    kill $pid 2>/dev/null; stopped=1; break
  fi
  sleep 0.5; t=$((t+1))
done
wait $pid; st=$?
echo "guard: lowest available ${low} MB, $((t/2)) s, $( [ $stopped = 1 ] && echo STOPPED || echo done )" >&2
[ $stopped = 1 ] && exit 124
exit $st
