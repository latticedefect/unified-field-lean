#!/bin/sh
# guard.sh LIMIT_MB SECONDS cmd...: run cmd, stop it past LIMIT_MB of resident memory (the process and its children) or
# past SECONDS, and print the peak. Exit status: the command's, or 124 when stopped.
limit=$1; secs=$2; shift 2
"$@" & pid=$!
peak=0; t=0; stopped=0
while kill -0 $pid 2>/dev/null; do
  kids=$(pgrep -P $pid | tr '\n' ' ')
  rss=$(ps -o rss= -p $pid $kids $(for k in $kids; do pgrep -P $k; done) 2>/dev/null | awk '{s+=$1} END {print int(s/1024)}')
  [ -n "$rss" ] && [ "$rss" -gt "$peak" ] && peak=$rss
  if [ "${rss:-0}" -gt "$limit" ] || [ $t -ge $((secs*2)) ]; then
    pkill -P $pid 2>/dev/null; kill $pid 2>/dev/null; stopped=1; break
  fi
  sleep 0.5; t=$((t+1))
done
wait $pid; st=$?
echo "guard: peak ${peak} MB, $((t/2)) s, $( [ $stopped = 1 ] && echo STOPPED || echo done )" >&2
[ $stopped = 1 ] && exit 124
exit $st
