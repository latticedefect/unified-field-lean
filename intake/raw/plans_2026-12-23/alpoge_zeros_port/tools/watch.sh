#!/bin/sh
# watch.sh: wait until the build driver needs attention, then exit. That is when build_run.out has had no new round for
# IDLE seconds (the driver is waiting on set-aside failures no rule repairs), or the driver is no longer running.
# Run from the repository root.
out=intake/raw/plans_2026-12-23/alpoge_zeros_port/build_run.out; idle=${1:-240}
last=$(wc -c < $out); quiet=0
while pgrep -f 'tools/build.py' > /dev/null; do
  sleep 30
  now=$(wc -c < $out)
  if [ "$now" = "$last" ]; then quiet=$((quiet+30)); else quiet=0; last=$now; fi
  [ $quiet -ge $idle ] && { echo "driver idle for ${quiet} s"; tail -2 $out; exit 0; }
done
echo "driver not running"; tail -3 $out
