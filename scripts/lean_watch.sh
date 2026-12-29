#!/bin/sh
# lean_watch.sh ROOT [PERIOD_S]: guard the memory of one Claude session. Every PERIOD_S seconds (default 2) it looks at every `lean`
# process descended from ROOT (the session's own claude process: its builds, its Lean language-server workers, and the compiles and
# language-server checks of the agents it launched) and stops
#   - the largest of them while available memory is under the floor (memguard's: LEANWATCH_FLOOR, default 1500 MB), and
#   - any one whose resident size passes LEANWATCH_CAP MB (default 20000).
# Processes of other sessions are never touched. Each stop is one line on stdout and in .lake/lean_watch.log.
#
# Why (2026-12-29): an agent's kernel `decide` on the Gr(3,6) positroid complex grew two `lean` processes to 31 GB and 24 GB through
# the language server, which memguard does not see; with the other sessions' workers that was 120 GB on 48 GB, the Mac hung and was
# reset. Tom: "build your process to guard memory". memguard guards a build it launches; this guards everything the session starts.
# Usage, at the start of a session that builds or launches agents (ROOT is the parent of the Bash tool's shell, `echo $PPID`):
#   sh scripts/lean_watch.sh 1330 &        or once, to list what it watches:  LEANWATCH_ONCE=1 sh scripts/lean_watch.sh 1330
{
root=$1; period=${2:-2}
floor=${LEANWATCH_FLOOR:-1500}; cap=${LEANWATCH_CAP:-20000}
log="$(cd "$(dirname "$0")/.." && pwd)/.lake/lean_watch.log"
[ -n "$root" ] && kill -0 "$root" 2>/dev/null || { echo "lean_watch: no process $root" >&2; exit 2; }
avail() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1048576)}'; }
mine() {   # "pid rss_MB" for every lean process under root, largest first
  ps -axo pid=,ppid=,rss=,comm= | awk -v root="$root" '
    {pp[$1]=$2; rss[$1]=$3; c[$1]=$4}
    END {for (p in pp) if (c[p] ~ /(^|\/)lean$/) {q=p; n=0; while (q > 1 && n < 64) {if (q == root) {print p, int(rss[p]/1024); break}; q=pp[q]; n++}}}' | sort -k2,2nr
}
stop() {   # pid MB reason
  what=$(ps -o command= -p "$1" 2>/dev/null | cut -c1-200)
  kill "$1" 2>/dev/null; sleep 3; kill -9 "$1" 2>/dev/null
  line="$(date '+%Y-%m-%d %H:%M:%S') lean_watch: stopped pid $1 at $2 MB ($3): $what"
  echo "$line"; echo "$line" >> "$log"
}
if [ -n "$LEANWATCH_ONCE" ]; then
  echo "lean_watch: available $(avail) MB, floor $floor MB, cap $cap MB; lean processes under $root:"; mine; exit 0
fi
echo "$(date '+%Y-%m-%d %H:%M:%S') lean_watch: watching $root (floor $floor MB, cap $cap MB, every $period s)" >> "$log"
while kill -0 "$root" 2>/dev/null; do
  list=$(mine)
  if [ -n "$list" ]; then
    echo "$list" | while read -r p mb; do
      [ "$mb" -gt "$cap" ] && stop "$p" "$mb" "over the cap of $cap MB"
    done
    a=$(avail)
    if [ "$a" -lt "$floor" ]; then
      set -- $(mine | head -1)
      [ -n "$1" ] && stop "$1" "$2" "available memory $a MB under $floor MB; the largest of this session's"
    fi
  fi
  sleep "$period"
done
}
