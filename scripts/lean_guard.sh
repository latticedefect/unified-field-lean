#!/bin/sh
# lean_guard.sh: memory guards on Lean work in this tree. Tom, 2026-12-27, after the Mac ran out of memory a third time
# ("oom", "you have to put some guards"): a session had four files open in its Lean language server, each holding a
# file worker of several GB, and a memguard build started on top of them.
#
#   sh scripts/lean_guard.sh hook      The PreToolUse hook of .claude/settings.json. Reads the tool call (JSON) on stdin
#                                      and refuses it, exit 2 with the reason on stderr, when:
#                                        - available memory is under the memguard floor (MEMGUARD_MAXFLOOR, 1500 MB);
#                                        - two Lean compiles are already running on this Mac (at most two at once);
#                                        - it is lean_build, which runs a whole `lake build` outside memguard;
#                                        - it is a Bash Lean build not run inside scripts/memguard.sh, or this session
#                                          already has a Lean compile running (one build at a time).
#                                      Before a Bash Lean build it stops this session's own language server, so the build
#                                      does not start on top of resident file workers.
#   sh scripts/lean_guard.sh status    Available memory and every Lean process on the Mac, with the session that owns it.
#   sh scripts/lean_guard.sh release   Stops this session's own Lean language server (lake serve, lean --server and its
#                                      workers). The lean-lsp MCP starts a new one at its next call. Other sessions' Lean
#                                      processes are never touched.
#
# "This session" is the Claude Code process the command runs under: the nearest ancestor whose program is `claude`.
# Available memory is memguard.sh's: free + inactive + speculative + purgeable pages from vm_stat.
# How many files one language server keeps open is capped by LEAN_LSP_MAX_OPEN_FILES=1 in .mcp.json (upstream: 4).
{
floor=${MEMGUARD_MAXFLOOR:-1500}
here=$(cd "$(dirname "$0")" && pwd)

avail() { vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {print int(s*ps/1048576)}'; }

# The Claude Code process this command runs under (0 if none).
session() {
  p=$$
  while [ -n "$p" ] && [ "$p" -gt 1 ]; do
    case "$(ps -o comm= -p "$p" 2>/dev/null)" in */claude|claude) echo "$p"; return ;; esac
    p=$(ps -o ppid= -p "$p" 2>/dev/null | tr -d ' ')
  done
  echo 0
}

# One line per Lean process: pid kind rss_MB owner_session command. kind is lsp (lake serve, lean --server), worker,
# compile (lean ... -o), lake, or lean. owner is the nearest `claude` ancestor, 0 if none.
procs() {
  ps -axo pid=,ppid=,rss=,command= | awk '
    { pid=$1; par[pid]=$2; rss[pid]=$3
      c=$0; sub(/^ *[0-9]+ +[0-9]+ +[0-9]+ +/, "", c); cmd[pid]=c; order[++n]=pid
      # The Claude binary lives under "Application Support", so it is told by its path, not by its first word.
      prog=$4; sub(/.*\//, "", prog)
      name[pid] = (c ~ /\/MacOS\/claude( |$)/ ? "claude" : prog) }
    END {
      for (i=1; i<=n; i++) { p=order[i]
        if (name[p] != "lean" && name[p] != "lake") continue
        c=cmd[p]
        if (name[p] == "lake" && c ~ / serve/) k="lsp"
        else if (c ~ / --server/) k="lsp"
        else if (c ~ / --worker/) k="worker"
        else if (name[p] == "lean" && c ~ / -o /) k="compile"
        else if (name[p] == "lake") k="lake"
        else k="lean"
        o=0; q=par[p]; d=0
        while (q > 1 && d < 64) { if (name[q] == "claude") { o=q; break } q=par[q]; d++ }
        printf "%s %s %d %s %s\n", p, k, rss[p]/1024, o, substr(c, 1, 160)
      } }'
}

status() {
  me=$(session)
  echo "available memory $(avail) MB (floor ${floor} MB); this session $me"
  procs | awk -v me="$me" '{ printf "  %-7s %-7s %6d MB  session %-6s%s %s\n", $1, $2, $3, $4, ($4==me ? " (this)" : ""), substr($0, index($0,$5)) }'
}

release() {
  me=$(session)
  [ "$me" = 0 ] && { echo "lean_guard: no Claude session above this process; nothing released" >&2; return 0; }
  pids=$(procs | awk -v me="$me" '$4==me && ($2=="lsp" || $2=="worker") {print $1}')
  [ -z "$pids" ] && { echo "lean_guard: this session has no Lean language server running"; return 0; }
  mb=$(procs | awk -v me="$me" '$4==me && ($2=="lsp" || $2=="worker") {s+=$3} END {print s+0}')
  for p in $pids; do kill "$p" 2>/dev/null; done
  echo "lean_guard: stopped this session's Lean language server ($mb MB, pids $(echo $pids))"
}

refuse() { echo "lean_guard: refused: $1" >&2; status >&2; exit 2; }

memory_checks() {
  a=$(avail)
  [ "$a" -lt "$floor" ] && refuse "available memory ${a} MB is under the ${floor} MB floor; wait for a running Lean job to finish (status below)"
  n=$(procs | awk '$2=="compile"' | wc -l | tr -d ' ')
  [ "$n" -ge 2 ] && refuse "${n} Lean compiles are already running on this Mac (at most two at once)"
  return 0
}

hook() {
  input=$(cat)
  tool=$(printf '%s' "$input" | /usr/bin/jq -r '.tool_name // empty' 2>/dev/null)
  case "$tool" in
    mcp__lean-lsp__lean_build)
      refuse "lean_build runs a whole lake build outside memguard; build one module with: sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>" ;;
    mcp__lean-lsp__*)
      memory_checks ;;
    Bash)
      c=$(printf '%s' "$input" | /usr/bin/jq -r '.tool_input.command // empty' 2>/dev/null)
      case "$c" in git\ *|*lean_guard.sh*) exit 0 ;; esac
      printf '%s' "$c" | grep -Eq '(^|[^A-Za-z0-9_./-])lake[[:space:]]+(build|env)([[:space:]]|$)|lean_queue\.sh' || exit 0
      printf '%s' "$c" | grep -q 'memguard\.sh' || refuse "run Lean builds inside scripts/memguard.sh: sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>"
      me=$(session)
      mine=$(procs | awk -v me="$me" '$4==me && ($2=="compile" || $2=="lake")' | wc -l | tr -d ' ')
      [ "$me" != 0 ] && [ "$mine" -gt 0 ] && refuse "this session already has a Lean build running (one at a time)"
      release >&2
      memory_checks ;;
  esac
  exit 0
}

case "${1:-status}" in
  hook) hook ;;
  status) status ;;
  release) release ;;
  *) echo "usage: sh scripts/lean_guard.sh hook|status|release" >&2; exit 64 ;;
esac
}
