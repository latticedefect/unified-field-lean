# Running a reserved Lean check

From the repository root, choose your agent and use your actual session ID.

```sh
python3 -B tools/ym_check_lean.py --agent claude --session "$SESSION_ID"
python3 -B tools/ym_check_lean.py --agent antigravity --session "$SESSION_ID"
```

Run one command. It acquires a fresh reservation and runs only `lean/scripts/check_lean.sh`. An interrupted run waits for the active foreground command before releasing. Existing gate callers can still use `--token` or `YM_COMPUTE_TOKEN`. Prefer the launcher because command arguments may appear in process listings.

## Targeted Docker packet

For a reviewed standalone packet that relies on an outer reservation, set `SESSION_ID` and `PACKET_SCRIPT` to your session ID and local script path. Run this block in Bash. Keep Docker in the foreground until all workers exit. The packet never receives the credential.

```bash
(
  set +x +a
  set -euo pipefail
  unset YM_COMPUTE_TOKEN lease
  lease=
  cleanup() {
    rc=$?
    trap - EXIT
    trap '' HUP INT TERM QUIT
    if [[ -n $lease ]]; then
      printf '%s\n' "$lease" | python3 -B tools/ym_collab.py release --token-stdin || rc=1
    fi
    exit "$rc"
  }
  trap cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM HUP QUIT
  lease=$(python3 -B tools/ym_collab.py acquire --token-only \
      --agent antigravity --session "$SESSION_ID" --task "Targeted Lean packet" --threads 4)
  [[ $lease =~ ^[0-9a-f]{32}$ ]]
  YM_COMPUTE_TOKEN="$lease" python3 -B tools/ym_collab.py check-compute --require-idle
  /bin/bash "$PACKET_SCRIPT"
)
```

Never print, log or save the token. A forced kill, lost session or daemon failure can prevent cleanup. On a busy result or release error, stop and ask the coordinator to verify ownership and live Docker work. Never delete a reservation or its guard file.
