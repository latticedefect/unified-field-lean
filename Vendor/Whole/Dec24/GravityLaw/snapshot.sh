#!/bin/sh
# Commits this folder as it stands, every 30 minutes, so the agents' work never sits uncommitted.
# Only paths under Vendor/Whole/Dec24/GravityLaw are touched; the commit is built in a private index and main is moved
# only if it has not moved in between. Stops when .stop_snapshot exists in this folder.
cd "$(dirname "$0")/../../../.." || exit 2
D=Vendor/Whole/Dec24/GravityLaw
snap() {
  OLD=$(git rev-parse HEAD) || return 1
  GIT_INDEX_FILE="$PWD/$D/.snap_index"; export GIT_INDEX_FILE
  rm -f "$GIT_INDEX_FILE"
  git read-tree "$OLD" || { unset GIT_INDEX_FILE; return 1; }
  find "$D" -type f -size -5000k ! -path "$D/.slots/*" ! -name '.snap_index' ! -name '.stop_snapshot' -print0 |
    xargs -0 git update-index --add --
  git ls-files -- "$D" | while IFS= read -r f; do [ -e "$f" ] || git update-index --force-remove -- "$f"; done
  if git diff --cached --quiet "$OLD"; then unset GIT_INDEX_FILE; return 0; fi
  N=$(git diff --cached --name-only "$OLD" | wc -l | tr -d ' ')
  TREE=$(git write-tree)
  NEW=$(printf '%s\n\n%s\n' "GravityLaw: the agents' work as it stands, $N files changed (a snapshot so that nothing sits uncommitted; the modules are checked and reported when the run ends)" "Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" | git commit-tree "$TREE" -p "$OLD")
  if git update-ref refs/heads/main "$NEW" "$OLD"; then
    unset GIT_INDEX_FILE
    git ls-tree -r "$NEW" -- "$D" | git update-index --index-info
    echo "snapshot $NEW: $N files"
  else
    unset GIT_INDEX_FILE
    echo "main moved, will retry"
  fi
}
i=0
while [ "$i" -lt 48 ] && [ ! -e "$D/.stop_snapshot" ]; do
  sleep 1800
  snap
  i=$((i + 1))
done
snap
