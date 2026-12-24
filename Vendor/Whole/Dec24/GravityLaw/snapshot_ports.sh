#!/bin/sh
# Commits, every 30 minutes, the folders the porting agents move the rescued files into, and the removals from the
# rescue folder as it is emptied, so the moves are in git as they happen. Private index; main is moved only if it has not
# moved in between. Stops when Vendor/Whole/Dec24/GravityLaw/.stop_snapshot exists.
cd "$(dirname "$0")/../../../.." || exit 2
G=Vendor/Whole/Dec24/GravityLaw
DIRS="Vendor/Whole/Dec18/SethWilsonNotes/Seth Vendor/Whole/Dec23/RotorLeeYang intake/raw/scratch_rescue_2026-12-24"
snap() {
  OLD=$(git rev-parse HEAD) || return 1
  GIT_INDEX_FILE="$PWD/$G/.snap_ports_index"; export GIT_INDEX_FILE
  rm -f "$GIT_INDEX_FILE"
  git read-tree "$OLD" || { unset GIT_INDEX_FILE; return 1; }
  for D in $DIRS; do
    [ -d "$D" ] && find "$D" -type f -size -5000k -print0 | xargs -0 git update-index --add -- 2>/dev/null
    git ls-files -- "$D" | while IFS= read -r f; do [ -e "$f" ] || git update-index --force-remove -- "$f"; done
  done
  if git diff --cached --quiet "$OLD"; then unset GIT_INDEX_FILE; return 0; fi
  N=$(git diff --cached --name-only "$OLD" | wc -l | tr -d ' ')
  GONE=$(git diff --cached --name-only --diff-filter=D "$OLD")
  TREE=$(git write-tree)
  NEW=$(printf '%s\n\n%s\n' "Rescued files into the build, as the porting agents stand: $N paths changed (the files of the joint project ym-2026-11 (Tom Blackburn and Seth Schultz) to Vendor/Whole/Dec18/SethWilsonNotes/Seth, the Lee-Yang library to Vendor/Whole/Dec23/RotorLeeYang, removals from intake/raw/scratch_rescue_2026-12-24 as it is emptied; checked and reported when the run ends)" "Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" | git commit-tree "$TREE" -p "$OLD")
  if git update-ref refs/heads/main "$NEW" "$OLD"; then
    unset GIT_INDEX_FILE
    for D in $DIRS; do git ls-tree -r "$NEW" -- "$D" | git update-index --index-info; done
    for D in $DIRS; do git ls-files -- "$D" | while IFS= read -r f; do [ -e "$f" ] || printf '%s\n' "$f"; done; done | git update-index --force-remove --stdin
    echo "ports snapshot $NEW: $N paths"
  else
    unset GIT_INDEX_FILE
    echo "main moved, will retry"
  fi
}
i=0
while [ "$i" -lt 48 ] && [ ! -e "$G/.stop_snapshot" ]; do
  sleep 1800
  snap
  i=$((i + 1))
done
snap
