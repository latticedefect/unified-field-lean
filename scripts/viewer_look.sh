#!/bin/sh
# scripts/viewer_look.sh PAGE [HEIGHT]: load dag/viewer/PAGE in headless Chrome, print the console errors and every computed
# data-v value of the page, and write a full-length screenshot to .lake/viewer_look/PAGE.png (git ignores .lake). For looking at a
# page before it is pushed (Tom 2026-12-28: no helpers in the session scratchpad).
# Run from the repository root.
C="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
P=$1; H=${2:-16000}; U="file://$(pwd)/dag/viewer/$P"; D=.lake/viewer_look; mkdir -p "$D/profile"
"$C" --headless=new --disable-gpu --user-data-dir="$D/profile" --no-first-run --hide-scrollbars --allow-file-access-from-files \
  --enable-logging=stderr --v=0 --virtual-time-budget=10000 --window-size=1200,"$H" --screenshot="$D/${P%.html}.png" "$U" 2>&1 \
  | grep -E 'CONSOLE|Uncaught|bytes written' | cut -c1-240
"$C" --headless=new --disable-gpu --user-data-dir="$D/profile" --allow-file-access-from-files --virtual-time-budget=10000 --dump-dom "$U" \
  2>/dev/null > "$D/${P%.html}.dom.html"
grep -oE 'id="[A-Za-z0-9_-]+"[^>]*data-[a-z]+="[^"]*"' "$D/${P%.html}.dom.html" | cut -c1-200
