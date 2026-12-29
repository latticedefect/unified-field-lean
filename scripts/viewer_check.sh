#!/bin/sh
# scripts/viewer_check.sh [PAGE.html ...]: open pages of dag/viewer (all but the drafts, when none is named) in headless Chrome, four at a time, and report
# console errors, a page with no strip or no foot, a link to a page or an anchor that is not there. Prints one line per fault and a count. About a minute.
# Run from the repository root. Pictures: scripts/viewer_look.sh; text: scripts/viewer_text.sh.
C="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"; D=.lake/viewer_look/check; mkdir -p "$D"
[ $# -gt 0 ] || set -- $(cd dag/viewer && ls *.html | grep -v '^sketch_\|^index.html\|^graph.html')
one() { "$C" --headless=new --disable-gpu --user-data-dir="$(pwd)/$D/pf_$1" --no-first-run --allow-file-access-from-files --enable-logging=stderr --v=0 --virtual-time-budget=5000 --dump-dom "file://$(pwd)/dag/viewer/$1" \
  > "$D/$1.dom" 2> "$D/$1.err"; grep -E 'CONSOLE' "$D/$1.err" | grep -v -i 'webgl\|gl context\|three.min' | cut -c1-220 | sed "s/^/$1: /"; }
n=0; for p in "$@"; do one "$p" & n=$((n+1)); [ $((n % 4)) -eq 0 ] && wait; done; wait
/usr/bin/python3 - "$D" "$@" <<'P'
import os, re, sys
D, pages = sys.argv[1], sys.argv[2:]
ids, bad = {}, 0
def dom(p):
    f = os.path.join(D, p + '.dom')
    return open(f, encoding='utf-8', errors='replace').read() if os.path.exists(f) else open(os.path.join('dag', 'viewer', p), encoding='utf-8', errors='replace').read()
def have(p):
    if p not in ids:
        ids[p] = set(re.findall(r'\bid="([^"]+)"', dom(p)))
    return ids[p]
for p in pages:
    s = re.sub(r'<script\b.*?</script>', '', dom(p), flags=re.S)
    for need in ('vnav-top', 'vnav-foot'):
        if f'id="{need}"' not in s:
            print(f'{p}: no {need}'); bad += 1
    for u in sorted(set(re.findall(r'\bhref="([^"]+)"', s))):
        if u.startswith(('http', 'mailto:', 'data:')):
            continue
        f, _, a = u.partition('#')
        if a.startswith('rc-') or (f == 'film.html' and re.fullmatch(r'\d(-\d+)?', a)):   # drawn by the page when the link is followed
            continue
        if f.startswith('../../'):
            if not os.path.exists(f[6:].split('?')[0]):
                print(f'{p}: no file {f[6:]}'); bad += 1
        elif f and not os.path.exists(os.path.join('dag', 'viewer', f)):
            print(f'{p}: no page {f}'); bad += 1
        elif a and not a.startswith('/') and (f or p).endswith('.html') and (f or p) != 'graph.html' and a not in have(f or p):
            print(f'{p}: no anchor {u}'); bad += 1
print(f'viewer_check: {len(pages)} pages, {bad} faults in the frame and the links')
P
