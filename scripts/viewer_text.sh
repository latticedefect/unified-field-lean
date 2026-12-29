#!/bin/sh
# scripts/viewer_text.sh PAGE...: the rendered text of dag/viewer pages, headless Chrome's DOM with tags and figures removed, to stdout. Run from the repository root.
C="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"; D=.lake/viewer_look; mkdir -p "$D"
for P in "$@"; do
  echo "===== $P"
  "$C" --headless=new --disable-gpu --user-data-dir="$D/profile_$(echo "$P" | tr -c 'A-Za-z0-9\n' _)" --allow-file-access-from-files --virtual-time-budget=6000 --dump-dom "file://$(pwd)/dag/viewer/$P" 2>/dev/null | /usr/bin/python3 -c '
import re,sys,html
s=sys.stdin.read(); s=re.sub(r"<(script|style)\b.*?</\1>"," ",s,flags=re.S); s=re.sub(r"<svg\b.*?</svg>"," [figure] ",s,flags=re.S); s=re.sub(r"<details class=\"vpages\">.*?</details>","",s,flags=re.S)
s=re.sub(r"<h([1-4])[^>]*>",lambda m:"\n\n"+"#"*int(m.group(1))+" ",s); s=re.sub(r"<(p|div|li|tr|section|pre|dt|dd|table|br)\b[^>]*>","\n",s); s=re.sub(r"</t[dh]>"," | ",s)
t=html.unescape(re.sub("<[^>]+>","",s)); t=re.sub(r"[ \t]+"," ",t); print(re.sub(r"\n\s*\n+","\n\n",t))'
done
