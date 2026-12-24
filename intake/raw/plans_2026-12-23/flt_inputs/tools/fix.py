#!/usr/bin/env python3
"""fix.py REL OLDFILE NEWFILE: one repair of a laid-out file, recorded.

REL is a path under Vendor/FLT (e.g. P2M/Sol/S_X.lean). The text of OLDFILE must occur exactly once in Vendor/FLT/REL; it is
replaced by the text of NEWFILE, which must contain `-- PORT:`. The pair is appended to ../flt_ports.json under REL, so that
layout.py, which applies the pairs in order after the import rules, reproduces the file. Run from the repository root."""
import json, os, sys

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
PORTS = os.path.join(HERE, 'flt_ports.json')
rel, old, new = sys.argv[1], open(sys.argv[2], encoding='utf-8').read(), open(sys.argv[3], encoding='utf-8').read()
assert '-- PORT:' in new, 'a repair carries a -- PORT: comment'
dst = os.path.join('Vendor/FLT', rel)
if not os.path.exists(dst) and os.path.exists(dst + '.wait'):   # a file not yet built is parked (park.py)
    dst += '.wait'
t = open(dst, encoding='utf-8').read()
assert t.count(old) == 1, ('old text occurs', t.count(old), 'times in', dst)
open(dst, 'w', encoding='utf-8').write(t.replace(old, new))
ports = json.load(open(PORTS, encoding='utf-8')) if os.path.exists(PORTS) else {}
ports.setdefault(rel, []).append([old, new])
json.dump(ports, open(PORTS, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
print('fixed', rel, '(', len(ports[rel]), 'recorded for this file )')
