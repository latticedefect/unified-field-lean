#!/bin/sh
# Forbidden constructs (FLT's list plus debug.skipKernelTC), matched in the Lean code with comments and docstrings removed.
#   Solutions/, Definitions/, P2M/: everything below is forbidden, including `sorry`.
#   Vendor/, Theorems/: `sorry` is allowed (Tom 2026-12-24: "no sorry gets flagged"); everything else is forbidden.
#   intake/ is not scanned. Exit 1 on any hit.
cd "$(dirname "$0")/.."
exec /usr/bin/python3 -I - <<'PY'
import os, re, sys
BASE = re.compile(r'(^|[^\w.])axiom\s|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC')
SORRY = re.compile(r'\bsorry\b')
def code(t):
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), t, flags=re.S)
    return re.sub(r'--[^\n]*', '', t)
hits = []
for top, sorry_ok in (('Solutions', False), ('Definitions', False), ('P2M', False), ('Vendor', True), ('Theorems', True)):
    for d, _, fs in os.walk(top):
        for f in fs:
            if not f.endswith('.lean') or f == 'SmokeTest.lean':
                continue
            p = os.path.join(d, f)
            for i, line in enumerate(code(open(p, encoding='utf-8', errors='replace').read()).split('\n'), 1):
                if BASE.search(line) or (not sorry_ok and SORRY.search(line)):
                    hits.append(f'{p}:{i}:{line.strip()}')
if hits:
    print('\n'.join(hits)); print('forbidden construct found', file=sys.stderr); sys.exit(1)
print('forbidden-scan: clean')
PY
