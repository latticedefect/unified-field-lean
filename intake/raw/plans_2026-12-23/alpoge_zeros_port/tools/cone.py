#!/usr/bin/python3
"""cone.py SRC ROOT... : print the project-local import cone of the ROOT modules (dotted names) of the source tree SRC,
one module per line in a build order (every module after the modules it imports). Reads files as text only."""
import os, re, sys
src, roots = sys.argv[1], sys.argv[2:]
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.]*)')
def path(m): return os.path.join(src, *m.split('.')) + '.lean'
deps, order, seen = {}, [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    ds = []
    for line in open(path(m), encoding='utf-8'):
        g = imp.match(line)
        if g and os.path.exists(path(g.group(1))): ds.append(g.group(1))
    deps[m] = ds
    for d in ds: visit(d)
    order.append(m)
sys.setrecursionlimit(100000)
for r in roots: visit(r)
print('\n'.join(order))
