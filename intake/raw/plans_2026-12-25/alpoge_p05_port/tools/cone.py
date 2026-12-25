#!/usr/bin/python3
"""cone.py ROOT...: print the project-local import cone of the ROOT modules (dotted names, e.g. P.M69823) of project-05, one
module per line in a build order (every module after the modules it imports), read from the archives in memory
(release.py). Run from the repository root: /usr/bin/python3 -I intake/raw/plans_2026-12-25/alpoge_p05_port/tools/cone.py."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import release

imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.]*)')
src = release.files()


def path(m):
    return '/'.join(m.split('.')) + '.lean'


order, seen = [], set()


def visit(m):
    # iterative depth-first post-order
    stack = [(m, None)]
    while stack:
        node, it = stack.pop()
        if it is None:
            if node in seen:
                continue
            seen.add(node)
            ds = []
            for line in src[path(node)].decode('utf-8').splitlines():
                g = imp.match(line)
                if g and path(g.group(1)) in src:
                    ds.append(g.group(1))
            it = iter(ds)
        nxt = next(it, None)
        if nxt is None:
            order.append(node)
        else:
            stack.append((node, it))
            if nxt not in seen:
                stack.append((nxt, None))


for r in sys.argv[1:]:
    visit(r)
print('\n'.join(order))
