#!/usr/bin/python3
"""stage.py SRC CONE DEST MANIFEST: copy each module of CONE (one dotted name per line) from the project-zeros source tree
SRC to DEST/AlpogeZeros/<path>.lean, changing only the import lines: an import of `P.*`, `Q.*` or `Statements.*` becomes
an import of `AlpogeZeros.P.*` (and so on). Writes MANIFEST: the sha256 of every source file as downloaded."""
import hashlib, os, re, sys
src, cone, dest, man = sys.argv[1:5]
imp = re.compile(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)((?:P|Q|Statements)\.[\w.]+)')
rows = []
for m in open(cone).read().split():
    rel = os.path.join(*m.split('.')) + '.lean'
    raw = open(os.path.join(src, rel), 'rb').read()
    rows.append(f'{hashlib.sha256(raw).hexdigest()}  {rel}')
    out = []
    for line in raw.decode('utf-8').splitlines(keepends=True):
        out.append(imp.sub(lambda g: g.group(1) + 'AlpogeZeros.' + g.group(2), line))
    p = os.path.join(dest, 'AlpogeZeros', rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write(''.join(out))
open(man, 'w').write('\n'.join(rows) + '\n')
print(len(rows), 'files staged')
