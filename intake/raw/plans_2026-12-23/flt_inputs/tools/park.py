#!/usr/bin/env python3
"""park.py: rename each laid-out file not yet built from `<path>.lean` to `<path>.lean.wait`.

Other sessions share this working tree. scripts/mk_roots.sh writes an `import` into Vendor.lean for every `.lean` file under
Vendor/, and Lake's `Vendor` glob builds every one; a laid-out file that is not built (and not committed) would then be
imported by a root that main does not hold. A parked file is seen by neither. build.py renames the files of a round back to
`.lean` before it builds them, and parks again a file that fails. Files already built (../build/build_log.tsv) are left
alone. Run from the repository root."""
import os

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
built = set()
for line in open(os.path.join(HERE, 'build', 'build_log.tsv')):
    m, s = line.split('\t')[:2]
    (built.add if s == 'built' else built.discard)(m)
n = 0
for rel in open(os.path.join(HERE, 'build', 'written.txt')).read().split():
    if 'Vendor.FLT.' + rel[:-5].replace('/', '.') in built:
        continue
    dst = os.path.join('Vendor/FLT', rel)
    if os.path.exists(dst):
        assert not os.path.exists(dst + '.wait'), dst
        os.rename(dst, dst + '.wait')
        n += 1
print(n, 'files parked')
