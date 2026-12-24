#!/usr/bin/env python3
"""preamble.py: give each laid-out file not yet built the options the Fermat repository builds every file with.

The upstream lakefile (anthropics/fermats-last-theorem @ 6e837e753555, `lakefile.lean`, Lean v4.33.1 as here) sets, for the
whole package, `autoImplicit false` (this repository's package sets it too), `maxHeartbeats 4000000`,
`synthInstance.maxHeartbeats 400000` and `backward.isDefEq.respectTransparency.types false`. This repository's `Vendor` library
sets none of the last three, so each laid-out file gets them as `set_option` lines right after its imports, with a `-- PORT:`
line; these are the three lines Vendor/P2M's copies of Prove2me files carry. A `set_option` inside the file still overrides
them, as upstream. Files already built (../build/build_log.tsv) are left alone. The files changed are listed in
../build/preamble.txt. Run from the repository root."""
import os

HERE = 'intake/raw/plans_2026-12-23/flt_inputs'
NOTE = ('-- PORT: the options the Fermat repository\'s lakefile sets for every file (this repository\'s Vendor library '
        'sets none of them)\n')
PRE = ('set_option maxHeartbeats 4000000\nset_option synthInstance.maxHeartbeats 400000\n'
       'set_option backward.isDefEq.respectTransparency.types false\n')
built = set()
for line in open(os.path.join(HERE, 'build', 'build_log.tsv')):
    m, s = line.split('\t')[:2]
    (built.add if s == 'built' else built.discard)(m)
listed = os.path.join(HERE, 'build', 'preamble.txt')
done = set(open(listed).read().split()) if os.path.exists(listed) else set()
n = 0
for rel in open(os.path.join(HERE, 'build', 'written.txt')).read().split():
    if 'Vendor.FLT.' + rel[:-5].replace('/', '.') in built or rel in done:
        continue
    dst = os.path.join('Vendor/FLT', rel)
    lines = open(dst, encoding='utf-8').read().splitlines(keepends=True)
    last, depth = -1, 0
    for i, ln in enumerate(lines):
        s = ln.strip()
        if depth or s.startswith('/-'):
            depth = max(depth + s.count('/-') - s.count('-/'), 0)
        elif s.startswith('import '):
            last = i
        elif s and not s.startswith('--'):
            break
    assert last >= 0, ('no import line', dst)
    lines.insert(last + 1, NOTE + PRE)
    open(dst, 'w', encoding='utf-8').write(''.join(lines))
    done.add(rel)
    n += 1
open(listed, 'w').write('\n'.join(sorted(done)) + '\n')
print(n, 'files given the upstream options;', len(done), 'in', listed)
