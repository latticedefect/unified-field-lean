"""Writes Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean from upstream/SelbergZerosFull.lean.

Source, byte-identical under upstream/: SelbergZerosFull.lean (A. Henriksson, Zenodo record 25378276, CC BY 4.0; written for
Lean 4.28.0 / Mathlib v4.28.0; 338,965 bytes, md5 b6bee4dd3daf28aa48114a159372a80b).

The tree file is the upstream text with
1. a header comment inserted right after the import block (source, record, license, generator);
2. EDITS from edits.py: (upstream text occurring exactly once, replacement), for the differences between Lean 4.28.0 /
   Mathlib v4.28.0 and our pin (Lean v4.33.1 / Mathlib 0df444a). Every replacement carries a `-- PORT:` comment.
This script is the only writer of the tree file.
Usage (from the repository root): /usr/bin/python3 -I intake/raw/plans_2026-12-19/selberg_counterexample/prepare.py
"""
import hashlib, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SRC = os.path.join(HERE, 'upstream', 'SelbergZerosFull.lean')
OUT = os.path.join(ROOT, 'Vendor', 'Whole', 'Dec19', 'SelbergCounterexample', 'SelbergZerosFull.lean')
sys.path.insert(0, HERE)
from edits import EDITS  # [(upstream text, ours)]

HEADER = '''
-- PORT: SelbergZerosFull.lean by A. Henriksson, Zenodo record 25378276 (https://zenodo.org/records/25378276),
-- license CC BY 4.0; written for Lean 4.28.0 / Mathlib v4.28.0, ported to Lean v4.33.1 / Mathlib 0df444a.
-- Byte-identical source: intake/raw/plans_2026-12-19/selberg_counterexample/upstream/SelbergZerosFull.lean.
-- Written by intake/raw/plans_2026-12-19/selberg_counterexample/prepare.py from edits.py; every change is marked
-- `-- PORT:` (log: intake/raw/plans_2026-12-19/selberg_counterexample/PORT_LOG.md). Do not edit by hand: regenerate.'''

raw = open(SRC, 'rb').read()
assert hashlib.md5(raw).hexdigest() == 'b6bee4dd3daf28aa48114a159372a80b', 'upstream copy changed'
t = raw.decode('utf-8')
for (a, b) in EDITS:
    n = t.count(a)
    assert n == 1, (a[:200], n)
    t = t.replace(a, b)
ls = t.split('\n')
k = max(i for i, l in enumerate(ls[:200]) if l.startswith('import '))
ls[k + 1:k + 1] = HEADER.split('\n')
os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, 'w', encoding='utf-8').write('\n'.join(ls))
print('wrote', os.path.relpath(OUT, ROOT), 'with', len(EDITS), 'edits')
