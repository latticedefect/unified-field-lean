#!/usr/bin/python3
"""stage.py: stage the import cone of ym_gap's `ClassClock` for the port, changing only import lines.

Sources (read as text only):
  W = intake/raw/ym_gap_wick_2026-12-14/YMGap          ym_gap (latticedefect/ym_gap @8fa51115), modules `YMGap.*`
  S = intake/raw/yangmills_ym/submissions/openai-20261028/submission
                                                       OpenAI's Yang-Mills submission, modules `YM.*` and top-level roots
Ported names: `YMGap.X` -> `YmGapWick.X`; a module of S -> `OpenaiYm.<name>`. Modules already in the tree are not staged,
and imports of them become their tree names:
  YM.Analysis.Nonnegative, YM.Hilbert.Kolmogorov     moved raw to Vendor/Whole/Nov11/YangmillsYm (2026-11-11)
  YMGap.ClassField                                    moved raw to Vendor/Whole/Nov17/YmGapNewer
  YMGap.LatticeClasses, YMGap.WalkEntropy             vendored (Definitions/Def_U64_*, Theorems/Thm_YangMills_*); the
                                                       import list is the one the tree's ClassField and Level23 carry
An import of anything else (Mathlib, Lean, ...) is kept. Writes DEST/<path>.lean, HERE/cone.txt (ported names, build order)
and HERE/MANIFEST.sha256 (sha256 of every source file). Run from the repository root.
"""
import hashlib, os, re, sys
W = 'intake/raw/ym_gap_wick_2026-12-14/YMGap'
S = 'intake/raw/yangmills_ym/submissions/openai-20261028/submission'
HERE = 'intake/raw/plans_2026-12-23/openai_ym_port'
DEST = 'Ports/OpenaiYm'
imp = re.compile(r'^(\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)([A-Za-z_][\w.]*)(.*)$', re.S)
TREE_YM = {'YM.Analysis.Nonnegative': ['Vendor.Whole.Nov11.YangmillsYm.Nonnegative'],
           'YM.Hilbert.Kolmogorov': ['Vendor.Whole.Nov11.YangmillsYm.Kolmogorov'],
           'YMGap.ClassField': ['Vendor.Whole.Nov17.YmGapNewer.ClassField']}
# the tree's import list for YMGap.LatticeClasses (with WalkEntropy), as Vendor/Whole/Nov17/YmGapNewer/ClassField.lean has it
cf = [l.split()[1] for l in open('Vendor/Whole/Nov17/YmGapNewer/ClassField.lean') if l.startswith('import ')]
TREE_YM['YMGap.LatticeClasses'] = cf
TREE_YM['YMGap.WalkEntropy'] = ['Definitions.Def_U64_WalkEntropy'] + [m for m in cf if m.startswith('Theorems.Thm_YangMills_Walk_')]

def src(m):
    if m.startswith('YMGap.'):
        return os.path.join(W, *m[6:].split('.')) + '.lean'
    return os.path.join(S, *m.split('.')) + '.lean'

def ported(m):
    return 'YmGapWick.' + m[6:] if m.startswith('YMGap.') else 'OpenaiYm.' + m

order, seen = [], set()
def visit(m):
    if m in seen or m in TREE_YM or not os.path.exists(src(m)):
        return
    seen.add(m)
    for line in open(src(m), encoding='utf-8'):
        g = imp.match(line)
        if g:
            visit(g.group(2))
    order.append(m)
sys.setrecursionlimit(100000)
visit('YMGap.ClassClock')

rows = []
for m in order:
    raw = open(src(m), 'rb').read()
    rel = os.path.relpath(src(m))
    rows.append(f'{hashlib.sha256(raw).hexdigest()}  {rel}')
    out = []
    for line in raw.decode('utf-8').splitlines(keepends=True):
        g = imp.match(line)
        if g and g.group(2) in TREE_YM:
            out.append(''.join(g.group(1) + t + '\n' for t in TREE_YM[g.group(2)]))
        elif g and (g.group(2) in seen):
            out.append(g.group(1) + ported(g.group(2)) + g.group(3))
        else:
            out.append(line)
    p = os.path.join(DEST, *ported(m).split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write(''.join(out))
open(os.path.join(HERE, 'cone.txt'), 'w').write('\n'.join(ported(m) for m in order) + '\n')
open(os.path.join(HERE, 'MANIFEST.sha256'), 'w').write('\n'.join(rows) + '\n')
print(len(order), 'files staged:', sum(m.startswith('YMGap.') for m in order), 'ym_gap,',
      sum(not m.startswith('YMGap.') for m in order), 'OpenAI')
