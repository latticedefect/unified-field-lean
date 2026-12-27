"""Rule 3 of the weakBSD port (../../plans_2026-12-20/bsd_rank/bsd_port_edits.py), for the SAC cone: every not-yet-built file
of the cone that uses `gcongr` imports `OAI.PortGCongr`, the `gcongr` tag their pin (Mathlib d13f23b7) puts on
`Nat.pow_le_pow_right`; without it our `gcongr` leaves side goals `1 ≤ 2`. Idempotent. Applied 2026-12-27 during the build.
Usage (repository root): python3 -I intake/raw/plans_2026-12-27/sac_port/sac_gcongr.py <file listing unbuilt modules>
"""
import os, re, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
mods = [l.strip() for l in open(sys.argv[1]) if l.strip().startswith('OAI.NumberTheory.BirchSwinnertonDyer.')]
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s')
n = 0
for m in mods:
    p = os.path.join(ROOT, 'Ports', 'OpenaiErh', *m.split('.')) + '.lean'
    s = open(p, encoding='utf-8').read()
    if 'OAI.PortGCongr' in s or not re.search(r'\bgcongr\b', s): continue
    ls = s.split('\n')
    last = max(i for i, l in enumerate(ls) if IMP.match(l))
    pub = 'public ' if any(l.strip() == 'module' for l in ls[:3]) else ''
    ls.insert(last + 1, f'{pub}import OAI.PortGCongr  -- PORT: the `gcongr` tag their pin puts on `Nat.pow_le_pow_right`')
    open(p, 'w', encoding='utf-8').write('\n'.join(ls)); n += 1
print('files changed:', n)
