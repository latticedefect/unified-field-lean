"""Repairs for the strong-BSD cone copied into Ports/OpenaiErh (openai/math @0364b3e0, Mathlib d13f23b7) at this pin
(Lean v4.33.1, Mathlib 0df444a), on top of ../../plans_2026-12-12/openai_erh/port/port_edits.py,
../../plans_2026-12-20/bsd_rank/bsd_port_edits.py and ../../plans_2026-12-27/sac_port/sac_port_edits.py (run those first).
Each change carries `-- PORT:`. Idempotent. Touches only the files this port copied (MANIFEST.sha256 beside it).
1. IMPORTS: a Mathlib module absent at this pin, replaced by the module that holds the same declarations here.
2. SHIM: port_edits.py gives every file using `Measurable.of_eval` a plain `import OAI.PortShim2`; a `module` file cannot
   import a plain file, so in those it is replaced by `import OAI.PortShim3`, the same lemma in the module system.
3. GCONGR: every copied file that uses `gcongr` imports `OAI.PortGCongr` (rule 3 of bsd_port_edits.py, for this cone).
4. EDITS: (file under Ports/OpenaiErh, their text, ours), added as build failures are repaired.
5. RENAMES: their 2026-08 names `Sigma.ι_comp_desc`, `Pi.lift_comp_π` (and `_assoc`), ours `Sigma.ι_desc`, `Pi.lift_π`
   (the repair the SAC port made by hand in 12 files, here on every line of the copied files).
6. TFAE: their `List.TFAE.out` counts from 1, ours from 0; on a line of a copied file that names a `tfae`/`TFAE`
   statement, `.out a b` becomes `.out (a-1) (b-1)` (the SAC port's repair in `Kunneth.lean`, `FP/Universal.lean`).
Usage (repository root): python3 -I intake/raw/plans_2026-12-29/strongbsd_port/strongbsd_edits.py
"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
SRC = os.path.join(ROOT, 'Ports', 'OpenaiErh')
FILES = [l.split('  ', 1)[1].strip()[len('src/'):] for l in open(os.path.join(HERE, 'MANIFEST.sha256')) if l.strip()]
IMPORTS = {
    'Mathlib.Basic.Logic.Basic': ['Mathlib.Logic.Basic'],
    'Mathlib.Data.Set.Lattice.Disjoint': ['Mathlib.Data.Set.Lattice'],
    'Mathlib.MeasureTheory.Measure.Dirac.Def': ['Mathlib.MeasureTheory.Measure.Dirac'],
    'Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic': ['Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients'],
    'Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm': ['Mathlib.RingTheory.Ideal.Norm.AbsNorm'],
    'Mathlib.Topology.Algebra.Group.Subgroup': ['Mathlib.Topology.Algebra.Group.Basic'],
}
EDITS = []
RENAMES = [(r'\bSigma\.ι_comp_desc_assoc\b', 'Sigma.ι_desc_assoc'), (r'\bSigma\.ι_comp_desc\b', 'Sigma.ι_desc'),
           (r'\bPi\.lift_comp_π_assoc\b', 'Pi.lift_π_assoc'), (r'\bPi\.lift_comp_π\b', 'Pi.lift_π')]
IMP = re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s')
n = 0
for f in FILES:
    p = os.path.join(SRC, f)
    s = open(p, encoding='utf-8').read()
    t = s
    ls = t.split('\n')
    is_module = any(l.strip() == 'module' for l in ls[:3])
    out = []
    for l in ls:
        m = re.match(r'^(\s*(?:public\s+)?import\s+)(Mathlib\.\S+)\s*$', l)
        if m and m.group(2) in IMPORTS:
            for new in IMPORTS[m.group(2)]:
                out.append(f'{m.group(1)}{new}  -- PORT: their `{m.group(2)}`, absent at our pin')
            continue
        if is_module and l.startswith('import OAI.PortShim2'):
            out.append('import OAI.PortShim3  -- PORT: `Measurable.of_eval`, absent at our pin (OAI/PortShim3)')
            continue
        if '-- PORT:' not in l:
            r, why = l, []
            for old, new in RENAMES:
                r = re.sub(old, new, r)
            if r != l:
                why.append('their `Sigma.ι_comp_desc`/`Pi.lift_comp_π` (renamed 2026-08 on their pin), ours unrenamed')
            if re.search(r'tfae', r, re.I):
                r2 = re.sub(r'\.out (\d+) (\d+)', lambda m: f'.out {int(m.group(1)) - 1} {int(m.group(2)) - 1}', r)
                if r2 != r:
                    why.append('their `List.TFAE.out` counts from 1, ours from 0')
                r = r2
            if why:
                l = f'{r}  -- PORT: {"; ".join(why)}'
        out.append(l)
    ls = out
    if 'OAI.PortGCongr' not in '\n'.join(ls) and re.search(r'\bgcongr\b', '\n'.join(ls)):
        last = max(i for i, l in enumerate(ls) if IMP.match(l))
        pub = 'public ' if is_module else ''
        ls.insert(last + 1, f'{pub}import OAI.PortGCongr  -- PORT: the `gcongr` tag their pin puts on `Nat.pow_le_pow_right`')
    t = '\n'.join(ls)
    for ef, old, new in EDITS:
        if ef == f and old in t and new not in t:
            t = t.replace(old, new, 1)
    if t != s:
        open(p, 'w', encoding='utf-8').write(t); n += 1
print('files changed:', n)
