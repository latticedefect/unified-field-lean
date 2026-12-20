"""Repairs for the weakBSD cone copied into Ports/OpenaiErh (openai/math @82134501, Mathlib d13f23b7) at this pin
(Lean v4.33.1, Mathlib 0df444a), on top of ../../plans_2026-12-12/openai_erh/port/port_edits.py (run that first).
Each change carries `-- PORT:`. Idempotent: an edit already applied is skipped.
1. IMPORTS: a Mathlib module absent at this pin, replaced by the module holding the same declarations here (checked by
   name with `#check`), or by a port module that states the missing declarations verbatim.
2. EDITS: (file, their text, ours).
3. (applied once during the build, 2026-12-20) every not-yet-built file of the cone that uses `gcongr` imports
   `OAI.PortGCongr`, the `gcongr` tag their pin puts on `Nat.pow_le_pow_right`.
Usage (repository root): python3 -I intake/raw/plans_2026-12-20/bsd_rank/bsd_port_edits.py
"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'Ports', 'OpenaiErh'))
IMPORTS = {
    'Mathlib.Analysis.Matrix.MeasurableSpace': ('OAI.PortMatrixMeasurable', 'their file, stated verbatim in the port'),
    'Mathlib.Topology.Algebra.Group.Order': ('Mathlib.Topology.Algebra.Group.Basic', 'its lemmas are in Group.Basic here'),
    'Mathlib.Topology.Algebra.Group.ContinuousDiv': ('Mathlib.Topology.Algebra.Group.Basic', 'merged into Group.Basic here'),
    'Mathlib.MeasureTheory.Measure.Dirac.Basic': ('Mathlib.MeasureTheory.Measure.Dirac', 'one file here'),
    'Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex': ('Mathlib.Analysis.Convex.StdSimplex', 'compactness of the simplex is there here'),
}
EDITS = [
    ('OAI/Geometry/Convex/FiniteSimplex.lean',
     """theorem isCompact_finiteSimplex (I : Type*) [Fintype I] : IsCompact (finiteSimplex I) := by
  have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext f
  simp only [finiteSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
""",
     """theorem isCompact_finiteSimplex (I : Type*) [Fintype I] : IsCompact (finiteSimplex I) :=
  -- PORT: their proof goes through `Convexity.StdSimplex` (absent here); `finiteSimplex I` is Mathlib's `stdSimplex ℝ I`
  isCompact_stdSimplex ℝ I
"""),
]
IMP = re.compile(r'^(\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?)(\S+)(.*)$')
changed = 0
for d, _, fs in os.walk(os.path.join(SRC, 'OAI')):
    for f in fs:
        if not f.endswith('.lean'): continue
        p = os.path.join(d, f)
        t = open(p, encoding='utf-8').read()
        out = []
        for l in t.split('\n'):
            m = IMP.match(l)
            if m and m.group(2) in IMPORTS and '-- PORT:' not in l:
                new, why = IMPORTS[m.group(2)]
                l = f"{m.group(1)}{new}{m.group(3)}  -- PORT: was `{m.group(2)}`, {why}"
            out.append(l)
        t2 = '\n'.join(out)
        rel = os.path.relpath(p, SRC)
        for ef, old, new in EDITS:
            if ef == rel and old in t2:
                t2 = t2.replace(old, new)
        if t2 != t:
            open(p, 'w', encoding='utf-8').write(t2); changed += 1
print('files changed:', changed)
