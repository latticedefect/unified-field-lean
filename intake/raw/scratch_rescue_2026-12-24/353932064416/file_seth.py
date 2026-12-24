import re,glob
S="Vendor/Whole/Dec18/SethWilsonNotes"
N="intake/raw/plans_2026-12-18/seth_wilson_notes"
files=sorted(glob.glob(S+"/Seth/**/*.lean",recursive=True))
def count(f):
    return sum(1 for l in open(f,encoding="utf-8") if re.match(r'^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s',l))
seth_n=sum(count(f) for f in files); mj_n=count(S+"/MigdalJoin.lean")
print("seth",seth_n,"migdal",mj_n)
ax=open("/private/tmp/claude-501/s/353932064416/scratchpad/seth_axioms.lean",encoding="utf-8").read()
new_imports=[l for l in ax.split("\n") if l.startswith("import ")]
prints=[l for l in ax.split("\n") if l.startswith("#print")]
p=N+"/Axioms.lean"; lines=open(p,encoding="utf-8").read().split("\n")
last_imp=max(i for i,l in enumerate(lines) if l.startswith("import "))
lines=lines[:last_imp+1]+new_imports+lines[last_imp+1:]
txt="\n".join(lines).rstrip("\n")+"\n\n-- His modules moved into the tree (Seth/) and the join (MigdalJoin), 2026-12-22\n"+"\n".join(prints)+"\n"
open(p,"w",encoding="utf-8").write(txt)
p=N+"/NOTES.md"; s=open(p,encoding="utf-8").read()
a="His 2D pieces were rebuilt on our objects; his tree was not imported."
assert a in s
s=s.replace(a,"His 2D pieces were rebuilt on our objects. 34 of his modules were later moved into the tree as well, and `MigdalJoin` joins them to these (last section).")
b="Still cited, in ym_gap and here alike: the passage from the lattice measure to Migdal's expansion."
assert b in s
s=s.replace(b,"The passage from the lattice measure to Migdal's expansion, cited in ym_gap, is proved on his moved-in modules (`RH.MigdalJoin.migdal_torus`, last section).")
sec = """

## His modules in the tree, and the join (`Seth/`, `MigdalJoin`)

Tom, 2026-12-22: "Build MigdalJoin", "Fix and regenerate". Written on 2026-12-19 and committed on 2026-12-22, after its one
failing line (a repeated `rw … at *` in `latticeZ_eq`) was removed.
- `Vendor/Whole/Dec18/SethWilsonNotes/Seth/`: 34 modules of his `yang-mills` branch at `a85548f47b` (`YMCentre.Toy2D`,
  `YMCentre.Compactified`, `YMCentre.LogConvexGap`, `YMIRBasin.ConcreteHaar`, `StatementsV3`), SETHN theorems, moved in
  with their imports renamed. The seven with a copy in `ym_branch_a85548f47b/lean/src/` differ from it only in imports and one
  docstring line (`Compactified/HopfHaar.lean`); the other 27 have no copy in the repository. `Toy2D/CentreDecay` is not
  among them.
- `Vendor/Whole/Dec18/SethWilsonNotes/MigdalJoin.lean`, `RH.MigdalJoin`, MJN theorems, on his `Toy2D.Torus` and the record's
  `RH.WilsonTorus`, `YangMills.TorusTwoD`, `RH.WilsonLoops`:
  - his coefficients are the record's Wilson ratios, `ĉ_k(β) = κ_k(β) = W_k(β/2)` (`cHat_eq_decayRatio`,
    `kappa_eq_decayRatio`; his plaquette weight is `e^{β·½ Re tr U}`, so his `β` is twice the record's);
  - **Migdal's expansion on the lattice**: for the `(m + 1) × (n + 1)` torus with product Haar measure on SU(2),
    `Z/Z_β^A = Σ_j W_j(β/2)^A` (`migdal_torus`), ym_gap's `TorusTwoD` with the Wilson weights; with the 't Hooft twist,
    `Σ_k (−1)ᵏ W_k(β/2)^A` (`migdal_torus_twisted`);
  - the lattice torus is confined at the string tension: its time defect at its own period is at most
    `2 W₁(β/2)^{L² − 1} s(1)` (`latticeZ_eq`, `lattice_torus_P_le`);
  - the conjugation average is the Haar Schur integral (`schur_eq_conjAvg`), and the one-link class law is the Haar plaquette
    law (`wilsonLaw_eq_haar`).
- Axioms: every one of the ALLN theorems prints a subset of the standard three (`Axioms.lean`, `axioms.out`).
"""
s=s.rstrip("\n")+sec.replace("SETHN",str(seth_n)).replace("MJN",str(mj_n)).replace("ALLN",str(seth_n+mj_n))
open(p,"w",encoding="utf-8").write(s)
p="dag/STATE.md"; s=open(p,encoding="utf-8").read()
r1="still cited, in both: the lattice measure to Migdal's expansion;"
r2="and his Toy2D cylinder/torus transfer statements;"
r3="closure 37 modules, not ported;"
for r in (r1,r2,r3): assert s.count(r)==1, r
s=s.replace(r1,"the lattice measure to Migdal's expansion, cited in ym_gap, proved on his moved-in Toy2D (`RH.MigdalJoin.migdal_torus`: the (m+1)x(n+1) lattice torus with product Haar measure on SU(2) has Z/Z_beta^A = sum_j W_j(beta/2)^A, ym_gap's TorusTwoD with the Wilson weights; `migdal_torus_twisted`; `lattice_torus_P_le`, the lattice torus confined at the string tension; `schur_eq_conjAvg`, `wilsonLaw_eq_haar`);")
s=s.replace(r2,"and his Toy2D cylinder transfer statements;")
s=s.replace(r3,"34 of its modules (Gap included, CentreDecay not) moved into `Vendor/Whole/Dec18/SethWilsonNotes/Seth/` with imports renamed, "+str(seth_n)+" theorems, standard axioms;")
open(p,"w",encoding="utf-8").write(s)
p="scripts/viewer.py"; s=open(p,encoding="utf-8").read()
a="    'RH.QuaternionRung': 4,\n"
assert a in s and "'YMCentre'" not in s
s=s.replace(a,a+"    'RH.MigdalJoin': 4, 'YMCentre': 4, 'YMIRBasin': 4, 'StatementsV3': 4,\n")
open(p,"w",encoding="utf-8").write(s)
p="dag/backlog.tsv"; s=open(p,encoding="utf-8").read()
if not s.endswith("\n"): s+="\n"
s+=("UNFILED(no door: RH.MigdalJoin (Tom: \"Build MigdalJoin\", \"Fix and regenerate\"), Seth Schultz's lattice torus on SU(2) Haar measure joined to the record: his c_k(beta) = kappa_k(beta) = W_k(beta/2) (cHat_eq_decayRatio, kappa_eq_decayRatio), Migdal's expansion Z/Z_beta^A = sum_j W_j(beta/2)^A, ym_gap's TorusTwoD with the Wilson weights (migdal_torus), the 't Hooft twist (migdal_torus_twisted), the lattice torus confined at the string tension (latticeZ_eq, lattice_torus_P_le), the conjugation average as the Haar Schur integral (schur_eq_conjAvg), the one-link class law as the Haar plaquette law (wilsonLaw_eq_haar))"
    +"\t"+str(mj_n)+"\t0\t"+S+"/MigdalJoin.lean\n")
for f in files:
    mod=f[len(S)+1:-5].replace("/",".")
    s+="UNFILED(feeds RH.MigdalJoin: Seth Schultz's "+mod+" @ a85548f47b, moved in with imports renamed (Tom: \"Build MigdalJoin\"))\t"+str(count(f))+"\t0\t"+f+"\n"
open(p,"w",encoding="utf-8").write(s)
print("done")
