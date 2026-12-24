def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def after(s,key,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if l.endswith(key)]; assert len(i)==1,(key,i)
    L[i[0]+1:i[0]+1]=[n for n in new if n not in L]; return '\n'.join(L)
D='Vendor/Whole/Dec22/YangMillsTheta/'; MD='Vendor.Whole.Dec22.YangMillsTheta.'
EDITS={
'Vendor.lean':lambda s:after(s,'import '+MD+'EisensteinCount',['import '+MD+'GenusGlue','import '+MD+'GenusZeta']),
'scripts/intake_modules.tsv':lambda s:after(s,'\t'+D+'EisensteinCount.lean\t\t.\t\t\t',[f'{MD}{m}\t{D}{m}.lean\t\t.\t\t\t' for m in('GenusGlue','GenusZeta')]),
'dag/backlog.tsv':lambda s:after(s,'\t'+D+'LatticeZeta.lean',[
 'UNFILED(feeds the door RH.YangMillsTheta.riemannHypothesis_iff_genus (Tom: "Build genus g"): SU(2) lattice Yang-Mills on a surface of genus g with n + 1 plaquettes, built plaquette by plaquette and handle by handle on product Haar measure (disc, surface, genusZ); surfaces glue along their loops (surface_glue); Migdal\'s sum with (k + 1)^(2-2g), with and without flux (genusZ_hasSum); genus one is torusZ (genusZ_one_eq_torusZ); the continuum limit (tendsto_genus, tendsto_genus_twisted))\t23\t0\t'+D+'GenusGlue.lean',
 'UNFILED(door RH.YangMillsTheta.riemannHypothesis_iff_genus: the area transform in genus g is Gamma(s) zeta(2s + 2g - 2) (mellin_ymGenus, with flux mellin_ymGenusTwisted), its continuation is unique (genus_continuation) and vanishes in 1 - g < Re s < 3/2 - g only on Re s = 5/4 - g, by RH.riemann_hypothesis (genus_zeros_on_line); at zero area zeta(2g - 2) for g >= 2 (tendsto_zero_area))\t17\t0\t'+D+'GenusZeta.lean']),
'dag/STATE.md':lambda s:rep(s,[
 ('LatticeZeta, HeckeLimit, SU3Torus, EisensteinCount}`, `RH.YangMillsTheta`, `RH.SU3Torus`, `RH.EisensteinCount`, 129 theorems','LatticeZeta, HeckeLimit, SU3Torus, EisensteinCount, GenusGlue, GenusZeta}`, `RH.YangMillsTheta`, `RH.SU3Torus`, `RH.EisensteinCount`, 169 theorems'),
 ('Two dimensions only; genus `g` and the SU(3) lattice limit are not done |','**Genus `g`** (Tom: "Build genus g", `GenusGlue.lean`, `GenusZeta.lean`, 40 theorems): the lattice surface is built on product Haar measure one plaquette and one handle at a time, surfaces glue along their loops (`surface_glue`: genera and plaquettes add), and `Z/Z_β^A = Σ_k (±1)^k (k + 1)^{2−2g} κ_k^A` (`genusZ_hasSum`; genus one is `torusZ`, `genusZ_one_eq_torusZ`); its continuum limit (`tendsto_genus`) has the area transform `Γ(s) ζ(2s + 2g − 2)` (`mellin_ymGenus`), whose continuation vanishes in `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g`, by the root (`genus_zeros_on_line`; `riemannHypothesis_iff_genus` for each `g`), and at zero area it is `ζ(2g − 2)` for `g ≥ 2` (`tendsto_zero_area`). Two dimensions only; the SU(3) lattice limit is not done |'),
 ('(`RH.YangMillsTheta.ymTorus_zeros_on_line`); genus `g` is not in Lean (NOTES).','(`RH.YangMillsTheta.ymTorus_zeros_on_line`), as does every closed surface of genus `g` (`genus_zeros_on_line`).')]),
'intake/raw/plans_2026-12-23/rotor_lee_yang/NOTES.md':lambda s:rep(s,[
 ('so the line would be `Re s = 5/4 − g`; the formula was checked\nat `g = 0, 1, 2, 3`, and genus `g` is not in Lean.','and the zeros of its continuation in\n`1 − g < Re s < 3/2 − g` are on `Re s = 5/4 − g` (`RH.YangMillsTheta.genus_zeros_on_line`, from the lattice by `tendsto_genus`).')]),
'intake/raw/plans_2026-12-22/yang_mills_theta/NOTES.md':lambda s:rep(s,[
 ('- It is two-dimensional and on a torus.','- It is two-dimensional, on closed surfaces.'),
 ('''- Closed surfaces of genus `g`: the weights become `(k + 1)^{2−2g} e^{−k(k+2)t}`, and at zero area the sum is `ζ(2g − 2)`.
  Needs the genus-`g` lattice, which is not in the tree.
''',''),
 ('## SU(3) (`SU3Torus.lean`;','''## Genus `g` (`GenusGlue.lean`, `GenusZeta.lean`; Tom, 2026-12-23: "we have the geometry and the glueing of the flux", "Build genus g")

40 theorems in `RH.YangMillsTheta`, in `Axioms.lean` / `axioms.out` with the rest of the folder (169 theorems), all on
`[propext, Classical.choice, Quot.sound]` or fewer. No theorem has an open input.

1. **The lattice surface.** `disc β n` is `n + 1` plaquettes with the Wilson weight, each glued to the last along one link; `surface β (g + 1) n`
   glues a handle on `surface β g n`, two links `a, b` with holonomy `a b a⁻¹ b⁻¹`; `genusZ β g n tw` closes the loop on `±1`. All links are
   integrated over `sunHaar 2`. The closed surface has `n + 1` faces, `2g + n` links and one vertex.
2. **The gluing.** `∫ χ_j(U) χ_k(U⁻¹W) dU = δ_jk χ_k(W)/(k + 1)` (`chiK_glue`) and `∫∫ χ_k(a b a⁻¹ b⁻¹ W) = χ_k(W)/(k + 1)²` (`chiK_handle`), both from
   Schur's junction `schur_junction_native`. So surfaces glue along their loops, genera and plaquettes adding (`surface_glue`).
3. **Migdal's sum** (`genusZ_hasSum`): `Z/Z_β^{n+1} = Σ_k (−1)^{k tw} (k + 1)^{2−2g} κ_k^{n+1}`. At `g = 1` it is the lattice torus `torusZ` with the same
   number of plaquettes (`genusZ_one_eq_torusZ`), a different cell structure.
4. **The continuum limit** (`tendsto_genus`, `tendsto_genus_twisted`): `ymGenus g t = Σ_k (k + 1)^{2−2g} e^{−k(k+2)t}`.
5. **The transform** (`mellin_ymGenus`): `Γ(s) ζ(2s + 2g − 2)` for `Re s > max(0, 3/2 − g)`; with flux the factor `1 − 2^{3−2g−2s}`.
6. **The zeros.** For `g ≥ 2` the strip is outside the region where the integral converges, so the statement is for the analytic continuation, which is unique
   on the plane without the poles (`genus_continuation`). It vanishes in `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g` (`genus_zeros_on_line`), and for
   each `g` that is equivalent to `RiemannHypothesis` (`riemannHypothesis_iff_genus`). The input is the proved root: nothing here proves it from the
   gauge theory.
7. **Zero area** (`tendsto_zero_area`): `ζ(2g − 2)` for `g ≥ 2`; `π²/6` in genus two (`tendsto_zero_area_two`).

`scratch/genus_check.py`, `.out`: quick test, not a receipt. The lattice integral of `genusZ` sampled from Haar measure against the sum of 3, in eight
cases with `g = 0, …, 3`: all within 1.1 standard errors.

Not covered: four dimensions, where the fluxes through the faces of each cube are tied; SU(3).

## SU(3) (`SU3Torus.lean`;''')]),
}
