def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
R='''## What the record had before this folder

Tom, 2026-12-23: "Check the rotor and genus g work too". Searched after building, over every `*.lean`, `*.md` and `*.tex` in `Vendor`, `Ports`, `Theorems`, `Definitions`,
`intake/raw` (the submissions and the thesis included), `.lake/ym_gap/YMGap`, `dag`, `docs`, `paper`, `literature`: Lee–Yang, rotor, n-vector, O(N), multicomponent, Dunlop, Lieb–Sokal,
XY, Heisenberg, ferromagnet; Grace, Walsh, Szegő, apolar, Asano, Lie ball, stable polynomial; exponential decay, clustering, Dobrushin, correlation, three lines, Harnack; `S³` or unit
quaternions with Haar measure.

| Here | Before |
|---|---|
| spins with `D ≥ 2` components | not found; Lee–Yang was there for Ising spins, `D = 1`: `RH.Ruelle.NSpinFull`, `RH.HeckeLeeYang.leeYang_circle` |
| a Hecke operator as a ferromagnet, with Lee–Yang for it | `RH.HeckeLeeYang` (Ising), and the thesis's remark that `B₂(p)` is one (`intake/raw/thesis_rh/RH_PROOF_PATH_2026-09-11.md`, row 1); the step to rotors is what this folder adds |
| `rotorDecay` | not found; other decay theorems are for the Wilson action at small coupling and no field: `ym_gap`'s `TimeClustering`, `PlaquetteWeightClustering` |
| `map_sphereMap`, `integral_isometry` (the sphere's measure is invariant under rotations) | the same fact in `Ports/OpenaiErh/OAI/Probability/Perceptron/Sphere/SphereIsometryMap.lean` (`sphereIsometryMap_preserving`) and `intake/raw/lattice_collab/src/formal/modern/SphereMeasure.lean` (`sphereRotation_measurePreserving`) |
| `map_toSU` (Haar measure of `SU(2)` is the uniform measure of `S³`) | in Hopf coordinates, in the tree: `hopfIntegral_eq_integral_sunHaar` (`Seth/YMCentre/Compactified/HopfHaarUniqueness.lean`) |
| `grace`, the heat flow, `su2_leeYang`, `wilson_oneDir` | not found |

'''
G='''## What the record had before genus `g`

Searched after building, over the same places as in `plans_2026-12-23/rotor_lee_yang/NOTES.md`: Migdal, Witten zeta, 2D Yang–Mills, heat kernel with gauge or surface, genus with gauge or
moduli, `2g − 2`, pair of pants, flat connections, closed surface, commutator with Haar or character, handle, `a b a⁻¹ b⁻¹`, `ζ(2s ± …)`, `ζ(2g − 2)`.

- Genus one is the record's: Schultz's `torusZ`, `RH.MigdalJoin.migdal_torus`, and 1–12 above. Genus `g` was only in this file, as the next step with its weights and `ζ(2g − 2)`.
- `chiK_glue` and `chiK_handle` rest on Schultz's `schur_junction_native` and `char_orthonormal`; gluing one plaquette on is his `absorb` (`TorusRing.lean`).
- Fusing links of a closed surface, for any gauge group with scalar commutant in the defining representation, is `SphereFusion.integral_fuse` and `SphereRun.Chain.value` of `ym_gap`.
- Not found: a surface of genus `g ≥ 2` or `g = 0`, `surface_glue`, `genusZ_hasSum`, `mellin_ymGenus`, `genus_zeros_on_line`, `tendsto_zero_area`.

'''
EDITS={
'intake/raw/plans_2026-12-23/rotor_lee_yang/NOTES.md':lambda s:rep(s,[("## What is proved\n",R+"## What is proved\n")]),
'intake/raw/plans_2026-12-22/yang_mills_theta/NOTES.md':lambda s:rep(s,[("## SU(3) (`SU3Torus.lean`;",G+"## SU(3) (`SU3Torus.lean`;")]),
}
