def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
NEW='''## What the record had before this folder

Tom, 2026-12-23: "pretty sure we have all of this". The searches made before building were by too few names and missed most of the following, all in
`ym_gap` (`.lake/ym_gap/YMGap/`; `Z2Torus`, `CycleCount`, `SectorCyclesQ` and `ZNDuality` also in `intake/raw/ym_gap_wick_2026-12-14/YMGap/`), which is not in the built tree.

| Here | Before |
|---|---|
| `faceCode` over `ℤ/2`, `planeWord_mem`, `wrap_plane` | `Z2Torus`: the 2-cycles `kerT (d1 n)`, `torus_mem_kerT`, `cotorus_dot_torus`; `Z2Vacua.coset_injective`: the 64 classes are distinct modulo cubes; `Z2FluxFano`: the classes as 't Hooft's twists |
| the dimension `3L⁴ + 3` (quick test here) | a theorem over `ℤ/2`: `CycleCount.card_kerT`, `2^(3V + 3)` 2-cycles for any four periods |
| `codeword_decomp` over `ℤ/2` | not found as a statement, but it follows from those counts |
| signs, `ℤ/N` | `SectorCyclesQ` (signed coboundaries and 2-cycles for every `q`), `ZNDuality` |
| `merge`, `cap_up`, the value `1/d⁴` of a cube in the defining representation | `SphereFusion.integral_fuse` and `SphereRun.Chain.value`: links fused one by one, for any gauge group with only scalar commutant; a cube is a case of it that is not written there |
| `neutral`, `colour_conserved` | `SphereValue.integral_prodTr_eq_zero`: the centre kills a product of traces with the wrong net use of a link |
| `quark_irr` | `SpecialUnitary.scalarCommutant_suGauge` |
| baryon, meson and two quarks modulo three | the thesis's `GaugeGroupFCC` (`baryon_triality`, `meson_triality`), as arithmetic |
| the tetracode's weights, `4·6 + 8·27 = 240` | the thesis's `SpinlessBootstrap`, as arithmetic; the first copy of `A₂` in `E₈` and its pairing with the rest: `RH.WallFlux` |

Not found before, by the names in the search above and `tetracode`, `A₂⁴`, `SU(3)⁴`, glue, triality, baryon, Schur, Peter–Weyl, Bianchi, 2-cycle, toric, winding, 't Hooft, genus:
the decomposition over every ring and its use for the colour of `SU(N)` (`codeword_decomp`, `colour_pattern`); the cube for any irreducible flux and for unequal ones
(`cube_flux`, `cube_colour`); cubes that share a face (`four_cubes`, `three_cubes_baryon`); `flux_sum`, `colour_sum`; the integral `baryon`; `e8_glue`, `roots_states`,
`centre_invisible`. Everything of this folder is stated on the tree's `StatementsV3` lattice, `ym_gap` on OpenAI's.

'''
EDITS={
'intake/raw/plans_2026-12-23/cube_glue/NOTES.md':lambda s:rep(s,[
 ("## What is proved for `SU(2)`\n",NEW+"## What is proved for `SU(2)`\n"),
 ("The\ndimensions are not in Lean.","The\ndimensions are not in this folder; over `ℤ/2` the count is `CycleCount.card_kerT` of `ym_gap`."),
 ("no Schur orthogonality or cube of `SU(3)`.","no Schur orthogonality for a general flux of `SU(3)`; the fusion of links for the defining representation is in `ym_gap` (first section)."),
 ("; no cube of `SU(2)` faces.","; the cubes and cycles of `ym_gap` were missed (first section).")]),
'dag/STATE.md':lambda s:rep(s,[("(`codeword_decomp`, `faceCode_eq`, `planes_free`), over any commutative ring and every `L`. **The tetracode**","(`codeword_decomp`, `faceCode_eq`, `planes_free`), over any commutative ring and every `L`; over `ℤ/2` the 2-cycles, their six classes and their number are `ym_gap`'s (`Z2Torus`, `Z2Vacua`, `CycleCount.card_kerT`), and its `SphereRun.Chain.value` fuses links for the defining representation (NOTES, first section). **The tetracode**")]),
}
