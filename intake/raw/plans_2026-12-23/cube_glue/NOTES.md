# cube_glue: how the flux through the cubes of the 4D lattice is tied (2026-12-23)

Tom, 2026-12-23: "we have the geometry and the glueing of the flux", "Build the cube gluing in 4D",
"push this to be in colour charge  gauge", "adn teh codes ?", "Build the lattice code", "Build the tetracode".

The Lean is in the tree: `Vendor/Whole/Dec23/CubeGlue/{CubeFlux, FluxSum}.lean`, namespace `RH.CubeGlue`, 56 theorems (`SU(2)`), and
`{Colour, ColourCube, ColourSum}.lean`, namespace `RH.ColourGlue`, 69 theorems (`SU(N)`, colour `SU(3)`), and
`LatticeCode.lean`, namespace `RH.CubeGlue`, 54 theorems (the code), and `{Tetracode, TetracodeRoots}.lean`, namespace
`RH.ColourGlue`, 35 theorems (four colours into `E₈`), imported by `Vendor.lean`. `Axioms.lean` prints the axioms of each into `axioms.out`: all `[propext, Classical.choice, Quot.sound]` or fewer. No theorem has an
open input. It is on the tree's own 4D lattice: `StatementsV3.plaquetteHolonomy`, `latticeHaar 2 L`, `wilsonAction 2 L β`, `wilsonPartitionFunction 2 L β`,
and on the characters of `YMCentre.Toy2D`.

`χ_k` of the holonomy of a face is read as `k` units of flux through it.

## What the record had before this folder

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

## What is proved for `SU(2)`

| Theorem | Statement |
|---|---|
| `link_average`, `merge` | one link may be integrated first; two faces that share it then carry one flux and become one face, over `k + 1` |
| **`cap_up`, `cap_down`** | on a cube, integrating the four links round one face glues that face and the four sides onto the opposite one: one flux `a` on all five, and `χ_a` of the opposite face over `(a + 1)⁴`. The word closes by the cube's Bianchi identity |
| **`cube_flux`** | the six faces of a cube carry one flux: the integral is `1/(a + 1)⁴` if all six are `a`, zero otherwise (`L ≥ 2`) |
| **`four_cubes`** | four cubes meet at a face in four dimensions (`±ρ`, `±σ`): with fluxes `a₁, …, a₄` on them and any `f` on the face, `∏ 1/(a_i + 1)⁴ · ∫ χ_{a₁} χ_{a₂} χ_{a₃} χ_{a₄} f` over the group (`L ≥ 3`) |
| `chi_mul`, `triple` | Clebsch and Gordan's rule, and three fluxes at a face: one way if the sum is even and each is at most the sum of the other two, none otherwise |
| `two_cubes` | two cubes at right angles on one face, in closed form |
| **`flux_sum`** | for every `β > 0` and `L`, `Z/(e^{−β} Z_β)^{6L⁴}` is the absolutely convergent sum over all `k : Face L → ℕ` of `∏_p (k_p + 1) κ_{k_p}(β) · fluxAmp k` |
| **`flux_even`** | `fluxAmp k ≠ 0` only if the fluxes of the faces at each link have an even sum |
| `fluxAmp_cube` | on assignments supported on one cube, `fluxAmp` is the value of `cube_flux` |

## Against two dimensions

In 2D two faces meet at a link, so the flux is one number on a connected surface, and the partition function is one sum over it
(`RH.YangMillsTheta.genusZ_hasSum`), with `Γ(s) ζ(2s + 2g − 2)` as its area transform. In 4D six faces meet at a link and four cubes at a face. The flux is
equal around a cube, but where cubes meet it combines by Clebsch and Gordan's rule, so the partition function is a sum over one number for each face.

## The colour group (`Colour`, `ColourCube`, `ColourSum`)

A flux is an irreducible continuous representation of `SU(N)` (`Flux N`: only the scalars commute with it). `SU(2)` fluxes are their own opposites; in `SU(3)`
a face read the other way round carries the opposite colour (`Flux.bar`, `char_bar`), so the faces of the cube are read outwards all round.

| Theorem | Statement |
|---|---|
| `glue_same`, `glue_apart` | Schur's orthogonality for `SU(N)` with `sunHaar N`: one flux across a shared link, over its dimension; inequivalent fluxes integrate to zero |
| `quark_irr`, `colours_apart` | only scalars commute with `SU(N)`; the fluxes `1, 3, 3̄` of `SU(3)` are irreducible and pairwise inequivalent |
| `exists_nality`, `neutral` | every flux has a charge modulo `N` under the centre (triality for `N = 3`); fluxes combine to nothing at a face only if the charges add to a multiple of `N` |
| `meson`, `no_diquark`, **`baryon`** | in `SU(3)`: `3` and `3̄` combine to nothing in one way, `3` and `3` in none, and three `3`s in one, `∫ (tr U)³ dU = 1` |
| **`cube_colour`** | for any family of pairwise inequivalent fluxes of `SU(N)`: the six faces of a cube of the 4D lattice carry one flux, with weight `1/(dim)⁴`, and any other six integrate to zero |
| **`colour_cube`** | for `SU(3)` with `1, 3, 3̄`: `1`, `1/81`, `1/81`, and zero when the faces do not agree |
| `four_cubes`, **`three_cubes_baryon`** | the four cubes at a face, for any four fluxes; three cubes with one unit of colour each can end on a common face that carries nothing, with weight `1/81³` |
| **`colour_sum`** | for every real `β`, `N ≥ 1` and `L`, `Z/e^{−6βL⁴}` for `wilsonAction N L β` is the absolutely convergent sum over the numbers of lines of colour and anticolour through each face, with weights `(β/2N)^k/k!` |
| **`colour_conserved`** | a choice of lines contributes only if the net colour that turns round each link is a multiple of `N` |

`colour_sum` counts lines (powers of `tr U` and `tr U⁻¹`), not irreducible fluxes: the expansion in all irreducible fluxes of `SU(N)` needs their
classification or Peter–Weyl, which is not here. The octet (`8`, the colour of the gluon) is not among the fluxes proved irreducible.

`Colour.quark_irr` is `YangMills.SpecialUnitary.scalarCommutant_suGauge` of `ym_gap` (`intake/raw/ym_gap_wick_2026-12-14/YMGap/`) by the same argument, on
`StatementsV3.SUN N`.

## The lattice code (`LatticeCode`)

A word gives an element of a commutative ring `R` to each face of `(ℤ/L)⁴`; it obeys the rule at a link when its sum over the faces that turn round the link is
zero (`turn`, the sign in which the face runs along the link). `faceCode R L` is the code of the words that obey the rule at every link. Everything here is
for every `R` and every `L ≥ 1`.

| Theorem | Statement |
|---|---|
| **`colour_codeword`**, **`flux_codeword`** | a pattern that contributes to the 4D partition function is a codeword: the net colour of `SU(N)` over `ℤ/N`, the fluxes of `SU(2)` over `ℤ/2` |
| `cubeWord_mem`, `cubeWord_weight` | a cube, read outwards, is a codeword, of weight six for `L ≥ 2` |
| `planeWord_mem`, `card_pair` | a plane that wraps round the lattice is a codeword; there are six pairs of directions |
| `wrap`, `wrap_cube`, `wrap_plane` | 't Hooft's flux through a pair of directions: zero on cubes, one on its own plane, zero on the other five |
| **`codeword_decomp`** | every codeword is a combination of cubes plus its six wrapped fluxes times the six planes |
| **`faceCode_eq`**, `planes_free` | the code is generated by the cubes and the six planes, and no combination of the planes except zero is made of cubes |
| `mem_cubes_iff` | a codeword is made of cubes exactly when its six wrapped fluxes vanish |
| **`colour_pattern`** | so the net colour of a pattern that contributes is cubes plus wrapped flux |

The proof (`div_lift3`, `fill_mem`): a word that obeys the rule can be slid along one direction by adding cubes, until its faces along the direction are constant in it
and the others are gathered at one height. After the four directions only the six planes are left (`flat_eq`).

`scratch/lattice_code.py`, `.out`: quick test, not a receipt. For `L = 2, 3` modulo 2 and 3 the code has dimension `3L⁴ + 3` and the cubes span `3L⁴ − 3`. The
dimensions are not in this folder; over `ℤ/2` the count is `CycleCount.card_kerT` of `ym_gap`. As a code with six wrapped classes on the faces of the 4D torus it is, as far as known here, the 4D toric code of the literature; that
was not looked up. 2026-12-25: `Vendor/Whole/Dec25/ToricCode/` proves its distance (`sq_le_weight`: a codeword not made of cubes has at least `L²` nonzero
faces, `planeWord_weight`: a plane has exactly `L²`) and that it is the tensor square of the 2D toric code of the edges of `(ℤ/L)²` (`rule_first`,
`rule_second`, `codeword_tensor_decomp`: the six planes are `1 + 4 + 1` products). Over `ℤ/2` the `L²` bound was already in ym_gap, on the dual side
(`Z2Peierls.piece_card_ge`).

Against the record's codes: the Hamming and Golay codes are doubly even and a cube has weight six, so this code is in neither.

## The tetracode (`Tetracode`, `TetracodeRoots`)

The thesis has the code's weight and self-orthogonality and the count `4·6 + 8·27 = 240` as an identity
(`intake/raw/thesis_final_2026-11-17/lean/Framework/Substrate/SpinlessBootstrap.lean`, `tetracode`, `gluing_counts_three_ways`). Here the code is glued to the record's `E₈`
(`RH.GluedGenus.InE8Dbl`, doubled coordinates) and its slots are the colour fluxes above.

| Theorem | Statement |
|---|---|
| `card_tetracode`, `tetracode_weight`, **`tetracode_dual`** | the words `(a, b, a + b, a + 2b)` over `ℤ/3`: nine, every one but zero of weight three, and the code is its own dual |
| `colourRoot_gram` | four copies of `A₂` in `E₈`, orthogonal to one another; the first is the one of `RH.WallFlux` (`slot_zero`: the charge is minus its class) |
| **`e8_glue`** | a rational vector is in `E₈` exactly when it pairs to integers with the four copies and its four charges are a word of the tetracode |
| `slots_zero_iff` | the vectors of `E₈` with no charge are the four copies of `A₂` |
| **`roots_states`** | the roots with charges `w ≠ 0` are, one for one, the choices of a state of the flux `w i` (one of `1`, three of `3`, three of `3̄`) in each slot |
| **`card_rootsOf`**, `roots_dim`, **`card_rootsOf_zero`** | so 27 of the 240 roots for each of the eight words other than zero, the product of the dimensions of the four fluxes, and 24 for zero |
| **`centre_invisible`** | a central element of `SU(3)⁴` acts trivially on the colour fluxes of all nine words exactly when it is a word of the tetracode |

It is about the lattice, its roots and the centre: the Lie group `E₈` and its subgroup `SU(3)⁴` are not built. It is a different code from the lattice code above: that one
is on the faces of the 4D lattice, this one on four copies of the colour group.

`scratch/tetracode_check.py`, `.out`: quick test, not a receipt. The 240 roots listed and sorted by their charges.

## What it does not say

- For a general assignment `fluxAmp` is an integral, not a product over cubes: where cubes share edges as well as faces the recoupling (6j) symbols
  enter, and they are not here.
- `faceCode` is a condition for a pattern to contribute, not a sufficient one: a codeword can still integrate to zero.
- `flux_even` is the parity part of flux conservation at a link. The inequality (each flux at most the sum of the others at that link) is proved at a
  shared face only (`triple`), not at a link.
- No transform to `ζ`, no statement on zeros, and no bound on the gap follows.

## Checks

`scratch/cube_check.py`, `.out`: quick test, not a receipt. Haar links sampled (10⁶): one cube with flux 1 and 2, one cube with a changed face, two cubes
at right angles, and the group integrals at a face, all against the values above. `scratch/colour_check.py`, `.out`: the same for `SU(3)` (3·10⁵): the cube with
colour outwards, with one face reversed, and the three integrals at a face.

Searched before starting: `bianchi`, `character expansion`, `spin foam`, `intertwin`, `6j`, `clebsch`, `fusion` over `*.lean` in `Vendor/` and `intake/raw/`
and over the notes, `STATE.md`, `YM_MAP.md`, `docs/`, and theorem names with `cube`. For colour: `SU(3)`, `su3`, `colour`, `color`, `triality`, `baryon`, `quark`, `gluon`,
`schur`, `peter-weyl`, `irrep`, `commutant` over the same places. Found: `scalarCommutant_suGauge` (above), the centre `centreSU3` of `RH.HeckeGauge`, the
clock and shift of `RH.WallFlux`, the `SU(3)` torus of `RH.SU3Torus`; no Schur orthogonality for a general flux of `SU(3)`; the fusion of links for the defining representation is in `ym_gap` (first section). For `SU(2)`: `RH.ClassGaugeBridge.clebschGordan` (the rule for one factor
`χ₁`), Schultz's 2D character expansion; the cubes and cycles of `ym_gap` were missed (first section).
