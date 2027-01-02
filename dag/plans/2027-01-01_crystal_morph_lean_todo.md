# The crystal along the colour morph, in Lean — fixed statements (2027-01-01)

Tom: "prove it all" (the results of `dag/plans/2027-01-01_crystal_colour_morph.md`). New folder `Vendor/Whole/Jan01/CrystalMorph/`,
namespace `RH.CrystalMorph`, on `RH.CrystalStep`, `RH.ColourMorph` and `WickAngle`. One part at a time; each row changes to "proved" with
its `#print axioms` when it builds.

**Correction found while fixing them.** At the SU(2) end the colours `σ_x`, `σ_z` have the step `3 − 2√2`, but `σ_y` has none: every root of
its chain is on the unit circle. The `ℤ₃` flux becomes an SU(2) flux on the four clock–shift faces, whose Pfaffian is `0` mod 2, and its
vacuum has a modulus. So the SU(2) end is the `q = 2` rung for the colours with a step, and has one flat colour.

| | statement | Lean | status |
|---|---|---|---|
| S1 | the crystal's step for strength `s` is `tan` of half the Wick turn with `sin = s/4`, rung `q = (4 + s)/(4 − s)`; `rr` is its square; the slow colours are the `q = 3` rung (`tan² 15°`); `3 − 2√2` is the `q = 2` rung (`s = 4/3`) | `stepOf_eq_tan`, `sin_rung`, `rr_wick`, `slow_is_strong_rung`, `su2_step` | proved (`Ends.lean`) |
| S2 | the held colour lifts the centre: on the flux itself its overlap reaches `1 + √3`; on every vacuum of the other two centre phases it is at most `√5` (`|φ†Cφ|² + |φ†Sφ|² ≤ 1`) | `overlap_flux`, `clock_shift_bound`, `overlap_other_phases`, `centre_lift` | proved (`Ends.lean`) |
| S3 | the end of the morph: on links that fix the held colour a face with a nontrivial centre flux costs `5/2 + (2 − tr(−P))/2` (SU(2)'s `−1` flux at half coupling), a face without flux `2 − tr P`; the clock–shift faces carry flux, `(0,1)` and `(2,3)` do not | `end_face_flux`, `end_face_plain`, `zz_plain` | proved (`Ends.lean`) |
| S4 | the SU(2) end's Gaussian step: second-order expansion at `(iσ_z, −iσ_z, iσ_x, −iσ_x)`, colour by colour; `σ_x`, `σ_z` are `GaussChain`'s chain at `s = 4/3` plus a change of axes; `σ_y` has a flat direction | `su2_colours`, `modes_x`, `modes_z`, `flat_y`, `face_hessian`, `end_hessian` | proved (`SU2End.lean`, `Hessian.lean`) at the Gaussian order; the quantum step (Haar, Laplace) not done |
| S5 | the held colour's own mode: with the links at the flux its hopping matrix `Σ W_i` has eigenvalues `1 + √3`, `−2`, `1 − √3`; the mode on `−2` has `f + 1/f = 1 + √3` | `hop_top`, `hop_mid`, `hop_low`, `held_pair`, `held_step` | proved (`Ends.lean`) |
| S6 | the path between (the split of the gluons, the jump of the classical layer, where a branch meets `θ_W`) | numerics only | no closed form; not a Lean target |
| S7 | on the shtuka (Tom: "connect to the shutrka and the derivation of alpha"): the crystal's recursion is the Ihara circle under Cayley and Einstein's addition as a boost; the step times `q − 1` is the Ramanujan floor; the tower's `T₃` and `T₂` floors are the slow step (twice) and the `SU(2)` end's step; at 167 the cusp spectrum of `B₂(167)` and `B₃(167)` | `recursion_iff_circle`, `step_is_speed`, `step_floor`, `tower_floor_is_step`, `slow_links_are_T3_floor`, `su2_end_is_T2_floor`, `alpha_network_crystal`, `alpha_spectrum_crystal`, `colour_network_crystal`, `morph_ends_on_shtuka` | proved (`Shtuka.lean`), join 970 |
| S8 | along the compression from rank 32 down to `E₈` (Tom: "the compression from 32 down to e8"): the step at the photon's outer rung is the speed of its centre mode and gains `spd(p⁴)` per step; `Θ_E₈ = E₄`, its 240 roots are α's root set and base; Ramanujan's band in the crystal's two roots | `photon_step`, `step_compress`, `alpha_base_is_compression_roots`, `band_is_crystal_roots`, `alpha_network_band`, `compression_to_e8` | proved (`Compression.lean`), join 977 |

Order: S1, S3, S2, S5 (one file, `Ends.lean`), then S4 (`SU2End.lean`, the large one: the expansion as `ChainForm.lean` does it for SU(3)).

**Status, 2027-01-01.** S1–S5 proved: 43 theorems, `#print axioms` standard (`Vendor/Whole/Jan01/CrystalMorph/Axioms.lean`), join 932. `colour_morph` states the whole path.

**Status, 2027-01-01 (later).** S7 proved: 21 theorems in `Shtuka.lean`, 64 in the folder, `#print axioms` standard, join 970.

**Status, 2027-01-01 (later still).** S8 proved: 10 theorems in `Compression.lean`, 74 in the folder, `#print axioms` standard, join 977.
