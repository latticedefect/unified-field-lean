# ym_centre (2026-12-24): the centre of SU(N) and the electric flux of a box, joined to Schur's lemma, the transfer operator's gap and rate, and the code of flux patterns

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together
or opens the ones that have been fixed and just go fix it. Go nuts." and "run all three waves, don't wait for me".

This folder holds the notes and checks of the review unit `ym_centre` (brief:
`intake/raw/plans_2026-12-23/stitch_review/briefs/ym_centre.json`, candidates Y1-11, Y1-12, Y1-13, Y1-06, Y1-07). All
five candidates were built. The Lean is in `Vendor/Whole/Dec24/CentreFlux/`, four modules, namespace `RH.CentreFlux`,
105 theorems, every one on standard axioms or fewer (`axioms.out`).

## GaussVacuum (Y1-13)

Module `Vendor.Whole.Dec24.CentreFlux.GaussVacuum`.

- `transfer_gauge`: if `transfer N L β e = κ • e` with `κ ≠ 0`, then `e` is the class of a continuous function `f` with
  `f (sliceRotate g U) = f U` for every gauge transformation `g` of the slice and every `U`. It joins
  `RH.TransferOperator.exists_continuous_eigen` to `RH.TransferOperator.transferKernel_gauge_left` (Gauss's law at the
  kernel), giving Gauss's law for the operator.
- `vacuum_centre_even`: for `β ≥ 0` and `z` central with `z² = 1`, there are `λ > 0` and a continuous `ω` with
  `‖transfer f‖ ≤ λ ‖f‖` for every `f`, `act ω = λ • ω`, `∫ ω² = 1`, and `ω (twistLinks (cubeFlip z) U) = ω U` for every
  `U`. It joins `RH.TransferOperator.transfer_hasRatio` (the top eigenvalue is simple) and
  `RH.TransferOperator.int_abs_sq_le` (the top vector keeps its sign) to the centre twist `RH.OneBox.kernelTwist` of the
  cubic slice (`cubeTwist`, through `RH.OneBox.siteKernel_cube`). The checker's corrections are in: `λ` is the top (the
  norm bound), `cubeFlip z`, the measure named.
- The tools under them: `compOp` (`f ↦ f ∘ κ` on `L²` for a measure-preserving `κ`), `compOp_kerOp` (it commutes with
  the operator of an invariant kernel), `integral_top_ne_zero` (the top vector of a kernel `K > 0` has nonzero integral),
  `eq_smul_top` (with ratio `r < 1` every top eigenvector is a multiple of the top one), `compOp_top` (a symmetry of a
  positive kernel fixes the top vector).

## CentreSectors (Y1-11 and Y1-12)

Module `Vendor.Whole.Dec24.CentreFlux.CentreSectors`.

- `central_sq_eq_one`: for `N` odd, a central `z ∈ SU(N)` with `z * z = 1` is `1`. From `RH.ColourGlue.quark_irr`
  (Schur's lemma for `SU(N)`): `z = c • 1`, `c² = 1`, `c^N = det z = 1`.
- `fluxZ_odd`, `noFluxZ_odd`, `fluxFrac_odd`, `noFluxDefect_odd` (for `1 ≤ L₀`), and in three directions
  `noFlux3Z_odd`, `fluxFrac3_odd`, `noFlux3Defect_odd`: for `N` odd, `RH.OneBox.fluxZ = 0`, `fluxFrac = 0`,
  `noFluxDefect = boxDefect`, `fluxFrac3 = 0`, `noFlux3Defect = boxDefect`. They join `RH.ColourGlue.quark_irr` to
  `RH.OneBox.BoxFlux` and `RH.OneBox.FluxThree`: the `Z₂` split of `boxDefect_le`, `smallBox_of_sectors` and the
  three-direction split says nothing for `SU(3)` or any odd `N`.
- `TwistN μ K n`: a measure-preserving symmetry `κ` of the kernel with `κ^[n] = id`. `TwistN.neutral m`
  `= n⁻¹ ∑_{j : Fin n} ∫ iter_{m-1}(x, κ^j x)`.
  - `TwistN.trZ_nker`: `neutral m` is the trace `trZ` of the kernel `nker (x, y) = n⁻¹ ∑_{j<n} K(x, κ^j y)`;
    `TwistN.kerOp_nker`: its operator is `T` times the projection `proj = n⁻¹ ∑_j J^j` onto the `κ`-fixed functions
    (`proj_mul_proj`, `proj_comm`, `inner_proj`).
  - `TwistN.spectral_neutral`: for `0 < n`, `K` symmetric and positive, `RH.OneBox.Spectral (fun m => neutral m)`.
  - `TwistN.double_le`: for `0 < n`, `K` symmetric, positive and `K > 0`, `2 ≤ m`: `trZ (2m) ≤ neutral m · trZ m`.
    The proof does not use the `N` complex sectors: the top eigenvector of `T` is fixed by `κ` (`compOp_top`), so the top
    eigenvalue `λ` is an eigenvalue of `nker` and `λ^m ≤ neutral m`, while `trZ (2m) ≤ λ^m trZ m` from the eigenbasis.
- `centreFlip N a b c`: `RH.ColourGlue.centre N` (that is `e^{2πi/N}`) on the links in the first slice direction that start
  on `x₁ = 0`. `boxTwistN N β a b c`: a `TwistN` of order `N` of `siteKernel N (sliceSh a b c) β`, through
  `siteKernel_twist'` (the twist invariance of the kernel without `z² = 1`, which `RH.OneBox.CentreTwist` asks) and
  `RH.ColourGlue.centre_comm`, `centre_pow`. `neutralZ N β m a b c := (boxTwistN N β a b c).neutral m`.
- `boxZ_double_le_neutral`: `boxZ N β (2m) a b c ≤ neutralZ N β m a b c · boxZ N β m a b c` for `β ≥ 0`, `2 ≤ m`, every
  `SU(N)`. `spectral_neutralZ`: `neutralZ` is spectral.
- `chargedFrac_le_boxDefect`: for every `N`, `β ≥ 0`, `2 ≤ L₀`:
  `1 - neutralZ N β L₀ (2L₀) (2L₀) (2L₀) / boxZ N β L₀ (2L₀) (2L₀) (2L₀) ≤ boxDefect N β L₀`. It joins `RH.OneBox`'s box
  partition functions and `boxDefect` with `RH.ColourGlue.centre`: the weight of the states whose electric flux through
  the plane is not neutral modulo `N` (triality for `SU(3)`) is at most the box defect. This is the `Z_N` confinement
  half of `RH.OneBox.SmallBox` for every `N`, where `RH.OneBox.fluxFrac_le_boxDefect` needed `z² = 1`.

## SpectralBox (Y1-07)

Module `Vendor.Whole.Dec24.CentreFlux.SpectralBox`.

- `transferKernel_ge`: `e^{-12 β |S|} ≤ transferKernel N L β (U, V)` for `β ≥ 0`, `|S| = L³` sites
  (`sliceAction_le`, `timeAction_le`: each action is at most `6 |S|`). `exp_le_top`: a bound `‖transfer g‖ ≤ λ ‖g‖`
  forces `e^{-12 β |S|} ≤ λ`.
- `boxDefect_le_spectral`: for `[NeZero L₀]`, `2 ≤ L₀`, `0 ≤ r < 1` and `HasRatio (transfer N (2L₀) β) r`, there is `λ`
  with `e^{-12 β (2L₀)³} ≤ λ` and `boxDefect N β L₀ ≤ 2 r^{L₀-2} (1 - λ²)/λ²`. It joins
  `RH.TransferOperator.HasRatio`, `hasSum_eigenvalues` and `RH.OneBox.boxZ_cube` to `RH.OneBox.boxDefect`: the defect is
  at most twice the thermal weight off the vacuum, `2 ∑_{i ≠ top} (λ_i/λ)^{L₀}`.
- `smallBox_rate`: `RH.OneBox.SmallBox N β` for every `N` and `0 ≤ β ≤ 1/20000`. It joins
  `RH.TransferOperator.transfer_hasRatio_rate` (the rate `40 (1 - e^{-4β})`) to `SmallBox`, at the box `L₀ = 3`:
  `2 · 160β · (e^{5184β} - 1) < 1/80`. `RH.OneBox.smallBox_strong` asked `β < 1/245760`.

## FluxDuality (Y1-06)

Module `Vendor.Whole.Dec24.CentreFlux.FluxDuality`.

- `fluxZ_eq_oddWrap`: for `SU(2)`, every `L ≥ 1` and `β > 0`,
  `fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L` equals
  `(∑' k, if wrap ⟨(0,1), _⟩ (k mod 2) = 1 then w k else 0) / (∑' k, w k)` with
  `w k = (∏_p (k_p + 1) κ_β(k_p)) · fluxAmp k`. It joins `RH.OneBox.fluxZ` (the odd sector of the flip `RH.OneBox.flip`
  of the transfer kernel: electric flux through the plane `x₁ = 0`) to `RH.CubeGlue.flux_sum`, `RH.CubeGlue.wrap` and
  `RH.CubeGlue.flux_codeword` (magnetic 't Hooft flux of the patterns through the directions `0, 1`). The brief's
  `2 ≤ L` is not needed and was dropped.
- The steps, each a theorem:
  - `siteKernel_relabel`, `integral_iter_conj`: a bijection of the sites carrying the shifts carries the transfer kernel
    and the twisted traces; with `RH.OneBox.cubeSites` the Fin box slice is the cubic slice (`flip_cubeFlip`).
  - `twisted_eq_iter`: the cyclic integral `∫ ∏_t K(u_t, ũ_{t+1})` with the step `t + 1 = 0` twisted by `κ` is
    `∫ iter_n(x, κ x)`.
  - `seamZ_eq`: `seamZ N L z β`, the Wilson integral with the faces in directions `0, 1` at `x 0 + 1 = 0`, `x 1 = 0`
    multiplied by the central `z`, is that twisted cyclic integral of `transferKernel` with `κ = twistLinks (cubeFlip z)`
    (`seamDensity_slices`, `seamAction_slices`, the twisted form of `RH.TransferOperator.partition_eq_cyclic`).
  - `tw_box_eq`: `(boxTwist 2 negOne_central negOne_sq β L L L).tw L = seamZ 2 L negOne β`.
  - `flux_sum_gen`, `seam_weight`, `twisted_flux_sum`: `seamZ / (e^{-β} Z_β)^{#faces}` is the flux sum with each
    pattern weighted by `seamSign k = (-1)^{∑ over the seam faces of k_p}` (`chiK_negOne_mul`).
  - `seamQ`, `seamQ_cube`, `seamQ_plane`, `seamQ_eq_wrap`: the flux of a word through the faces of one pair on the plane
    shifted back one step vanishes on cubes and gives one on its own plane, so on `faceCode` it is `wrap`
    (`RH.CubeGlue.codeword_decomp`).
  - `seamSign_eq`: for `fluxAmp k ≠ 0`, `seamSign k = -1` if `wrap (0,1) (k mod 2) = 1` and `1` otherwise.

## Not built

Nothing. Every keep and fix candidate of the brief compiles with no sorry; the brief's `checker_missed_notes` is empty.

## Where, memory, time

- Lean: `Vendor/Whole/Dec24/CentreFlux/GaussVacuum.lean`, `CentreSectors.lean`, `SpectralBox.lean`,
  `FluxDuality.lean`; their oleans are built (`lake build Vendor.Whole.Dec24.CentreFlux.<File>`).
- Imports alone: 6.1 GB (`scratch/Imports.lean`: BoxFlux, FluxThree, Colour, KernelChain, SmallCoupling) and 5.9 GB
  (`scratch/Imports2.lean`: GaussVacuum, LatticeCode).
- Builds, one module each: GaussVacuum 3.5 GB, 8 s; SpectralBox 3.6 GB, 10 s; CentreSectors 6.6 GB, 11 s; FluxDuality
  6.6 GB, 11 s. Highest peak of any run: 9.3 GB (CentreSectors and SpectralBox built together).
- Check: `lake env lean intake/raw/plans_2026-12-24/ym_centre/Axioms.lean` (one `#print axioms` per theorem, 105 lines,
  output in `axioms.out`; 6.1 GB, 10 s). Every line is `[propext, Classical.choice, Quot.sound]` or fewer.
