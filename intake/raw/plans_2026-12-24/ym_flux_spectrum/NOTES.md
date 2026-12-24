# ym_flux_spectrum (2026-12-24): the transfer spectrum, the SU(2) flux sum, the SU(N) colour-line sum and the OneBox box are one partition function; one transfer step in fluxes; the boundary of a 4D cube is Migdal's sphere

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts." and "run all three waves, don't wait for me".

The brief is `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_flux_spectrum.json`, with four candidates: Y1-08 (fix),
X1-16 (keep), Y1-15 (keep), Y1-05 (keep). It has no checker_missed_notes. All four are built, with no sorry, in the namespace
`RH.FluxSpectrum`, which nothing else in the repository uses.

## Where the Lean is

`Vendor/Whole/Dec24/FluxSpectrum/`, four modules:

- `Vendor.Whole.Dec24.FluxSpectrum.CharProduct` (imports `Vendor.Whole.Dec23.CubeGlue.FluxSum`)
- `Vendor.Whole.Dec24.FluxSpectrum.CubeSphere` (imports CharProduct)
- `Vendor.Whole.Dec24.FluxSpectrum.KernelFlux` (imports CharProduct and `Vendor.Whole.Dec23.TransferOperator.SliceKernel`)
- `Vendor.Whole.Dec24.FluxSpectrum.SpectrumSums` (imports `Vendor.Whole.Dec23.CubeGlue.ColourSum`,
  `Vendor.Whole.Dec23.TransferOperator.LatticeGap`, `Vendor.Whole.Dec23.OneBox.BoxTorus`)

No module imports anything from `Ports/`. They are not yet in `Vendor.lean`; the main session runs `sh scripts/mk_roots.sh`.

## The theorems

### CharProduct: the flux expansion for any family of holonomies

- `RH.FluxSpectrum.charSeries_prod_integral`: take a compact probability space `X`, finitely many class functions `F p` on
  `SU(2)`, each `RH.YangMillsTheta.CharSeries (c p) (F p)`, and continuous maps `h p : X → SU(2)`. Then
  `HasSum (fun k : ι → ℕ => (∏ p, c p (k p)) * ∫ x, ∏ p, chiK (k p) (h p x) ∂μ) (∫ x, ∏ p, F p (h p x) ∂μ)`.
  This is the interchange step inside `RH.CubeGlue.flux_sum`, which was written only for the faces of the whole lattice, now
  stated for any family. Both later files use it.
- `RH.FluxSpectrum.charSeries_twist`: if `CharSeries c F`, then `CharSeries (fun k => (-1)^(k*v) * c k) (fun U => F (negOne^v * U))`.
  It puts the centre twist of `YMCentre.Toy2D.chiK_negOne_pow_mul` into the `CharSeries` language of `GenusGlue`.
- `RH.FluxSpectrum.plaqWeight_prod_integral`: for `β > 0`, `HasSum (fun k => (∏ p, (k p + 1) * kappa β (k p)) * ∫ ∏ p, chiK (k p) (h p x))
  ((∫ ∏ p, plaqWeight β (h p x)) / Zβ β ^ card ι)`. This is the case `F p = plaqWeight β` of the above, using
  `RH.YangMillsTheta.plaqWeight_series`.

### CubeSphere (Y1-05): the boundary of a 4D cube is Migdal's genus-0 sphere

- `RH.FluxSpectrum.cubeFaces x μ ν ρ v`: the six face holonomies of the cube at `x`, in the order and nesting of
  `RH.CubeGlue.cube_flux`, the first multiplied by `negOne ^ v`.
- `RH.FluxSpectrum.cubeFaces_chiK`: for `L ≥ 2` and three distinct directions,
  `∫ ∏ i, chiK (k i) (cubeFaces x μ ν ρ v i U) ∂latticeHaar 2 L = (-1)^(k 0 * v) * (if all six k i are equal then 1/(k 0 + 1)^4 else 0)`.
  This is `RH.CubeGlue.cube_flux` with the twist.
- `RH.FluxSpectrum.cube_sphere_hasSum`: for `L ≥ 2`, `μ ν ρ` distinct and `β > 0`,
  `HasSum (fun a => (-1)^(a * tw.val) * (a + 1)^2 * kappa β a ^ 6) ((∫ ∏ i, plaqWeight β (cubeFaces x μ ν ρ tw.val i U)) / Zβ β ^ 6)`.
  The sum over `k : Fin 6 → ℕ` collapses to the diagonal by `Function.Injective.hasSum_iff`.
- `RH.FluxSpectrum.cube_sphere`: for `L ≥ 2`, `μ, ν, ρ` distinct, `β > 0` and `tw : ZMod 2`, the integral over all links
  of `plaqWeight β (negOne ^ tw.val * hol(x + e_ρ; μ ν)) * (plaqWeight β (hol(x; μ ρ)) * … * plaqWeight β (hol(x; μ ν)))`
  equals `RH.YangMillsTheta.genusZ β 0 5 tw`. This is the brief's statement verbatim. It joins `RH.CubeGlue.cube_flux`
  (Dec23, 4D) with `RH.YangMillsTheta.genusZ` and `genusZ_hasSum` (Dec22, closed surfaces of genus g): with weight
  `1/(a+1)^4`, the six faces of a cube give the 2D surface amplitude with exponent `2 − 2g = 2`, so `g = 0`. The twist on
  one face is the 't Hooft flux `tw` of `genusZ`.

### KernelFlux (Y1-15): one step of the SU(2) transfer operator in fluxes

- `RH.FluxSpectrum.continuous_timePlaquette`: `W ↦ timePlaquette U W V p.1 p.2` is continuous.
- `RH.FluxSpectrum.exp_timeAction`: `exp(-(β * timeAction U W V)) = exp(-β)^(card (SliceSite L) * 3) * ∏ p : SliceSite L × Fin 3, plaqWeight β (timePlaquette U W V p.1 p.2)`
  for `SU(2)`. Here `plaq 2 g = 1 - halfReTr g` is proved inline by unfolding, so `RotorLeeYang` is not imported.
- `RH.FluxSpectrum.linkKernel_flux`: for `β > 0` and slices `U V : SliceConfig 2 L`,
  `HasSum (fun k : SliceSite L × Fin 3 → ℕ => (∏ p, (k p + 1) * kappa β (k p)) * ∫ W, ∏ p, chiK (k p) (timePlaquette U W V p.1 p.2) ∂gaugeHaar 2 L)
  (linkKernel β U V / (exp(-β) * Zβ β) ^ (card (SliceSite L) * 3))`. This is the brief's statement verbatim. It joins
  `RH.TransferOperator.linkKernel` and `timeAction` with the flux expansion of `RH.CubeGlue.flux_sum` and
  `YMCentre.Toy2D.hasSum_plaqWeight`.
- `RH.FluxSpectrum.transferKernel_flux`: the same series, times `exp(-(β/2 · sliceAction U)) * exp(-(β/2 · sliceAction V))`,
  has sum `transferKernel 2 L β (U, V) / (exp(-β) * Zβ β) ^ (card (SliceSite L) * 3)`. This is the kernel of
  `RH.TransferOperator.transfer` itself.

### SpectrumSums (Y1-08 and X1-16): one partition function, the spectrum, the fluxes, the colour lines and the box

- `RH.FluxSpectrum.wilson_eq_flux_tsum`: for `β > 0`, `wilsonPartitionFunction 2 L β = (exp(-β) * Zβ β)^card (Face L) * ∑' k, (∏ p, (k p + 1) * kappa β (k p)) * fluxAmp k`.
- `RH.FluxSpectrum.wilson_eq_colour_tsum`: for every real β, `(wilsonPartitionFunction N L β : ℂ) = (exp(-β) : ℂ)^card (Face L) * ∑' k, (∏ q, (β/(2N))^(k q)/(k q)!) * colourAmp N k`.
- `RH.FluxSpectrum.spectrum_flux_sum` (Y1-08): for `L ≥ 2` and `β > 0` there are a countable `ι`, a Hilbert basis `e` of
  `L2 (sliceHaar 2 L)` and `lam : ι → ℝ` with `0 ≤ lam i`, `transfer 2 L β (e i) = lam i • e i`, and
  `HasSum (fun i => lam i ^ L) ((exp(-β) * Zβ β)^card (Face L) * ∑' k, (∏ p, (k p + 1) * kappa β (k p)) * fluxAmp k)`.
  It joins `RH.TransferOperator.transfer_spectrum_nonneg` with `RH.CubeGlue.flux_sum`.
- `RH.FluxSpectrum.spectrum_colour_sum` (Y1-08): for `SU(N)`, `L ≥ 2`, `β ≥ 0`, the same eigenbasis statement with
  `HasSum (fun i => ((lam i ^ L : ℝ) : ℂ)) ((exp(-β) : ℂ)^card (Face L) * ∑' k, (∏ q, (β/(2N))^(k q)/(k q)!) * colourAmp N k)`.
  It joins `RH.TransferOperator.transfer_spectrum_nonneg` with `RH.ColourGlue.colour_sum`.
- `RH.FluxSpectrum.boxZ_flux_sum` (Y1-08): for `β > 0`, `RH.OneBox.boxZ 2 β L L L L = (exp(-β) * Zβ β)^card (Face L) * ∑' k, … * fluxAmp k`.
  It joins `RH.OneBox.boxZ_wilson` with `RH.CubeGlue.flux_sum`.
- `RH.FluxSpectrum.boxZ_colour_sum` (X1-16): for every real β,
  `HasSum (fun k => (∏ q, (β/(2N))^(k q)/(k q)!) * colourAmp N k) ((boxZ N β L L L L / exp(-β)^card (Face L) : ℝ) : ℂ)`.
  It joins `RH.OneBox.boxZ_wilson` (the box behind `SmallBox` and the flux split) with `RH.ColourGlue.colour_sum`. The brief
  proposed the name `RH.OneBox.boxZ_colour_sum`; it is in `RH.FluxSpectrum`, the unit's namespace.

The checker's corrected Y1-08 states the spectral identities as `∑' i, lam i ^ L = …`. The Lean here states them as
`HasSum (fun i => lam i ^ L) (…)`, which also gives summability; `.tsum_eq` on it is the checker's statement.

## Not built

- X1-16's follow-up, which the brief marks as new work and not as part of the candidate: OneBox's odd-flux sector
  `RH.OneBox.fluxZ`, read as the colour-line sum weighted by `root N ^ (wrap of the charge through the seam)`. The missing piece
  is in Lean. `fluxZ` is a sector `(boxTwist …).sec (-1) n` of the transfer kernel on the sites `Fin a × Fin b × Fin c`
  (`RH.OneBox.BoxFlux`). No lemma writes it as a Wilson integral on `(ℤ/L)⁴` with the links through one plane multiplied by
  the centre. Only once that integral exists can `RH.ColourGlue.line_turn` act on it link by link. I searched every `.lean`
  file for `fluxZ|noFluxZ` and the `Vendor/` and Dec2x intake Lean for `'t Hooft|twist`. The results are the OneBox Axioms
  files and `ym_centre`'s scratch `fluxZ_odd` (the sector is empty for odd `N`). They also include `RH.CubeGlue.wrap` (the
  't Hooft flux of a colour word) and `Vendor/Whole/Dec24/ColourLattice/Centre.lean` (the box twist `−1` is the colour centre
  `RH.ColourGlue.centre 2`, and it acts on a flux by its 2-ality). None of them is that integral.
- Y1-15's next step, which the brief marks as new mathematics: integrating each time link `W x`, which sits in six time
  plaquettes (as `W x` in three and as `(W x)⁻¹` in three), as a six-fold Clebsch–Gordan coupling at the site. I searched
  every `.lean` file and every intake `NOTES.md` and `dag/STATE.md` for `clebsch|gordan`. The search finds
  `RH.CubeGlue.chi_mul` and `triple` (three fluxes), `RH.ClassGaugeBridge.clebschGordan` (`χ₁ χ_{k+1} = χ_{k+2} + χ_k`) and
  the spin-½ multiplicities of `Vendor/Whole/Dec14/VertexWalks`. None of them is the integral of six characters around a site.

## Memory and time

The imports probe (`scratch/Imports.lean`: ColourSum, LatticeGap, BoxTorus) peaked at 6101 MB in 18 s. Each module, compiled
with `lake env lean`, peaked between 6016 and 6143 MB in 14 to 25 s. `lake build` of each module peaked at most 6416 MB,
taking 6.5 to 16 s per module. After the docstring corrections of `KernelFlux` and `CubeSphere`, their `lake build`s peaked at
6272 MB (13 s) and 6329 MB (10 s). `CharProduct` and `SpectrumSums` were already current. `Axioms.lean` peaked at 6103 MB in
6 s. Those commands ran through `intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh`, since removed. The later
check ran under `intake/raw/plans_2026-12-23/kronecker_fill/guard.sh`. `lake build` of the four module targets was current
(no module rebuilt, 819 MB, 6 s). `Axioms.lean` was rerun (5833 MB, 11 s) and its output matched `axioms.out` line for line.

## How to check

`lake env lean intake/raw/plans_2026-12-24/ym_flux_spectrum/Axioms.lean` prints one line per
theorem. The output is in `axioms.out`, written after the last edit and the last build of all four modules: all 17 lines show
`[propext, Classical.choice, Quot.sound]`.
