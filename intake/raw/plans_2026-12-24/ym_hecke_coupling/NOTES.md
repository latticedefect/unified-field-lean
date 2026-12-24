# ym_hecke_coupling (2026-12-24): Hecke and Wilson at the matched coupling

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_hecke_coupling.json`. Candidates Y2-10, Y2-16, Y3-11, Y2-17
(`keep`) and X1-05, Y2-18 (`fix`, with the checker's corrections applied) were built. None was dropped. 51 theorems, all
with the standard axioms `propext, Classical.choice, Quot.sound` (`Axioms.lean`, output `axioms.out`).

## Where the Lean is

Six modules in `Vendor/Whole/Dec24/HeckeCoupling/`, namespace `RH.HeckeCoupling` (new; no other file uses it):

| module | imports | candidate |
|---|---|---|
| `Vendor.Whole.Dec24.HeckeCoupling.MatchedToy` | `Dec24.TwoDTransfer.WilsonSlice`, `Dec22.YangMillsTheta.HeckeLimit` | Y2-10 |
| `Vendor.Whole.Dec24.HeckeCoupling.FluxEdge` | `Dec23.CubeGlue.FluxSum`, `Dec22.YangMillsTheta.HeckeLimit` | Y3-11 |
| `Vendor.Whole.Dec24.HeckeCoupling.MatchedGap` | `Dec22.YangMillsTheta.HeckeLimit`, `Dec23.TransferOperator.SmallCoupling` | X1-05 |
| `Vendor.Whole.Dec24.HeckeCoupling.MassSharp` | `Dec22.YangMillsTheta.ContinuumLimit` | Y2-16 |
| `Vendor.Whole.Dec24.HeckeCoupling.VillainCoeff` | `Dec18.SethWilsonNotes.MigdalJoin`, `...Compactified.MeasurePos` | Y2-17 |
| `Vendor.Whole.Dec24.HeckeCoupling.ColourSurface` | `Dec23.CubeGlue.ColourCube` | Y2-18 |

Each was checked with `lean` on the file (the `lake env` path) under a memory watchdog (stop at 10 GB), then built with
`lake build Vendor.Whole.Dec24.HeckeCoupling.<File>`; every dependency was already built, so each build compiled one
module. Peaks 5.3 to 6.2 GB, 6 to 15 s each. No file under `Ports/` is imported.

## MatchedToy.lean (Y2-10): the 2D transfer operator at the Hecke-matched coupling

`matchedCoupling q = 2 β*(q)` (`RH.YangMillsTheta.HeckeLimit`) is the lattice coupling with fundamental Wilson weight
`2√q/(q + 1)`.

- `heckePow_two`: `heckePow q λ 2 = λ² − q` (Hecke's recursion, `RH.BoostRotation.heckePow`).
- `edge_spin_one` (`q ≥ 0`): `a₂(2√q)/a₂(q + 1) = 3q/(q² + q + 1)`. `edge_spin_one_pos` (`q > 0`), `edge_spin_one_lt_one`
  (`q > 1`, from `(q − 1)² > 0`).
- `cHat_matched` (`q > 1`): `cHat (matchedCoupling q) k = decayRatio k (couplingStar q)`
  (`RH.MigdalJoin.cHat_eq_decayRatio`).
- `cHat_matched_lt_heckePow`, `cHat_matched_lt_edge`: `ĉ₂(2β*(q)) < a₂(2√q)/a₂(q + 1) = 3q/(q² + q + 1)`, from
  `RH.WilsonEdgeODE.wilson_lt_edge_couplingStar` at `k = 2`.
- **`toy_hasRatio_matched`** (`q > 1`, every `L ≥ 1`): `HasRatio (toyS L _) ((a₂(2√q)/a₂(q + 1))^L)`;
  `toy_hasRatio_matched_edge` the same with `(3q/(q² + q + 1))^L`. From `RH.TwoDTransfer.toyS_hasRatio` and
  `RH.TransferOperator.HasRatio.mono`.
- `toy_mass_matched`: `log((q² + q + 1)/(3q)) < −log ĉ₂(2β*(q))`.
- `toy_uniformGap_matched`: `δ = log((q² + q + 1)/(3q)) > 0` and `HasRatio (toyS L _) (e^{−δ})` for every `L`.

Joins: Seth's toy transfer operator `YMCentre.Toy2D.toyS` and its ratio (`RH.TwoDTransfer`, Dec24), the matched coupling of
`RH.YangMillsTheta.HeckeLimit` (Dec22), Seth's chain `W_k < H_k` at `β*(q)` (`RH.WilsonEdgeODE`, Dec18), and the Hecke
recursion of `RH.BoostRotation` (Dec13). The 2D transfer operator at the coupling matched to Hecke degree `q + 1` has
its gap bounded below by the Hecke step's spin-one edge ratio, one `δ` for every side.

## FluxEdge.lean (Y3-11): the 4D flux sum's face weights below the Hecke edge

- **`flux_weight_below_edge`** (`β, η > 0`, `r₁(β/2) = sech η`, `k ≥ 2`): `0 < κ_k(β) < heckeEdge k η < κ₁(β)^k`, with
  `κ` = `YMCentre.Toy2D.kappa`, the face weight of `RH.CubeGlue.flux_sum`. From `RH.MigdalJoin.kappa_eq_decayRatio` and
  `RH.WilsonEdgeODE.wilson_sandwich` (which is `RH.WilsonHecke.sandwich_of_wilsonBelowEdge wilsonBelowEdge`).
- `kappa_matched`: `κ_k(matchedCoupling q) = decayRatio k (couplingStar q)`; `kappa_matched_one`:
  `κ₁(matchedCoupling q) = 2√q/(q + 1)`.
- **`flux_weight_matched`** (`q > 1`, `k ≥ 2`): `0 < κ_k < a_k(2√q)/a_k(q + 1) < (2√q/(q + 1))^k` at the matched coupling.
- **`flux_sum_matched`**: `RH.CubeGlue.flux_sum` at `β = matchedCoupling q`, with face weight `(k_p + 1) W_{k_p}(β*(q))`:
  `HasSum (k ↦ ∏_p (k_p + 1) decayRatio k_p (β*(q)) · fluxAmp k) (Z_Wilson(2, L, 2β*(q)) / (e^{−β} Z_β)^{#faces})`.

Joins: the 4D SU(2) partition function as a flux sum (`RH.CubeGlue.flux_sum`, Dec23) with the Hecke edge of the
`(q + 1)`-regular Hecke walk (`RH.WilsonHecke.heckeEdge`, Dec16) and the Ramanujan-edge ratios `a_k(2√q)/a_k(q + 1)`.
The checker noted the brief's statement did not use `flux_sum`; `flux_sum_matched` does.

## MatchedGap.lean (X1-05, with the checker's fix): the matched coupling in the 4D uniform-gap range

The checker's fix: the statement is at `N = 2`, where the conventions agree, and `β*(q) → 0` is its own lemma.

- `couplingStar_lt` (`q > 1`): `2√q/(q + 1) < r₁(β₀)` gives `couplingStar q < β₀` (`r1_strictMono`, `r1_couplingStar`).
- `ramanujan_ratio_le`: `2√q/(q + 1) ≤ 2/√q` for `q > 0`. `tendsto_ramanujan_ratio`: `2√q/(q + 1) → 0` as `q → ∞`.
- **`tendsto_couplingStar`**: `couplingStar q → 0` as `q → ∞`. `tendsto_matchedCoupling`: `matchedCoupling q → 0`.
- `plaq_two`: `RH.TransferOperator.plaq 2 g = 1 − halfReTr g`. `exp_neg_plaq_two`:
  `e^{−β·plaq 2 g} = e^{−β} · YMCentre.Toy2D.plaqWeight β g`. These pin the convention: the coupling of the 4D transfer
  operator at `N = 2` is the lattice coupling in which `matchedCoupling` is written.
- **`matched_uniformGap`**: `∃ q₀ > 1, ∀ q ≥ q₀, RH.TransferOperator.UniformGap 2 (matchedCoupling q)`, from
  `RH.TransferOperator.uniformGap_small 2` (`0 ≤ β ≤ 1/160`) and `tendsto_couplingStar`.

Joins: the class–gauge bridge coupling (`RH.ClassGaugeBridge.couplingStar`, Dec13; `RH.YangMillsTheta.matchedCoupling`,
Dec22) with the 4D SU(2) Wilson transfer operator's volume-uniform gap at small coupling (`RH.TransferOperator`, Dec23):
the open input `UniformGap` holds at the coupling matched to every Hecke degree from `q₀` on.

## MassSharp.lean (Y2-16): Seth's toy mass bound is sharp

- `cHat_eq_weight` (`β > 0`): `cHat β k = RH.YangMillsTheta.weight k β`.
- `mul_neg_log_bounds`: `x(1 − w) ≤ x(−log w) ≤ x(1 − w)/w` for `x ≥ 0`, `w > 0`.
- **`tendsto_mass`**: `β · (−log cHat β k) → k(k + 2)/2` for every `k`.
- `tendsto_toy_mass`: `β · (−log cHat β 2) → 4`. `tendsto_fund_mass`: `β · (−log cHat β 1) → 3/2`.
- **`toy_mass_lower_sharp`**: `(4/β)(1 − 2/β) / (−log cHat β 2) → 1`: Seth's lower bound
  `YMCentre.Toy2D.cHat_one_scaling` (used in `toy2D_mass_lower`) has the right constant.
- `tendsto_tension`: `β · RH.WilsonLoops.tension k (β/2) → k(k + 2)/2`.

Joins: Seth's toy gap (`YMCentre.Toy2D.cHat_one_scaling`, `toy2D_mass_lower`) with the Casimir rates of the continuum limit
(`RH.YangMillsTheta.tendsto_weight`, `tendsto_one_of_rate`) and the string tension of `RH.WilsonLoops`.

## VillainCoeff.lean (Y2-17): Weyl and Villain coefficients are Haar character coefficients

- **`integral_classAngle_chiK`** (`f` continuous): `∫ f(classAngle U) χ_k(U) dU = charCoeff f (k + 1)` on `sunHaar 2`. From
  `YMCentre.Toy2D.weyl_class_native` applied to `x ↦ f(arccos x) U_k(x)`, `Real.arccos_cos` on `[0, π]`,
  `RH.WilsonLoops.cu_cos_mul_sin` and `RH.MigdalJoin.cu_eq_chebyshevU`.
- **`aW_eq_charCoeff`**: `YMCentre.Toy2D.aW β k = charCoeff (φ ↦ e^{β cos φ}) (k + 1)` (every `β`, by
  `RH.MigdalJoin.cos_classAngle`).
- **`eav_charCoeff`** (`b > 0`): `∫ eavWeight b U χ_k(U) dU = charCoeff (villain b) (k + 1)` (`villain_continuous`).
- `aW_eq_slice`, `eav_slice`: with Seth's Theorem B (`YMCentre.Compactified.charCoeff_eq_sub` at `n = k + 1`), both are
  `sliceCoeff · k − sliceCoeff · (k + 2)`.
- `sliceCoeff_wilson`: `sliceCoeff (φ ↦ e^{β cos φ}) ν = RH.WilsonBessel.bJ ν β / π`. `aW_eq_bessel`:
  `aW β k = (bJ k β − bJ (k + 2) β)/π`.

Joins: Seth's compactified Villain/EAV coefficients (`YMCentre.Compactified.Basic`: `villain`, `eavWeight`, `charCoeff`,
`sliceCoeff`, Theorem B) with the Toy2D/GenusGlue character calculus on the Haar measure (`chiK`, `aW`), and the Wilson
slice coefficients with the tree's Bessel integrals `bJ` (the ones `decayRatio` is a ratio of).

## ColourSurface.lean (Y2-18, with the checker's fix): 2D SU(N) Migdal on every closed surface

The checker's fix: `[DecidableEq ι]` is on every statement that names `RH.ColourGlue.Family` (it is a variable of
`ColourCube.lean`), and `[NeZero N]` is only on the centre statements.

Definitions: `colourWeight F c U = ∑ₐ cₐ χₐ(U)`; `colourDisc F c n` (`n + 1` plaquettes glued link by link);
`colourSurface F c g n` (`g` handles, each `∫∫ (· )(a b a⁻¹ b⁻¹ W)`); `colourGenusZ F c g n = colourSurface F c g n 1`.
All for `F : ι → Flux N`, `ι` finite, any `N`.

- `char_conj_entries`, `integral_conj`: the character of `g A g⁻¹ B` in matrix entries, integrated entrywise.
- **`junction`**: `∫ χ_r(g A g⁻¹ B) dg = χ_r(A) χ_r(B)/dim r` for every flux `r` (from `RH.ColourGlue.entry_same`); the
  SU(N) form of `YMCentre.Toy2D.schur_junction_native`.
- **`handle`**: `∫∫ χ_r(a b a⁻¹ b⁻¹ W) = χ_r(W)/(dim r)²` (junction, then `RH.ColourGlue.glue_same` at `A = 1`); the SU(N) form
  of `RH.YangMillsTheta.chiK_handle`.
- `glue_sum` (`Family F`): `∫ (∑ₐ dₐ χₐ(U))(∑_b e_b χ_b(U⁻¹W)) dU = ∑ₐ dₐ eₐ/dimₐ χₐ(W)` (`RH.ColourGlue.glue_link`).
- **`colourDisc_eq`**: `colourDisc F c n W = ∑ₐ cₐ^{n+1}/dimₐⁿ χₐ(W)`.
- **`colourSurface_eq`**: `colourSurface F c g n W = ∑ₐ cₐ^{n+1}/dimₐ^{n+2g} χₐ(W)`.
- **`colour_surface_glue`**: `∫ colourSurface g n U · colourSurface h m (U⁻¹W) dU = colourSurface (g + h) (n + m + 1) W`.
- **`colourGenusZ_eq`**: `colourGenusZ F c g n = ∑ₐ dimₐ^{2−2g} (cₐ/dimₐ)^{n+1}`.
- `char_centre_pow`, `colourSurface_centre` (`[NeZero N]`, `Nality (F a) (kₐ)` for all `a`): closed on `centre N ^ t`,
  `∑ₐ root N^{kₐ t} dimₐ^{2−2g} (cₐ/dimₐ)^{n+1}`: the SU(N) 't Hooft flux, through `RH.ColourGlue.char_centre`.
- `colours_family`: `RH.ColourGlue.colours` (`1, 3, 3̄`) is a `Family`. `colours_genusZ`: for SU(3),
  `colourGenusZ colours c g n = c₀^{n+1} + 3^{2−2g}((c₁/3)^{n+1} + (c₂/3)^{n+1})`.

Joins: the colour gluing of the 4D cube (`RH.ColourGlue`, Dec23: `Flux`, `glue_same`, `glue_apart`, `entry_same`, `Family`,
`Nality`, `colours`) with the surface construction of `RH.YangMillsTheta.GenusGlue` (Dec22, SU(2) only), for every `N`.

## Not built, and why

- Y2-18 does not reach the Wilson or heat-kernel weight of SU(3): those weights are infinite character series over every
  SU(3) irrep, and only `1, 3, 3̄` are built as a `Flux 3` (`RH.ColourGlue.vacuum`, `quark`, `Flux.bar`, collected in
  `colours`; `Dec23/ChemicalPotential/FluxColour.lean` picks between `3` and `3̄`). Searched with
  `grep -rnE "Flux [0-9N] where|: Flux [0-9]|→ Flux [0-9]|Flux\.bar"` over every `*.lean` outside `.lake`.
  For the same reason the comparison with `RH.YangMillsTheta.genusZ` at `N = 2` is not stated: the tree has
  `vacuum 2` and `quark 2` as `Flux 2`, not the spin-`k/2` representations for every `k`.
- Y3-11 bounds the face weights, not the terms of the flux sum: a bound on `RH.CubeGlue.fluxAmp k` for a general
  assignment is not in the tree (`fluxAmp_cube` evaluates it only on one cube).
- X1-05 gives `q₀` by a limit, not a number: an explicit `q₀` needs a lower bound on `r₁(β)` near `β = 0`; the tree has
  `r1_pos`, `r1_le` (`r₁(β) ≤ 2β/3`) and `one_sub_inv_lt_r1` (large `β`) only (grep `≤ r1`, `< r1`, `r1_ge`, `le_r1` over
  `Vendor/` and `intake/`).
- Y2-17: the Villain slice coefficients in closed form (`sliceCoeff (villain b) ν` as a Gaussian in `ν`, by Poisson
  summation) were not in the brief and are not stated.
- Filing in shared files was not done in this step: the six lines of `Vendor.lean` (`sh scripts/mk_roots.sh`),
  `RH.HeckeCoupling` in `scripts/viewer.py` (`AREA_OF_PREFIX`), rows of `scripts/intake_modules.tsv` and
  `dag/backlog.tsv`, and a `dag/STATE.md` line.
