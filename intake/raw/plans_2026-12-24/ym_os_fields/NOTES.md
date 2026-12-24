# ym_os_fields (2026-12-24): the fields of Seth's `WightmanMassGapQFT` and `EuclideanOSPackage` that follow from the rest or from the lattice, the Wilson measure's translations and axis permutations, and the negation of `LatticePolyakovGap1`

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

This unit builds the brief `intake/raw/plans_2026-12-23/stitch_review/briefs/ym_os_fields.json` (candidates Y1-19, Y1-20,
Y1-21, Y2-25, all four kept by the checker). All four are built. 65 theorems. 63 use the axioms `propext`,
`Classical.choice`, `Quot.sound`; `central_left` and `central_right` use `propext` only. No `sorry`.

## Where the Lean is

- `Vendor/Whole/Dec24/OSFields/MassGapFields.lean`, module `Vendor.Whole.Dec24.OSFields.MassGapFields` (Y1-19).
- `Vendor/Whole/Dec24/OSFields/ActionLattice.lean`, module `Vendor.Whole.Dec24.OSFields.ActionLattice` (Y1-20).
- `Vendor/Whole/Dec24/OSFields/WilsonSymmetry.lean`, module `Vendor.Whole.Dec24.OSFields.WilsonSymmetry` (Y1-21).
- `Vendor/Whole/Dec24/OSFields/PolyakovRefutation.lean`, module `Vendor.Whole.Dec24.OSFields.PolyakovRefutation` (Y2-25).
- Namespace `RH.OSFields` throughout.
- `Axioms.lean` here imports the four modules and prints the axioms of every theorem; `axioms.out` is its output.

Each module was compiled with `lake env lean` and then built with `lake build <module>` (peak memory 2.7 to 6.1 GB). The
modules are not yet in `Vendor.lean`, `dag/backlog.tsv`, `dag/STATE.md`, `scripts/intake_modules.tsv` or the viewer's
areas: the main session files them.

## The theorems

### `MassGapFields` (Y1-19): two fields of `WightmanMassGapQFT` follow from the others

Joins `StatementsV3.WightmanMassGapQFT` with itself.

- `hamiltonian_gap_of_semigroup`. On a real inner product space, if `T 0 = id`, `‖T t ψ‖ ≤ e^{-Δ t} ‖ψ‖` for all `t ≥ 0`,
  and `t ↦ T t ψ` has derivative `-Hψ` within `[0, ∞)` at `0`, then `Δ ‖ψ‖² ≤ ⟪ψ, Hψ⟫`. Proof: `f t = ⟪ψ, T t ψ⟫` is at
  most `g t = e^{-Δ t} ‖ψ‖²` with `f 0 = g 0`, so the right slopes of `g - f` at `0` are `≥ 0`, and their limit is
  `-Δ‖ψ‖² + ⟪ψ, Hψ⟫`. (The brief's unused argument `Ω` is dropped, as the checker said.)
- `hamiltonian_mass_gap_of`. For every `Q : WightmanMassGapQFT N` and `ψ : Q.core` with `⟪Q.vacuum, ψ⟫ = 0`,
  `Q.Δ ‖ψ‖² ≤ ⟪ψ, Q.H ψ⟫`: the field `hamiltonian_mass_gap` from `T_zero`, `semigroup_mass_gap`, `H_generates_T`.
- `Δ_pos_of`. `0 < Q.Δ`: the field `Δ_pos` from `Δ_eq_os` and `osData.massGap_pos`.

So the gap content of `ClayYangMillsSUN` is the field `semigroup_mass_gap`; a construction of `WightmanMassGapQFT` does
not have to prove `hamiltonian_mass_gap` or `Δ_pos`.

### `ActionLattice` (Y1-20): the action-density realisation satisfies the lattice fields of `EuclideanOSPackage`

Joins `StatementsV3.localWilsonDensity` (with its lemmas `localWilsonDensity_continuous`,
`localWilsonDensity_gaugeTransform`, `localWilsonDensity_configShift`) with the `latObs_*` fields and `WithinLatticeStencil`
of `StatementsV3.EuclideanOSPackage`.

- `withinStencil_self`: `WithinLatticeStencil R y y`. `withinStencil_shift`: `WithinLatticeStencil 1 y (latticeShift y μ)`
  (witness `δ = Pi.single μ 1`).
- `plaquetteHolonomy_local`: if `U` and `U'` agree on every link `(z, μ)` with `z` in the radius-one stencil of `y`, the
  plaquette holonomies at `y` agree.
- `localWilsonDensity_local`: the same for `localWilsonDensity N L · y`, locality at radius one.
- `localWilsonDensity_lattice_fields`: `localWilsonDensity` is continuous, gauge invariant, translation covariant, local at
  radius one (the brief's statement).
- `actionObs_lattice_fields`: the same four for `U ↦ z (localWilsonDensity N L U y - c)` with any `z`, `c`, which is the
  form the field `actionObs_latObs` pins `latObs k actionObs` to: `latObs_continuous`, `latObs_gauge_invariant`,
  `latObs_trans_covariant`, `latObs_local` at `actionObs` with `stencilRadius = 1`.
- `package_actionObs_local_one`: in every `P : EuclideanOSPackage N`, `P.latObs k P.actionObs` is local at radius one,
  whatever `P.stencilRadius k P.actionObs` is (from `actionObs_latObs` and `localWilsonDensity_local`).
- `stencil_one_phys_zero`: `a_k → 0` gives `1 · a_k → 0`, the field `stencil_phys_zero` at radius one.

### `WilsonSymmetry` (Y1-21): translations and axis permutations of `wilsonExpectation`

Joins `StatementsV3.configShift` and `localWilsonDensity_configShift` with the relabelling argument of
`RH.OneBox.siteZ_congr` (its lemma `RH.OneBox.planes_perm` is used directly, and `RH.TransferOperator.plaq_inv`).

- `wilsonAction_configShift`: `wilsonAction N L β (configShift z U) = wilsonAction N L β U`.
- `shiftEquiv`, `shiftEquiv_apply`: `configShift z` is the measurable equivalence `(piCongrLeft (+z)).symm`.
- `measurePreserving_configShift`: `configShift z` preserves `latticeHaar N L`.
- `wilsonExpectation_configShift`: `wilsonExpectation N L β (F ∘ configShift z) = wilsonExpectation N L β F`.
- `sitePerm σ` (`x ↦ x ∘ σ⁻¹`), `sitePerm_apply`, `sitePerm_latticeShift`: `sitePerm σ (x + e_μ) = sitePerm σ x + e_{σ μ}`.
- `permConfig σ U x μ = U (sitePerm σ x) (σ μ)`; `plaquetteHolonomy_permConfig`: its plaquette at `(x, μ, ν)` is the
  plaquette of `U` at `(sitePerm σ x, σ μ, σ ν)`.
- `plaq_plaquetteHolonomy_swap`: `1 - Re tr / N` of a plaquette does not see the order of its two directions.
- `localWilsonDensity_permConfig`, `wilsonAction_permConfig`: the density moves to `sitePerm σ x`, the action is unchanged.
- `permEquiv`, `permEquiv_apply`, `measurePreserving_permConfig`: `permConfig σ` is a measurable equivalence preserving
  `latticeHaar N L`.
- `wilsonExpectation_perm`: `wilsonExpectation N L β (fun U => F (fun x μ => U (fun ν => x (σ.symm ν)) (σ μ))) =
  wilsonExpectation N L β F` (the brief's statement).

These are the lattice form of `os1_iso4_covariance` for expectations, not only for the partition function.

### `PolyakovRefutation` (Y2-25): `¬ LatticePolyakovGap1`

Joins `YMCentre.Compactified.LatticePolyakovGap1` (in `GGLondonModel.lean`) with the Hopf-coordinate Haar measure
(`YMCentre.Compactified.hopfMeasure_eq_smul_sunHaar`, `integral_hopfMeasure`, `YMCentre.Toy2D.halfReTr_hopf`), with
`ggPartition_pos` and `ggExpect_const` (`MeasurePos.lean`), and with `shiftObs_gauge_inv` (`HopfHaar.lean`).

The proof does not follow the brief's plan (the sign of a plaquette about a median of its law). It uses the centre
symmetry, which needs only one Haar-null set:

- `volume_cos_eq_zero`, `measurableSet_equator`, `hopfMeasure_equator`, `sunHaar_equator`: the equator
  `{U ∈ SU(2) | ½ Re tr U = 0}` has Haar measure `0`. In Hopf coordinates `½ Re tr = cos a cos η` with `cos η > 0` on the
  box, so the set is `cos a = 0`, a countable set times a plane; `hopfMeasure = c • sunHaar 2` with `c ≠ 0` because
  `∫ 1 ∂hopfMeasure = 2π²`.
- `zc` (the centre `-1`), `coe_zc`, `zc_comm`, `zc_mul_zc`, `halfReTr_zc_mul` (`½ Re tr (-A) = -½ Re tr A`), `zc_pow_odd`.
- `flipVal`, `flipVal_comm`, `flipLinks`, `flipCfg`: every link of direction `0` multiplied by `-1`.
  `central_left`, `central_right` (two central factors cancel in a four-term product), `spatialPlaq_flip`,
  `temporalPlaq_flip`, `ggBoltzmann_flip`: every plaquette, so the Boltzmann weight, is unchanged.
  `flipEquiv`, `flipEquiv_apply`, `measurePreserving_flip`: the flip preserves `ggBaseMeasure`.
- `axisSite`, `polyW`, `polyW_succ`, `polyakov`: the Polyakov loop, the ordered product of the `L` links `(n e_0, 0)`.
  `shiftSite_axisSite`, `axisSite_self`, `axisSite_ne`. `polyW_gauge`, `halfReTr_polyakov_gauge`: under `ggGaugeAct g` the
  loop is conjugated by `g 0`, so `½ Re tr` of it is gauge invariant. `polyW_flip`, `halfReTr_polyakov_flip`: for odd `L`
  the flip negates `½ Re tr` of it.
- `polyW_mulSingle`, `polyakov_mulSingle`, `continuous_polyW`, `measurable_polyakov`, `map_polyakov_mul_left`: multiplying
  the first link by `v` multiplies the loop by `v`, so the law of the loop under product Haar is left invariant, hence
  `c' • sunHaar 2` (`Measure.isMulInvariant_eq_smul_of_compactSpace`). `linkHaar_polyakov_equator`,
  `ggBase_polyakov_equator`: the loop is on the equator with probability `0`.
- `polySign L` (`+1` where `½ Re tr (polyakov L) ≥ 0`, else `-1`), `polySign_mul_self`, `abs_polySign`, `polySign_gauge`,
  `polySign_flip`. `ggExpect_polySign`: for odd `L`, `ggExpect L b (polySign L) = 0` (the flip negates it off a null set
  and keeps the measure and the weight). `ggConn_polySign`: for odd `L` and `b > 0`,
  `ggConn L b (polySign L) (polySign L) = 1`.
- `polySignObs`, `antipode`, `partnerObs`: two `LocalGaugeInvObs`; `partnerObs` at `L` is `polySign L` shifted by
  `-antipode L`. `shiftObs_partner`: `shiftObs (antipode L) partnerObs = polySign L`. `torusDist3_antipode`:
  `torusDist3 L 0 (antipode L) = 3 ⌊L/2⌋`.
- `not_latticePolyakovGap1 : ¬ LatticePolyakovGap1`. Given `b₀`, `c`, take `b = b₀` and the pair above; at
  `L = 2M + 1` the connected correlator is `1` while `K e^{-e^{-c b₀} · 3M} < 1` once `M > K / (3 e^{-c b₀})`.

The counterexample uses that `LocalGaugeInvObs.eval` may depend on `L` and that `radius` constrains nothing; a decay
statement for this model has to restrict the observables.

## Not built, and lines for the main session

- Everything in the brief is built.
- The docstrings of `GGLondonModel.lean` (module docstring item 4, the docstrings of `LocalGaugeInvObs` and
  `LatticePolyakovGap1`) name `PolyakovHonesty.not_latticePolyakovGap1`, `StrictLocalObs.antipodalPartner`,
  `StrictLocalObs.StrictLocalGaugeInvObs` and `StrictLatticePolyakovGap1`. None of these is in the repository. The negation
  is now `RH.OSFields.not_latticePolyakovGap1`. Those docstrings were not edited here: a change to `GGLondonModel.lean`
  rebuilds every module of `Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/` that imports it, and the main session decides
  when to do that.
