# ym_openai_law (2026-12-24): the tree's 4D Wilson lattice, its transfer kernel and the SU(2) letter identified with OpenAI's lattice law, slice heat kernel and ym_gap's letter

Tom asked: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched
together or opens the ones that have been fixed and just go fix it. Go nuts."

This unit builds the bridge that `dag/YM_MAP.md` 8.8 names as missing: the 4D Wilson lattice of `StatementsV3`
(under `RH.TransferOperator`, `RH.OneBox`, `RH.CubeGlue`) identified with OpenAI's lattice law at `SU(n + 1)`, both its
internal `YM.Wilson.law` and its public `YangMills.wilsonLaw`. The brief was
`intake/raw/plans_2026-12-23/stitch_review/briefs/ym_openai_law.json`. Every keep and fix candidate is built, and so are
the three candidates the checker blocked only for importing `Ports/OpenaiYm` (Y1-01, Y1-02, Y1-03). Those three are the
same statements as Y3-01/02 and Y3-04/06, so each is built once.

## Where the Lean is

Four modules in `Vendor/Whole/Dec24/OpenaiLawBridge/`, namespace `RH.OpenaiLawBridge` (unused elsewhere before this):

- `Vendor.Whole.Dec24.OpenaiLawBridge.Group`: SU(n+1) and `suGauge n` (Y3-01).
- `Vendor.Whole.Dec24.OpenaiLawBridge.Lattice`: the lattice law, internal and public (Y3-02, Y3-03, Y1-01, checker note 8).
- `Vendor.Whole.Dec24.OpenaiLawBridge.Slice`: the transfer kernel, its positivity, the closed trace, plaquette
  eigenfunctions, reflection positivity (Y3-04, Y3-05, Y3-06, Y3-08, Y1-02, Y1-03).
- `Vendor.Whole.Dec24.OpenaiLawBridge.Letter`: ym_gap's SU(2) letter (Y3-07), and Y3-07 joined with Y3-08.

All 71 theorems print `[propext, Classical.choice, Quot.sound]` (`axioms.out`). There is no sorry, axiom or
native_decide.

## One change from the reviewers' statements

The reviewers wrote the side as `L : ℕ` with `[NeZero L]` and `side L := ⟨L, _⟩ : ℕ+`. In Lean, `ZMod (side L).val`
and `ZMod L` agree only after unfolding `PNat.val`, which `rw` and `simp` do not do. The first compile failed on this
(`rw [YM.Slice.square_val]`: "Did not find an occurrence of the pattern … `x` has type `LatticeSite L` but is expected
to have type `YM.Four (YM.Lattice.Per (side L))`"). So every statement here takes the side as `m : ℕ+`, and the tree's
objects are taken at `L = ↑m`. The tree's `[NeZero L]` theorems (`boxZ_cube`, `boxZ_wilson`, the instances) apply
there through `NeZero.pnat`. No hypothesis is added: every positive side is some `↑m`.

## The theorems

### Group (`SU(n + 1)` = `suGauge n`)

- `suEquiv n : SUN (n + 1) ≃ₜ* (suGauge n).El`, the identity on matrices. `suEquiv_apply`, `suEquiv_symm_apply`
  unfold it. `suEquiv_mat`: `(suGauge n).mat (suEquiv n U) = U` as a matrix. It joins `StatementsV3.SUN` with
  ym_gap's `YangMills.SpecialUnitary.suGauge`, a `YM.Gauge` of the submission.
- `suMeas n`, the same map as a measurable equivalence. `suMeas_apply`, `suMeas_symm_apply` unfold it.
- `map_sunHaar`: `Measure.map (suEquiv n) (sunHaar (n + 1)) = (suGauge n).probHaar`. `measurePreserving_suEquiv`
  and `measurePreserving_suMeas` say the same as `MeasurePreserving`. This joins `StatementsV3.sunHaar` with
  `YM.Gauge.probHaar`.
- `price_suEquiv`: `(suGauge n).price (suEquiv n U) = 1 - Re tr U / (n + 1)`. `price_suEquiv_eq_plaq`: it is
  `RH.TransferOperator.plaq (n + 1) U`. This joins the submission's `price` with the tree's plaquette density.

### Lattice (the Wilson law)

- `sum_pairs_lt`: for a finite linear order, the sum over `{p // p.1 < p.2}` equals `∑ i, ∑ j > i`. This is a helper.
- `configEquiv n m : LatticeConfig (n + 1) m ≃ᵐ YM.Wilson.Config (suGauge n) m` uncurries the links and applies
  `suEquiv` to each. `configEquiv_apply`: `configEquiv n m U (x, μ) = suEquiv n (U x μ)`. `configEquiv_symm_apply`
  is the inverse.
- `measurePreserving_configEquiv`: `latticeHaar (n + 1) m` goes to `YM.Wilson.prior (suGauge n) m`.
- `travel_square_configEquiv`: the submission's plaquette `travel U x (square i j)` is `suEquiv n` of the tree's
  `plaquetteHolonomy U x i j`.
- `energy_configEquiv`: `YM.Wilson.energy (configEquiv n m U) = ∑ x, localWilsonDensity (n + 1) m U x`.
- `wilsonAction_eq`: `wilsonAction (n + 1) m β U = β * YM.Wilson.energy (configEquiv n m U)`, with no factor of N.
  `exp_wilsonAction_eq`: `exp (-wilsonAction) = YM.Wilson.bare β (configEquiv n m U)`.
- `wilsonPartitionFunction_eq`: `wilsonPartitionFunction (n + 1) m β = YM.Wilson.partition (suGauge n) m β`.
- `wilsonExpectation_eq_of_bounded` (F measurable and bounded) and `wilsonExpectation_eq` (F continuous):
  `(wilsonExpectation (n + 1) m β F : ℂ) = YM.Wilson.moment β (F ∘ (configEquiv n m).symm)`.
- `configEquiv_gauge`: `configEquiv (gaugeTransform g U) = YM.Lattice.gauge (suEquiv ∘ g) (configEquiv U)`.
  `wilsonAction_gaugeTransform_of_energy_gauge` reads the tree's gauge invariance of `wilsonAction` off the
  submission's `energy_gauge`. `gaugeInvariant_of_gaugeTransform`: an observable invariant under every
  `gaugeTransform` is `YM.Lattice.GaugeInvariant` after `configEquiv`. These three are checker note 8, which joins
  `StatementsV3.gaugeTransform` with `YM.Lattice.gauge`.
- `suGroup n : YangMills.GaugeGroup` is SU(n+1) as the public specification's gauge group, with Lie algebra
  `(suGauge n).lie`; its `generates` field is `Iff.rfl`. `pubEquiv n m` is `configEquiv` typed into
  `YangMills.Configuration (suGroup n) m`. `measurePreserving_pubEquiv` is its measure statement.
- `wilsonEnergy_eq_energy`: `YangMills.wilsonEnergy (g := suGroup n) U = YM.Wilson.energy U` on every side `l`.
  This is the submission's own `WilsonBridge.energy_eq` at SU(n+1), proved again from `square_val`;
  `OpenaiYm.WilsonBridge` had no olean when this unit started (it has had one since 01:33), and this unit does not
  import it. `wilsonEnergy_pubEquiv`: the public energy of `pubEquiv U` is `∑ x, localWilsonDensity`.
- `gibbs N L β`: the tree's Gibbs law `latticeHaar.withDensity (exp (-wilsonAction) / wilsonPartitionFunction)`, a
  new definition. Before this, `StatementsV3` had only the expectation ratio.
- `gibbs_preserving_law`: `MeasurePreserving (configEquiv n m) (gibbs (n + 1) m β) (YM.Wilson.law (suGauge n) m β)`.
- `gibbs_preserving`: `MeasurePreserving (pubEquiv n m) (gibbs (n + 1) m β)
  (YangMills.wilsonLaw (suGroup n) m β (suGauge n).probHaar)`. This is the measure in the public
  `WilsonFamily.finiteMoment`, at the same β.
- `wilsonExpectation_eq_public`: `wilsonExpectation (n + 1) m β F = ∫ V, F (pubEquiv.symm V) ∂wilsonLaw …` for every
  real F, with no regularity hypothesis.

### Slice (the transfer kernel)

- `flatIso a : Fin 3 ≃o YM.Slice.Flat a` is `finSuccAboveOrderIso a`. `rowEquiv m a : SliceSite m ≃ YM.Slice.Row a m`.
  `rowEquiv_symm_apply` unfolds it. `rowEquiv_symm_forward`: the submission's `forward a v p` is the tree's
  `sliceShift`. `pairEquiv a`: the pairs `i < j` of `Fin 3` are `YM.Slice.Pair a`.
- `leafEquiv n m a : SliceConfig (n + 1) m ≃ᵐ YM.Slice.Leaf (suGauge n) a m` and
  `threadEquiv n m a : SliceGauge (n + 1) m ≃ᵐ YM.Slice.Thread (suGauge n) a m`, for every axis `a`.
  `leafEquiv_apply` and `threadEquiv_apply` unfold them.
- `measurePreserving_leafEquiv`: `sliceHaar` goes to `YM.Slice.trans`. `measurePreserving_threadEquiv`: `gaugeHaar`
  goes to `YM.Slice.threads`.
- `smallLoop_leafEquiv`: the submission's `smallLoop` is `suEquiv` of the tree's `slicePlaquette`.
  `connect_leafEquiv`: `connect` is `suEquiv` of the inverse of the tree's `timePlaquette`.
- `potential_leafEquiv`: `YM.Slice.potential a (leafEquiv U) = sliceAction U`.
  `transition_leafEquiv`: `YM.Slice.transition a (leafEquiv U) (leafEquiv V) (threadEquiv W) = timeAction U W V`.
  `weight_leafEquiv` is the submission's `weight` in the tree's exponentials.
- `heat_leafEquiv`: `YM.Slice.heat a β (leafEquiv U) (leafEquiv V) = transferKernel (n + 1) m β (U, V)` at every axis.
  This joins `RH.TransferOperator.transferKernel` with OpenAI's slice heat kernel (Y3-04, Y1-02).
- `kin_leafEquiv`: ym_gap's `YangMills.PlaquetteLetter.kin (suGauge n) a β (leafEquiv U) (leafEquiv V) = linkKernel β U V`.
- `leafEquiv_sliceRotate`: `leafEquiv (sliceRotate g U) = YM.Slice.repaint a (leafEquiv U) (threadEquiv g)`.
  `heat_repaint`: `heat a β X (repaint a Y u) = heat a β X Y` for every leaf and thread of `suGauge n`, derived from
  the tree's Gauss law `transferKernel_gauge_right` (checker note 8, slice half).
- `transferKernel_nnKernel`: for `β ≥ 0`, `YM.Analysis.NNKernel fun U V => (transferKernel (n + 1) m β (U, V) : ℂ)`.
  For every finite family of slices the kernel matrix is positive semidefinite. It comes from the submission's
  `step_positive` through `heat_leafEquiv`. It puts the OS-3 row of YM_MAP section 4 (positivity at the cutoff) on
  the tree's operator, in the language the record uses for `RH.YMPositivity` (Y3-06, Y1-02).
- `integral_cycle_congr` and `closed_replicate` are helpers: `YM.TimeKernel.closed μ (List.replicate (T + 1) h)` is
  the cyclic integral over `Fin (T + 1)`.
- `periodZ G s a β T` is defined here as ym_gap's `SliceGaussLaw.periodZ` (`closed (trans s G a) (replicate T (heat a β))`),
  which is not in the tree.
- `periodZ_eq_cyclic`: `periodZ (suGauge n) m a β T = cyclic (sliceHaar (n + 1) m) (transferKernel (n + 1) m β) T` for
  `T ≠ 0`. `periodZ_eq_boxZ`: `= RH.OneBox.boxZ (n + 1) β T m m m`. These join the submission's closed trace and
  ym_gap's `periodZ` with `RH.TransferOperator.cyclic` and `RH.OneBox.boxZ` (Y3-05).
- `boxZ_eq_partition`: `boxZ (n + 1) β m m m m = YM.Wilson.partition (suGauge n) m β`, by the tree's `boxZ_wilson` and
  `wilsonPartitionFunction_eq`. `boxZ_eq_partition_of_seen` states the same over ℂ, by `periodZ_eq_boxZ` and the
  submission's `YM.Slice.Time.partition_seen`, without `boxZ_wilson`. The two proofs of one identity agree, as the
  candidate asked.
- `card_flat`, `card_tile` are helpers: `card (Tile a m) = m ^ 3 * 3`.
- `linkKernel_plaquette`: for side `m > 1`, `β ≥ 0` and `i < j`,
  `∫ V, linkKernel β U V * tr (slicePlaquette V x i j) ∂sliceHaar = linkZ (suGauge n) β ^ (m ^ 3 * 3) * letter (suGauge n) β ^ 4 * tr (slicePlaquette U x i j)`.
  Spatial plaquettes are eigenfunctions of the tree's link kernel. It comes from ym_gap's `kin_plaquette_su` (Y3-08).
- `reflectConfig C U` is the submission's `C.pullC` on the tree's configurations.
  `interior_of`: a continuous F that is invariant under every `gaugeTransform` and depends only on the links with
  both ends in `C.sector` is a `YM.Cells.Interior C.sector` observable after `configEquiv`.
  `wilsonExpectation_reflection_nonneg'` (OpenAI's `Interior` as hypothesis) and `wilsonExpectation_reflection_nonneg`
  (tree-side hypotheses only): for a cut `C : YM.Cells.Cut m` (even side, link or site seam, any axis) and `β ≥ 0`,
  `0 ≤ wilsonExpectation (n + 1) m β (fun U => F U * F (reflectConfig C U))`. It comes from the submission's
  `YM.Slice.reflected_positive`. This is the lattice counterpart of `EuclideanOSPackage.os2_reflection_positivity` on
  the tree's measure (Y1-03).

### Letter (ym_gap's SU(2) letter)

- `integral_su2`, `ret_su2`, `linkWeight_su2` are helpers. `linkZ_su2`: `linkZ (suGauge 1) β = e^{-β} · Zβ β`.
- `letter_su2_haar`: `letter (suGauge 1) β = (∫ halfReTr U · plaqWeight β U ∂sunHaar 2) / Zβ β`.
- `letter_su2`: `letter (suGauge 1) β = r1 (β / 2)` for every β. `letter_su2_eq_kappa`: `= YMCentre.Toy2D.kappa β 1`.
  `letter_su2_eq_mR`: `= RH.WilsonBessel.mR β` for `β > 0`. These join ym_gap's `YangMills.LatticeLetter.letter` with
  `RH.ClassGaugeBridge.r1` (through `RH.MigdalJoin.wilsonLaw_eq_haar` and `RH.WilsonLoops.wilsonLaw_ratio`),
  Seth's `kappa` and the Bessel ratio.
- `letter_su2_strictMono`: `StrictMono (letter (suGauge 1))`. `existsUnique_letter_su2`: for `q > 1` exactly one
  `β ≥ 0` has `letter (suGauge 1) β ^ 4 = q⁻¹`. ym_gap's `LetterCoupling` header lists the uniqueness of β_q as
  not there; this gives it at SU(2) (Y3-07).
- `letter_su2_couplingStar`: `letter (suGauge 1) (2 * couplingStar q) = 1 / cosh (RH.BoostRotation.rapidity q)`.
- `brandt167_cusp_letter`: for a cusp eigenvector of `B₂(167)` at 2 with eigenvalue λ and `k ≥ 2`,
  `|heckeSeq 2 λ k| / heckeSeq 2 3 k < letter (suGauge 1) (2 * couplingStar 2) ^ k`. It comes from
  `RH.BrandtLoops.brandt167_cusp`.
- `linkKernel_plaquette_su2`: on SU(2) slices of side `m > 1`, for `β ≥ 0` and `i < j`,
  `∫ linkKernel β U V · tr V_p = (e^{-β} Zβ β) ^ (m ^ 3 * 3) · r1 (β / 2) ^ 4 · tr U_p`. The statement uses tree objects
  only. It joins Y3-08 and Y3-07 (the reviewer's "for SU(2) the eigenvalue is r1(β/2)⁴").

## Not built

- Checker note 7 (OpenAI's `reflected_positive` and chessboard bounds against `RH.OneBox.siteKernel_nonneg` and
  `Box.spec`'s Cauchy–Schwarz). `siteKernel` lives on general boxes (`Links N S` with shifts `sh`), and OpenAI's slices
  live on the torus only. On the torus this unit puts both positivities on one kernel (`transferKernel_nnKernel`,
  `wilsonExpectation_reflection_nonneg`). The box case needs a `leafEquiv` for boxes, or an L²-from-pointwise
  argument for `transfer_nonneg` (a quadrature limit such as the submission's `TimeKernel.learns`). The note gives no
  statement, and none is written here.
- Checker notes 4, 5 and 6 (SliceRatio non-vacuity, the defect-to-ratio route, a third copy of the Lucas recursion)
  belong to Y3-09, Y3-10, Y3-13 and Y3-14, which are not in this brief.
- Y1 note 9: `OpenaiYm.WilsonBridge` had no olean when this unit started, and another session was building it (it
  has had one since 01:33). It is not imported: `wilsonEnergy_eq_energy` proves its `energy_eq` at SU(n+1) again.

## Imports from Ports/OpenaiYm (read only, nothing there was built or edited)

Direct imports, each with an olean under `.lake/build/lib/lean/` before this unit started:
`YmGapWick.SpecialUnitary` (Group); `OpenaiYm.YM.Wilson.Law`, `OpenaiYm.YM.Slice.Hamilton`, `OpenaiYm.YM.Gauge.Lie`,
`OpenaiYm.PublicWilson` (Lattice); `OpenaiYm.YM.Slice.Positive`, `OpenaiYm.YM.Slice.Calendar`,
`OpenaiYm.YM.Slice.Reflection`, `OpenaiYm.YM.TimeKernel.Trace` (Slice); `YmGapWick.LetterCoupling` (Letter).
Their closure has 42 port modules: OpenaiYm.PublicTheory, PublicWilson; YM.Analysis.{MomentPD, Projected, Quadrature};
YM.Cells.{Cut, Interior}; YM.Complex.{Columns, Gaps, Holder}; YM.Gauge.{Lie, MatrixGroup};
YM.Lattice.{Box, Faces, Path, Site, Subdivision, Support}; YM.Slice.{Calendar, Copies, Gate, Hamilton, Independent,
Levels, Mirror, Positive, Reflection, Segment, Sequence, Strips, Tour}; YM.Space.Index; YM.TimeKernel.{Trace, Unit};
YM.Wilson.{Law, Symmetry}; YmGapWick.{LatticeLetter, LetterCoupling, PlaquetteDecay, PlaquetteLetter, SpecialUnitary,
UnitaryCommutant}. `YmGapWick.SpecialUnitary` and `OpenaiYm.PublicTheory` both `import Mathlib`, so each of these
modules has all of Mathlib in its closure. Before every `lake build`, `lake build --no-build <module>:deps` reported
all targets up to date, so no port module was rebuilt.

These are the first Vendor modules to import `OpenaiYmPort`. Once `scripts/mk_roots.sh` lists them in `Vendor.lean`,
`lake build Vendor` depends on the 42 port modules above. Another session is still repairing that port by hand, so a
change there would rebuild these modules and the Vendor root.

## Memory and time

- The imports probe alone (`scratch/Imports.lean`, all the imports of the four files together) peaked at 6.2 GB in
  11 s.
- Each file under `lake env lean` peaked at 6.0–6.5 GB and took 4–5 s.
- The final builds: Group 4.7 s, Lattice 3.7 s at 6.4 GB, Slice 4.3 s at 6.4 GB, Letter 3.3 s at 6.8 GB.
- `Axioms.lean` peaked at 6.3 GB in 4 s.
- Rerun after the WilsonBridge wording was corrected: each file 6.0–6.4 GB in 4 s; `lake build --no-build` found every
  target up to date before each `lake build`, so no port module was rebuilt; `Axioms.lean` 6.2 GB in 4 s, output unchanged.

## How to check

`lake env lean intake/raw/plans_2026-12-24/ym_openai_law/Axioms.lean` (through
`sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900 …`) prints one line per theorem. All 71 lines
show `[propext, Classical.choice, Quot.sound]` (`axioms.out`). The modules build with
`lake build Vendor.Whole.Dec24.OpenaiLawBridge.Letter` (it builds the other three).
