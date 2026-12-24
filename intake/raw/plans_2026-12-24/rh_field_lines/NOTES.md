# rh_field_lines (2026-12-24): GRH for χ₋₄, χ₋₃, χ₅ from New.grh and from OpenAI's ERH at ℚ(i), ℚ(√−3), ℚ(√5), and the record's statements that carried them, as theorems

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

This unit builds the brief `intake/raw/plans_2026-12-23/stitch_review/briefs/rh_field_lines.json` (13 candidates and the
checker's missed notes). Every keep and fix candidate is built, each statement once. 52 theorems, every one with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`.

## Where the Lean is

- `Vendor/Whole/Dec24/FieldLines/GaussianLines.lean`, module `Vendor.Whole.Dec24.FieldLines.GaussianLines`, namespace
  `RH.FieldLines.Gaussian` (ℚ(i), χ₋₄).
- `Vendor/Whole/Dec24/FieldLines/EisensteinGoldenLines.lean`, module `Vendor.Whole.Dec24.FieldLines.EisensteinGoldenLines`,
  namespaces `RH.FieldLines.Eisenstein` (ℚ(√−3), χ₋₃, the order-12 count) and `RH.FieldLines.Golden` (ℚ(√5), χ₅).
- `Vendor/Whole/Dec24/FieldLines/GrhForms.lean`, module `Vendor.Whole.Dec24.FieldLines.GrhForms`, namespace
  `RH.FieldLines.Forms` (grh-compact's challenge statements, OpenAI's forms, the von Koch door for number fields).
- `Vendor/Whole/Dec24/FieldLines/StripFills.lean`, module `Vendor.Whole.Dec24.FieldLines.StripFills`, namespace
  `RH.FieldLines.Strips` (the zero-free strips the record named as inputs, de Bruijn–Newman, Hawking–Page).
- `Axioms.lean` here imports the four modules and prints the axioms of each theorem; `axioms.out` is its output.
- `scratch/Imports.lean` is the imports probe (the union of all four files' imports).

The modules are not yet in `Vendor.lean`, the backlog, `dag/STATE.md` or the viewer's areas: the main session files them.

## The theorems

### `RH.FieldLines.Gaussian` (ℚ(i))

- `grhChi4 : GRHchi4`. Every zero of `L(s, χ₋₄)` with `0 < Re s < 1` has `Re s = ½` (`RH.DimensionCollapse.GRHchi4`).
  Joins grh-compact's `New.grh` (through `New.zeros_on_line` at modulus 4) to the D-ladder's `GRHchi4`.
- `grhChi4_openai : GRHchi4`. The same statement, from OpenAI's ERH at ℚ(i): a zero of `L(χ₋₄)` is a zero of
  `RH.ShtukaRH.gaussLFun = ζ · L(χ₋₄)`, whose strip zeros are on the line by `RH.ShtukaRH.gaussLFun_zero_strip_dedekind`
  (`RH.ERHBridge.fc_of_openai` at `CyclotomicField 4 ℚ`). Joins OpenAI's `dedekindZeta_criticalLine` to `GRHchi4`
  without `New.grh`. The two `chiC` (`RH.DLadder.Low.chiC`, `RH.Plans.DedekindGaussian.chiC`) are different constants
  with the same body, and the kernel accepts them as equal.
- `d2Lines : D2Lines`. Every zero of the Mellin transform of the regularised ℤ² theta function in `0 < Re s < 2` has
  `Re s = 1`. It is `RH.DimensionCollapse.d2Lines_iff` with `RH.riemann_hypothesis` and `grhChi4`. Discharges the D = 2
  rung's open input.
- `cuboct_lines`. Every zero of the Mellin transform of `RH.JitterbugStates.colourSpectrum 1 1` in `0 < Re s < 2` has
  `Re s = 1`. It is `RH.JitterbugStates.cuboct_lines_of_rh` with both hypotheses supplied; `RH.RootFill` had filled only
  the RH one and left `hL`.
- `gauss_ne_zero`. `ζ(s) L(s, χ₋₄) ≠ 0` for `Re s > ½`: the strip from OpenAI's ERH at ℚ(i), `Re s ≥ 1` with `s ≠ 1`
  from `RH.DedekindLine` (through `gaussLFun_ne_zero_dedekind`), `s = 1` from `riemannZeta_one_ne_zero` and
  `RH.Plans.DedekindGaussian.LFunction_chiC_one_ne_zero`. Discharges the input of the ℚ(i) door
  `RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero`.
- `riemannHypothesis_gaussian : RiemannHypothesis`. The ℚ(i) door applied to `gauss_ne_zero`: RH through
  `ζ_{ℚ(i)} = ζ · L(χ₋₄)` and OpenAI's ERH at ℚ(i).
- `gaussLFun_zero_strip_grhCompact`. Every zero of `ζ · L(χ₋₄)` with `0 < Re s < 1` has `Re s = ½`, both factors from
  grh-compact (`New.zeta_zeros_on_line New.grh`, `New.zeros_on_line New.grh`). `RH.ShtukaRH.gaussLFun_zero_strip` takes its
  `ζ` factor from OpenAI; this one takes nothing from OpenAI's ERH.
- `cm_gaussian_grhCompact : RH.ERHBridge.CM.DedekindZetaZerosOnLine (CyclotomicField 4 ℚ)`. `ζ · L(χ₋₄)` continues
  `ζ_{ℚ(i)}` to `ℂ ∖ {1}` and its every zero `s ≠ 1` with `Re s > 0` is on `Re s = ½`. Joins
  `RH.ShtukaRH.dedekindZeta_cyclotomicField_four` to grh-compact's zeros, with Mathlib's nonvanishing on `Re s ≥ 1`
  (`RH.ShtukaRH.gaussLFun_ne_zero`).
- `fc_gaussian_grhCompact : RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField 4 ℚ)`. ERH for ℚ(i) in the Formal
  Conjectures form, the bridge's `fc_of_cm` applied to `cm_gaussian_grhCompact`. It sits beside `RH.ERHBridge.fc_of_openai`
  at the same field. The identification `ζ_{ℚ(i)} = ζ · L(χ₋₄)` itself goes through OpenAI's Euler product lemma
  (`OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`, inside ShtukaRH), so ERH for ℚ(i) here uses no ERH theorem of
  OpenAI, but it does use that Euler product.

### `RH.FieldLines.Eisenstein` (ℚ(√−3) and the order-12 count)

- `grhChi3`. Every zero of `L(s, χ₋₃)` with `0 < Re s < 1` has `Re s = ½`, from `New.zeros_on_line New.grh` at modulus 3.
- `leta0_ne_zero`. `RH.PhotonSector.Leta0 s ≠ 0` for `Re s > ½` (`Leta0 = ζ · L(χ₋₃)`), from the leaf
  `RH.zeta_ne_zero_of_half_lt_re` and `RH.generalized_riemann_hypothesis` at modulus 3 with `chiNeg3_ne_one`. Discharges
  the input of the photon-sector door `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` and the right side of
  `RH.JitterbugStates.triangle_state_iff`.
- `riemannHypothesis_photon : RiemannHypothesis`. The photon-sector door applied to `leta0_ne_zero`.
- `leta0_isDedekindZeta : RH.ERHBridge.FC.ERH.IsDedekindZeta (CyclotomicField 3 ℚ) Leta0`. `Leta0` is holomorphic off `1`
  (`RH.PhotonSector.Leta0_differentiableAt`) and equals `ζ_{ℚ(ζ₃)}` on `Re s > 1`
  (`RH.EisensteinCount.dedekindZeta_eq_leta0`, from the SU(3) torus's Eisenstein count). Joins the Eisenstein count to the
  ERH bridge.
- `leta0_zero_strip_openai`. Every zero of `Leta0` with `0 < Re s < 1` has `Re s = ½`, by `RH.ERHBridge.fc_of_openai` at
  `CyclotomicField 3 ℚ` on `leta0_isDedekindZeta`. OpenAI's ERH at ℚ(√−3), independent of `New.grh`.
- `grhChi3_openai`. GRH for `χ₋₃` in the strip, from `leta0_zero_strip_openai` (a zero of `L(χ₋₃)` is a zero of `Leta0`).
- `leta0_ne_zero_openai`. `Leta0 s ≠ 0` for `Re s > ½`: the strip from OpenAI's ERH at ℚ(√−3), `Re s ≥ 1` with `s ≠ 1`
  from `RH.DedekindLine.isDedekindZeta_ne_zero_of_one_le_re`, `s = 1` from `RH.JitterbugStates.Leta0_one_ne_zero`. The
  photon-sector door's input from OpenAI's theorem, without `New.grh` or the GRH root.
- `riemannHypothesis_photon_openai : RiemannHypothesis`. The photon-sector door applied to `leta0_ne_zero_openai`.
- `triangle_state`. Some `F`, differentiable on `Re s > ½` away from `1`, equals `RH.JitterbugStates.triSpectrum` on
  `Re s > 1` and has no zero on `Re s > ½` away from `1`. It is `triangle_state_iff.2 leta0_ne_zero`; it discharges the
  triangle door's open input.
- `chi12C_ne_one : RH.TwelveFold.chi12C ≠ 1`. Shown at the unit `5`: `χ₁₂(5) = χ₋₄(5) χ₋₃(5) = 1 · (−1) = −1`, through
  Mathlib's `DirichletCharacter.changeLevel_eq_cast_of_dvd'`. A short lemma the tree lacked; `z12_ne_zero` needs it.
- `z12_ne_zero`. `RH.TwelveFold.Z12 s ≠ 0` for `Re s > ½` (`Z12 = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)`), from the leaf and the GRH
  root, with `RH.WCK.chiC_ne_one`, `chiNeg3_ne_one`, `chi12C_ne_one`. Discharges the input of
  `RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero`.
- `riemannHypothesis_twelve : RiemannHypothesis`. The order-12 door applied to `z12_ne_zero`.

### `RH.FieldLines.Golden` (ℚ(√5))

- `grhChi5`. Every zero of `L(s, χ₅)` with `0 < Re s < 1` has `Re s = ½`, from `New.zeros_on_line New.grh` at modulus 5.
- `goldenRH_openai : RH.Golden.GoldenRH`. `ζ(s) L(s, χ₅) ≠ 0` for `Re s > ½`, from OpenAI's `dedekindZeta_criticalLine` at
  `RH.GoldenResidue.K = QuadraticAlgebra ℚ 1 1`. OpenAI's `g` is the golden door's `goldenReg` on `Re s > ½`
  (`RH.GoldenResidue.goldenReg_unique`); in the strip its zeros are on the line, on `Re s ≥ 1` `golden_ne_zero_of_one_le_re`
  (Mathlib's nonvanishing) applies, and `goldenReg_one_ne_zero` at `1`. The tree's `RH.Golden.goldenRH` came from GRH at
  modulus 5 (`Solutions/S_RH_Golden_goldenRH.lean`); this is the route through the field ℚ(√5) itself, through
  `goldenRH_iff_dedekind`.
- `riemannHypothesis_golden_openai : RiemannHypothesis`. The golden door `RH.GoldenResidue.riemannHypothesis_of_dedekindGolden`
  applied to `goldenRH_iff_dedekind.1 goldenRH_openai`.
- `grhChi5_openai`. GRH for `χ₅` in the strip, from OpenAI's ERH at ℚ(√5): OpenAI's entire `g` equals `goldenReg` on all of
  `ℂ` (both entire, equal on `Re s > 1`, identity theorem on `univ`), and a strip zero of `L(χ₅)` is a zero of
  `goldenReg = (s − 1) ζ L(χ₅)`.

### `RH.FieldLines.Forms` (the statement layer)

- `dirichletLZerosOnLine : DirichletLZerosOnLine`, from `New.zeros_on_line New.grh`.
- `primitive_of_zerosOnLine`. `DirichletLZerosOnLine → PrimitiveDirichletLZerosOnLine`.
- `primitiveDirichletLZerosOnLine : PrimitiveDirichletLZerosOnLine`. grh-compact's comparator challenge statement in the
  built tree, from `New.grh`. Before this, only the comparator's `verification/comparator/Solution.lean`
  (`GRH_primitive_zeros_for_comparator`, outside the build) proved it.
- `riemannZetaZerosOnLine : RiemannZetaZerosOnLine`, from `New.zeta_zeros_on_line New.grh`.
- `riemannZetaZerosOnLine_iff : RiemannZetaZerosOnLine ↔ RiemannHypothesis`, `Iff.rfl`.
- `dirichletLZerosOnLine_iff : DirichletLZerosOnLine ↔ RH.OpenAIERH.DirichletCriticalLine`, `Iff.rfl`.
- `everyCharacter_iff : RH.AlpoClose.EveryCharacter ↔ DirichletLNonvanishingRightOfHalf`, `Iff.rfl`.
- `nonvanishing_iff_zerosOnLine : DirichletLNonvanishingRightOfHalf ↔ DirichletLZerosOnLine`. grh-compact's
  `New.zeros_on_line` one way, OpenAI's door (b) `RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine` the other.
- `grhCompact_challenge_openai`. All four of grh-compact's challenge statements, from OpenAI's route alone:
  `RH.OpenAIERH.riemannHypothesis`, `RH.BilliardBound.generalizedRH_openai`, `RH.BilliardBound.dirichletCriticalLine_openai`,
  with no use of `New.grh`.
- `openAICriticalLine_iff : RH.NFVonKoch.OpenAICriticalLine ↔ RH.OpenAIERH.CriticalLine`, `Iff.rfl`. Both bodies include
  `g 1 ≠ 0`.
- `openAICriticalLine : RH.NFVonKoch.OpenAICriticalLine`, from `RH.OpenAIERH.dedekindZeta_criticalLine`.
- `zeroFree_of_lcmBoundK (K) (h : RH.NFVonKoch.LcmBoundK K)`. The von Koch door `RH.NFVonKoch.zeroFree_of_lcmBoundK` with
  `openAICriticalLine` supplied; `LcmBoundK K` stays a hypothesis. This is R1-19 and R3-14 (the same statement), built once.
- `zeroFree_of_criticalLine (K)`. For every number field `K`: an entire `g` with `g 1 ≠ 0`, `g = (s − 1) ζ_K` on `Re s > 1`
  and no zero with `Re s > ½`. It is OpenAI's `g` with `RH.DedekindLine.ne_zero_of_one_le_re`. This is the conclusion of the
  von Koch door without its input `LcmBoundK K`, so the door's content is `LcmBoundK K` itself (the checker's remark on
  R1-19).

### `RH.FieldLines.Strips` (zero-free strips, de Bruijn–Newman, Hawking–Page)

- `vkWidth_three_lt : RH.BlowupReader.VK.vkWidth 3 < 1 / 2`. Proved with `log 3 > 41/40` (`log 2` from
  `Real.log_two_gt_d9`, `log (3/2) ≥ 1/3`), `log log 3 > 1/41`, `(log log 3)^{1/3} > 1/10` and `(log 3)^{2/3} ≥ 1`, so the
  denominator exceeds 2. The value is about 0.036.
- `vkRegion : RH.BlowupReader.VK.VKRegion`. Ford's explicit Vinogradov–Korobov region, from the leaf and
  `vkWidth_anti`. Discharges the reader's cited input.
- `zeroFreeBand (T)`. `RH.BlowupReader.VK.zeroFreeBand_of_VK` with `vkRegion` supplied.
- `oaiZeroFree_xiReflect : RH.Plans.Hammer.XiReflect.OAIZeroFree` and `oaiZeroFree_wire : OAIZeroFree` (the root copy in
  `Definitions/Def_RH_LineCount_Wire.lean`). `ζ ≠ 0` for `Re s > 41999/48000`, the stand-in for OpenAI's unported
  seven-eighths theorem, from the leaf. They are the inputs of `collapseRung_eight_of_OAI`, `rungs_definite_of_OAI`,
  `re_logDeriv_xi_nonneg_of_OAI` and `zeroFree_of_OAI` in both copies.
- `collapseRung_two_xiReflect : RH.Plans.Hammer.XiReflect.CollapseRung 2` and `collapseRung_two_wire : CollapseRung 2`. Every
  zero of `ξ` has `Re ≤ ½`, from the leaf and `RH.Thesis.Xi.xi_zero_iff`. This is the bottom of the collapse ladder (the
  checker's missed note 2), the input of `riemannHypothesis_of_collapseRung_two` and of `collapseRung_consequences` at `D = 2`.
- `collapseRung_eight_xiReflect` and `collapseRung_eight_wire`. `CollapseRung 8` in both copies, from
  `collapseRung_eight_of_OAI` with the strip supplied.
- `foldStepAt_four : RH.FoldStepChase.FoldStepAt 4`. `foldStepAt_four_of_sevenEighths_vendored` with the `7/8` strip from the
  leaf. As the checker noted, `FoldStepAt 4` is word for word `RH.FoldOrbits.FoldStep` at `D = 4`, so
  `RH.RootFill.FoldOrbits.foldStep` already proves the same proposition under the other constant.
- `realRooted (t) (ht : 0 ≤ t) : RH.Thesis.Polya.RealRooted t`. De Bruijn's `H_t` has only real zeros for every `t ≥ 0`:
  `RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_zero_free` at `θ = ½` with the leaf. Before it the tree had
  `t ≥ 1/8` unconditionally (`RH.Plans.FillDeBruijn.realRooted_of_eighth`, de Bruijn's bound), `t ≥ 9/128` under
  hypotheses, and `t = 0` from RH (`realRooted_zero_iff_rh`), but no statement for every `t ≥ 0`.
- `lambda_eq_zero : DeBruijnNewman.Lambda = 0`. The Prove2me platform's de Bruijn–Newman constant is `0`:
  `RH.Plans.FillM13.lambdaT_eq_zero_of_rh` with RH, rewritten by `lambdaT_eq : LambdaT = Λ / 4`. Joins the thesis normalisation
  and the platform's constant (whose `Λ ≥ 0` is the platform's Rodgers–Tao theorem, used inside `lambdaT_eq_zero_of_rh`).
- `hasOnlyRealZeros_zero : DeBruijnNewman.HasOnlyRealZeros 0`. The platform's `H 0` has only real zeros:
  `realRooted_zero_iff_rh` with RH, carried by `realRooted_iff_hasOnlyRealZeros`.
- `duality_breaks_definiteness`. Not every rung `2 < D < 4` is definite exactly when its dual `RH.HawkingPage.dualRung D` is:
  `RH.HawkingPage.duality_preserving_refutes_rh` with RH. The hypothesis of the record's one theorem concluding `¬ RH` is
  false.

## What was not built, and why

- X1-10's `zeta_ne_zero` is the leaf `RH.zeta_ne_zero_of_half_lt_re` (and `RH.Hub.Leaf`); not restated.
- X1-10's `gaussLFun_ne_zero_half` is the same statement as `RH.FieldLines.Gaussian.gauss_ne_zero` (`gaussLFun` is
  `ζ · L(chiC)` by definition), and X1-10's `leta0_ne_zero` is R1-02's. Each was built once.
- R1-01's separate `d2_lines` (from `d2_lines_of_grh`) is the statement `D2Lines`, built as `d2Lines`.
- R3-01's `generalized_riemann_hypothesis_openai` (typed by `type_of% @RH.generalized_riemann_hypothesis`) has the same
  statement as the tree's `RH.BilliardBound.generalizedRH_openai` (`Vendor/Whole/Dec22/HartnollAdelic/DirichletHecke.lean`);
  not restated.
- The checker's missed note that `FC.Green93.ZeroOneRootFieldsRH` has no proof in the tree is wrong. `RH.ERHBridge.green93 :
  FC.Green93.ZeroOneRootFieldsRH` is at `Vendor/Whole/Dec14/ERHBridge/ERHBridge.lean:287`, as `green93_of_fc fc_all`
  (commit a032f77dc, 2026-12-14). Searched: `grep -rn "green93\|ZeroOneRootFieldsRH"` over the `.lean` files. Not restated.
- R3-05's `haveI := isCyclotomicExtension_four` was not needed; `fc_gaussian_grhCompact` goes through `fc_of_cm` and
  `cm_gaussian_grhCompact` instead of `eqOn_compl_one` directly.
- Edits the brief proposes outside this unit's folders were not made, because this unit edits no other file:
  - `intake/raw/plans_2026-12-23/erh_fill/NOTES.md:53` lists `RH.NFVonKoch.OpenAICriticalLine` under "no proof in the tree"
    because "it adds g 1 ≠ 0". OpenAI's `CriticalLine` has `g 1 ≠ 0` too (`openAICriticalLine_iff` is `Iff.rfl`), and
    `RH.FieldLines.Forms.openAICriticalLine` proves it.
  - Line 54 of the same file lists `RH.ERHBridge.CM.DedekindZetaZerosOnLine K` there. `RH.DedekindLine.cm_form_all` proves it
    for every `K`, and `RH.FieldLines.Gaussian.cm_gaussian_grhCompact` proves it for ℚ(i) from grh-compact.
  - `RH.ErhFill.roots` and `RH.RootFill`'s roots match binder types by constant name (`t == mkConst P`), so defeq copies
    such as `OpenAICriticalLine`, `RH.OpenAIERH.DirichletCriticalLine` and grh-compact's four propositions are not filled
    there. Adding those constants to the roots lists would fill any door stated on them.
- The other checker notes (R1-06, R1-07 to R1-11, R1-16, R1-18, the Hecke exports of R3-10, R3-11, R3-15, R3-18) belong to
  other units' topics and were not built here.

## Memory and time

- Imports probe (`scratch/Imports.lean`, the union of all four files' imports): peak 7699 MB, 25 s.
- `lake env lean` on each file: GaussianLines 7752 MB, 11 s; EisensteinGoldenLines 7850 MB, 10 s; GrhForms 7491 MB, 10 s;
  StripFills 6834 MB, 5 s.
- `lake build` of each module (every dependency was already built; only the four targets were out of date):
  GaussianLines 8353 MB, 12 s (target 9.3 s); EisensteinGoldenLines 8480 MB, 6 s, and after a docstring edit 8412 MB, 11 s
  (target 7.9 s); GrhForms 7895 MB, 6 s (target 3.9 s); StripFills 7217 MB, 8 s (target 5.3 s).
- `Axioms.lean`: 7647 MB, 5 s. The highest peak was 8480 MB.

## How to check

`sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900 lake env lean intake/raw/plans_2026-12-24/rh_field_lines/Axioms.lean`
(that is, `lake env lean intake/raw/plans_2026-12-24/rh_field_lines/Axioms.lean` under the memory wrapper). It prints 52 lines,
each `[propext, Classical.choice, Quot.sound]`, saved in `axioms.out`.
