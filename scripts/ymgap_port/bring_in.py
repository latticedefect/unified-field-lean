#!/usr/bin/env python3
"""Bring ym_gap modules into the build beside `LadderGap` (Tom 2026-12-24: "bring SurfaceGravity ErgoHecke BlockAndCurve
ZeroPair into the build").

Source: `.lake/ym_gap/YMGap/<X>.lean` (latticedefect/ym_gap; the copies under `intake/raw/ym_gap_wick_2026-12-14/YMGap/` are
identical where they exist). Destination: `Vendor/Whole/Nov17/YmGapNewer/<X>.lean`.

What it does to a file, and nothing else:
  * rewrites the import lines to the modules of this repository (IMPORTS below, plus the per-file `extra` imports);
  * replaces the line ranges listed in `cuts` by a `-- PORT:` note. A cut range holds declarations that need ym_gap's or
    OpenAI's Yang-Mills library beyond the modules of `Ports/OpenaiYm` (the stack that was cut from this repository on
    2026-12-24, `intake/raw/plans_2026-12-23/openai_ym_port/NOTES.md`); the note names them. This follows
    `Vendor/Whole/Nov17/YmGapNewer/Level23.lean`, which cut its doors the same way on 2026-11-17;
  * applies the line repairs listed in `repairs` (old text, new text), each new line carrying `-- PORT:`;
  * puts a header in front that says all of this.

Run from the repository root: `python3 scripts/ymgap_port/bring_in.py <X> [<X> ...]`, or with no argument for all of them.
OpenAI's modules are copied by `OPENAI` below into `Ports/OpenaiYm/OpenaiYm/` with only their import lines changed, as the
port's notes prescribe.
"""
import os, re, subprocess, sys

SRC = '.lake/ym_gap/YMGap'
DST = 'Vendor/Whole/Nov17/YmGapNewer'
OPENAI_SRC = '.lake/ym_gap'
OPENAI_DST = 'Ports/OpenaiYm/OpenaiYm'

HERE = 'Vendor.Whole.Nov17.YmGapNewer.'
IMPORTS = {
    'Mathlib': ['Mathlib'],
    'YMGap.SpecialUnitary': ['YmGapWick.SpecialUnitary'],
    'YM.Slice.Mirror': ['OpenaiYm.YM.Slice.Mirror'],
    'YM.Slice.Hamilton': ['OpenaiYm.YM.Slice.Hamilton'],
    'YM.Mink.Boost': ['OpenaiYm.YM.Mink.Boost'],
    'YMGap.WilsonPencil': ['Vendor.Whole.Nov15.YmKreinPencil.WilsonPencil'],
    'YMGap.PlaquetteLetter': ['YmGapWick.PlaquetteLetter'],
    'YMGap.KerrOrbits': ['Definitions.Def_U64_KerrOrbits'],
    'ChallengeSpec': ['OpenaiYm.ChallengeSpec'],
    'PublicWilson': ['OpenaiYm.PublicWilson'],
    'WilsonBridge': [HERE + 'WilsonBridge'],
}
for x in ['WickAngle', 'LadderGap', 'HalfBlock', 'E8Block', 'Level167Curves', 'Ramanujan167a', 'Ramanujan167b', 'Level23',
          'Flip167', 'HorizonFlip', 'SurfaceGravity', 'ErgoHecke', 'ZeroPair', 'BlockAndCurve', 'QuaternionLadder', 'NormTwo',
          'LadderBridge', 'PlaquetteCell', 'ErgoStiffness', 'HoloCoupling', 'WilsonLoop', 'WilsonLaw', 'LinkClasses',
          'TimeReflection', 'HalfEnergy', 'ReflectionSplit', 'ReflectionPositivity', 'Translation', 'CenterSymmetry',
          'TwistedTrace', 'PinnedStiffness', 'TwistRatio', 'StiffnessPair',
          'SliceGaussLaw', 'FluxSectors', 'TomboulisYaffe', 'ReflectionSchwarz', 'WilsonDoubling', 'VortexMerge',
          'VortexChain', 'KanazawaTheorem2', 'KanazawaEndgame',
          'MassGap', 'PhaseUniqueness', 'EnergyGap', 'Boost', 'Reduction', 'LorentzGap', 'EuclideanGap',
          'CornerTwist', 'TwistCalculus', 'TwoAxis', 'CommutatorForm', 'FourthWard', 'CommutatorBound', 'TwoSidedWard', 'MixedWard', 'CurrentMoment']:
    IMPORTS['YMGap.' + x] = [HERE + x]
# The Z/2 gauge field's cochains, counts, cube-link duality and Peierls bound (ym_gap 2026-11-19), for
# `Vendor/Whole/Dec30/FiveProved/CentreFabric` (Tom 2026-12-30: "we have this figured out already if you can find and stich").
for x in ['Z2Animals', 'Z2Poisson', 'Z2Torus', 'Z2Count', 'Z2Vacua', 'Z2Peierls']:
    IMPORTS['YMGap.' + x] = [HERE + x]
IMPORTS['YM.Lattice.Faces'] = ['OpenaiYm.YM.Lattice.Faces']
# ym_gap modules that the tree already has as unit 64's definitions and theorems: used from there, not copied a second time.
import glob
for x in ['TraceDoubling', 'TraceConcentration']:
    IMPORTS['YMGap.' + x] = (['Definitions.Def_U64_' + x]
                             + sorted(f[:-5].replace('/', '.') for f in glob.glob(f'Theorems/Thm_YangMills_{x}_*.lean')))
IMPORTS['YMGap.TraceConcentration'] = IMPORTS['YMGap.TraceDoubling'] + IMPORTS['YMGap.TraceConcentration']

# OpenAI modules to copy into the port (module name in the submission -> same name under `OpenaiYm.`).
OPENAI = ['YM.Space.Configurations', 'YM.Space.Orthogonal', 'YM.Mink.Geometry', 'YM.Mink.Lorentz', 'YM.Mink.Boost']
# Modules whose repair for this pin was made in the full port that was cut on 2026-12-24: taken from that commit as they stood
# there (`-- PORT:` lines inside), not repaired a second time.
REPAIRED = {'YM.Space.Orthogonal': 'b4d18c857'}

# Per file: imports dropped (their declarations are in the cut ranges), extra imports, cuts, repairs.
# A cut is (first line, last line, note); line numbers are those of the source file.
FILES = {
    'HorizonFlip': dict(
        drop=['YMGap.SecondDifference', 'YMGap.HeckeStep'],
        extra=[],
        cuts=[
            (602, 623, "the source's section `Chamber` (`gapAbove_half_iff_horizon`) is cut here: it needs `GapAbove` and "
                       "`YM.OS.Chamber` (ym_gap's `SecondDifference`, which imports OpenAI's whole construction)."),
            (659, 702, "the source's section `ChamberLevels` (`gapAbove_iff_foldHorizon`, `heckeFactor_sq`, "
                       "`gapAbove_of_heckeStep`) is cut here: it needs `GapAbove`, `heckeFactor` and `IsHeckeStep` (ym_gap's "
                       "`SecondDifference` and `HeckeStep`, which import OpenAI's whole construction)."),
        ],
        repairs=[],
    ),
    'SurfaceGravity': dict(
        drop=['YMGap.TimeDefectRoute'],
        extra=[],
        cuts=[
            (628, 687, "the source's part 4, \"To the terminal\" (`SliceVelocity`, `sliceRatio_iff_sliceVelocity`, "
                       "`FamilySurfaceGravity`, `familySliceGapInput_iff_velocity`, `jointExistenceWithGap_of_surfaceGravity`), is "
                       "cut here: it needs ym_gap's `TimeDefectRoute` (`SliceRatio`, `FamilySliceGapInput`), which imports "
                       "OpenAI's whole construction."),
            (705, 706, "the two `#print axioms` lines of the declarations cut above."),
        ],
        repairs=[],
    ),
    'ErgoHecke': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'ZeroPair': dict(
        drop=[],
        extra=[],
        cuts=[
            (760, 840, "the source's part 4, \"To the terminal\" (`ClassTimeInputOnLine`, `classTimeInput_of_onLine`, "
                       "`jointExistenceWithGap_of_classTime_onLine`, `ClassBlockInputOnLine`, `classBlockInput_of_onLine`, "
                       "`jointExistenceWithGap_of_classBlock_onLine`, `ClassTimeInputHeat`, `classTimeInput_of_heat`, "
                       "`jointExistenceWithGap_of_classTime_heat`, `ClassBlockInputHeat`, `classBlockInput_of_heat`, "
                       "`jointExistenceWithGap_of_classBlock_heat`), is cut here: it needs ym_gap's `ClassClock` "
                       "(`ClassTimeInput`, `ClassBlockInput`, `ProjectedInputRef`) and OpenAI's `JointExistenceWithGap`, "
                       "which import OpenAI's whole construction."),
            (855, 856, "the two `#print axioms` lines of declarations cut above."),
            (865, 866, "the two `#print axioms` lines of declarations cut above."),
        ],
        repairs=[],
    ),
    # The four files that the first half of `BlockAndCurve` needs.
    'PlaquetteCell': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'LadderBridge': dict(
        drop=[],
        extra=['Theorems.Thm_YangMills_KerrOrbits_cheb3_cos', 'Theorems.Thm_YangMills_KerrOrbits_prod_param',
               'Theorems.Thm_YangMills_KerrOrbits_sum_param'],
        cuts=[], repairs=[]),
    'NormTwo': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'QuaternionLadder': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'BlockAndCurve': dict(
        drop=['YMGap.CubicRoute'],
        extra=[],
        cuts=[
            (206, 332, "the source's section `Wilson` (`wilsonOdd`, `wilsonLadder`, `tendsto_oddTr`, `wilsonOdd_nonneg`, "
                       "`wilsonOdd_double_le`, `wilson_tick`, `wilsonLadder_eq_ladderOfDefect`, `defect_pos_of_odd`, "
                       "`four_lt_wilsonLadder_iff`, `wilson_pole_double`) is cut here: it needs ym_gap's `CubicRoute` "
                       "(`SliceGaussLaw`, `periodZ`, `Spectrum`), which imports OpenAI's whole construction."),
        ],
        repairs=[],
    ),
    # The stiffness of a pair of levels and its reading as the inner horizon's share of the area (Tom 2026-12-24, on the
    # Penrose process: "we don't have area law?"), for `Vendor/Whole/Dec24/PenroseProcess`.
    'ErgoStiffness': dict(
        drop=['YMGap.PlaquetteLevels'],
        extra=[],
        cuts=[
            (136, 165, "the source's section \"The stiffness is the ergosphere\" (`ergoOut_equator`, `ergoOut_pole`, "
                       "`ergo_thickness`, `pairStiff_eq_ergo`) is cut here: it needs `ergoOut` of ym_gap's `CubeA1gTouch`, "
                       "which is not in this build."),
            (213, 286, "the source's sections \"On `E₈`\" and \"The door\" (`stiffE`, `stiffE_odds`, `stiffE_eq_stiffOf`, "
                       "`stiffE_iterate`, `stiffE_iterate_le`, `A1gStiffRungsAt`, `a1gRungAt_of_stiffRungs`) are cut here: "
                       "they need ym_gap's `E8Touch` and `PlaquetteLevels` (`touchE`, `propagator_iterate`, `A1gRungAt`), "
                       "which import OpenAI's whole construction."),
        ],
        repairs=[
            ("open YangMills.E8Block YangMills.CubeSkeleton YangMills.PlaquetteLevels YangMills.BraidTime\n"
             "open YangMills.GoldenCubeGap\nopen YM YM.Lattice YM.Slice Filter",
             "open Filter -- PORT: the source also opened `YangMills.E8Block`, `CubeSkeleton`, `PlaquetteLevels`, `BraidTime`, "
             "`GoldenCubeGap`, `YM`, `YM.Lattice` and `YM.Slice`, used only in the ranges cut below."),
        ],
    ),
    'HoloCoupling': dict(
        drop=['YMGap.FoldTerminal'],
        extra=[],
        cuts=[
            (94, 275, "the source's parts 2 to 5 (`nodeSpec`, `excited_node`, `p_node_le`; `holoE`, `holoE_eq`, `psi_sq`, "
                      "`holoE_up`, `holoE_up_iterate`; `holoE_nonneg`, `phi_inv_pow_le_one`, `node_closure`, `node_tendsto`; "
                      "`HoloNodeAt`, `defect_tendsto_of_holoNode`, `FamilyTrajectoryHoloNode`, "
                      "`periodDefectConnected_of_trajectoryHoloNode`, `jointExistenceWithGapConnected_of_holoNode_foldCorr`, "
                      "`jointExistenceWithGap_of_holoNode_foldCorr`) are cut here: they need `Spectrum` and `LevelCount` of "
                      "ym_gap's `FoldTerminal` chain, `psi_sq_pos`, `par_iter_pos` and `perp_iter_pos` of ym_gap's "
                      "`PlaquetteLevels`, and OpenAI's `JointExistenceWithGap`, none of which is in this build."),
        ],
        repairs=[
            ("open YM YM.Lattice YangMills.TorusLattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor\n"
             "open YangMills.TrajectoryDoor YangMills.TraceConcentration YangMills.E8Block YangMills.CubeSkeleton",
             "-- PORT: the source opened `YM`, `YM.Lattice`, `YangMills.TorusLattice`, `CompressionDoor`, `ConnectedStart`, "
             "`VitaliDoor`, `TrajectoryDoor`, `TraceConcentration`, `E8Block` and `CubeSkeleton` here, used only in the range cut "
             "below."),
        ],
    ),
    # The lattice's own stiffness line (Tom 2026-12-24: "wire the stiffness to the wilson area law"): the Wilson law and its
    # loops on the public lattice of `OpenaiYm.ChallengeSpec`, the twisted partition functions, the stiffness of a cell and
    # its reading as a pair of levels. Their import cone is these twelve files and three files of `Ports/OpenaiYm`.
    'WilsonLoop': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'WilsonLaw': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'TimeReflection': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'LinkClasses': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'ReflectionPositivity': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'ReflectionSplit': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'HalfEnergy': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'Translation': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'CenterSymmetry': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'TwistedTrace': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'PinnedStiffness': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'TwistRatio': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'StiffnessPair': dict(
        drop=['YMGap.StiffnessDoor'],
        extra=[HERE + 'PinnedStiffness'],
        cuts=[
            (167, 178, "the source's `stiffness_eq_ergo` is cut here: it needs `pairStiff_eq_ergo`, cut from `ErgoStiffness` "
                       "in this build (`ergoOut` of ym_gap's `CubeA1gTouch`)."),
            (203, 218, "the source's `stiffnessBound_iff_pair` is cut here: it needs `StiffnessBound` of ym_gap's "
                       "`StiffnessDoor`, which imports OpenAI's whole construction through `BoxDoor`."),
            (277, 309, "the source's section \"The rungs of `E₈` at the door\" (`neg_two_mul_le_log`, "
                       "`doorStiffE_iterate_le`) is cut here: it needs `stiffE` and `stiffE_iterate_le`, cut from "
                       "`ErgoStiffness` in this build."),
        ],
        repairs=[
            ("open MeasureTheory PinnedStiffness StiffnessDoor ErgoStiffness SurfaceGravity\n"
             "open E8Block CubeSkeleton PlaquetteLevels",
             "open MeasureTheory PinnedStiffness ErgoStiffness SurfaceGravity -- PORT: the source also opened `StiffnessDoor`, "
             "`E8Block`, `CubeSkeleton` and `PlaquetteLevels`, used only in the ranges cut below."),
        ],
    ),
    # The Tomboulis-Yaffe bound on the Wilson loops of the lattice, `KanazawaEndgame.tomboulis_yaffe`, and its import cone.
    'SliceGaussLaw': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'FluxSectors': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'TomboulisYaffe': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'ReflectionSchwarz': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'WilsonBridge': dict(
        src='.lake/ym_gap/WilsonBridge.lean',
        drop=['YM.Extraction.Limits'],
        extra=['OpenaiYm.YM.Wilson.Law', 'OpenaiYm.YM.Gauge.Lie'],
        cuts=[
            (20, 30, "the source's `wilsonFamily` is cut here: it needs OpenAI's `YM.Family` (`YM.Extraction.Limits`, whose import "
                     "cone is 33 modules that are not in `Ports/OpenaiYm`). The chain to `KanazawaEndgame` does not use it."),
            (48, 67, "the source's `moment_eq`, `smear_eq` and `fromWilson` are cut here: they are statements about `wilsonFamily`. "
                     "(With the 33 modules copied in, `smear_eq`'s closing `rfl` did not finish in ten minutes at this pin with "
                     "ym_gap's `maxHeartbeats 0`, and timed out at this library's 200000.)"),
        ],
        repairs=[],
    ),
    'WilsonDoubling': dict(drop=[], extra=[], cuts=[], erw=[277, 344, 412, 511, 557, 700], repairs=[
        ("    simp [Step.rotate, Step.read, Step.used, YM.Signed.mirror, posDir, Ne.symm hj]\n",
         "    simp [Step.rotate, Step.read, Step.used, YM.Signed.mirror, posDir, Ne.symm hj]\n"
         "    rfl -- PORT: at this pin the `simp` leaves `U _ = U _`, as in the branch above.\n"),
    ]),
    'VortexMerge': dict(drop=[], extra=[], cuts=[], repairs=[]),
    'VortexChain': dict(drop=[], extra=[], cuts=[], erw=[162, 180, 251], repairs=[]),
    'KanazawaTheorem2': dict(drop=[], extra=[], cuts=[], erw=[284, 424, 543], repairs=[]),
    'KanazawaEndgame': dict(drop=[], extra=[], cuts=[], erw=[195, 230, 248], repairs=[
        ("  | [], x => ⟨0, by simp [YM.Lattice.travel]⟩\n",
         "  | [], x => ⟨0, by simp [YM.Lattice.travel]; exact (zpow_zero _).symm⟩ -- PORT: at this pin the `simp` leaves "
         "`1 = z ^ 0`.\n"),
        ("        ← hcz m (show g.core.El from U (x, i))]\n      simp only [mul_assoc]\n",
         "        ← hcz m (show g.core.El from U (x, i))]\n      simp only [mul_assoc]\n"
         "      exact congrArg _ (mul_assoc _ _ _) -- PORT: at this pin the `simp only` leaves one reassociation.\n"),
    ]),
    # The count of connected sets (lattice animals), for `Vendor/Whole/Dec25/ToricCode/OddSheets`. It imports Mathlib only.
    'Z2Animals': dict(drop=[], extra=[], cuts=[], repairs=[]),
    # The Z/2 chain under `Z2Peierls` (Tom 2026-12-30: "find and stich").
    'Z2Poisson': dict(date='2026-12-30', drop=[], extra=[], cuts=[], repairs=[]),
    'Z2Torus': dict(date='2026-12-30', drop=[], extra=[], cuts=[], repairs=[
        ("    simp only [true_and, Plane]\n    split_ifs <;> simp\n",
         "    simp only [true_and, Plane]\n"
         "    by_cases h : ∀ c, ¬ InQ c q → x c = t c <;> simp [h] -- PORT: at this pin `split_ifs` splits one side only.\n"),
    ]),
    'Z2Count': dict(date='2026-12-30', drop=[], extra=[], cuts=[], repairs=[]),
    'Z2Vacua': dict(date='2026-12-30', drop=[], extra=[], cuts=[], repairs=[]),
    'Z2Peierls': dict(date='2026-12-30', drop=[], extra=[], cuts=[], repairs=[]),
    # The mass gap on OpenAI's public statement, and its reduction: an energy gap is a mass gap (`lorentzInput_holds`), and
    # decay of the Euclidean correlations of a theory with Euclidean vectors gives it (Tom 2026-12-28: "Port the 13 files").
    'MassGap': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'PhaseUniqueness': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    # `GapSupport` and `EnergyGap`'s use of it stood on OpenAI's support lemma (`YM.Paley.supports`). Tom 2026-12-28: "not the
    # openAI", "my stuff from the Ymgap or anything". The step is proved from Mathlib in `Vendor/Whole/Dec28/OneTorusChain/HalfPlane`.
    'EnergyGap': dict(
        date='2026-12-28',
        drop=['YMGap.GapSupport'],
        extra=['Vendor.Whole.Dec28.OneTorusChain.HalfPlane'],
        cuts=[],
        repairs=[
            ("  ∃ (F : ℂ → ℂ) (C : ℝ), ContinuousOn F YM.Paley.high ∧ DifferentiableOn ℂ F YM.Paley.loft ∧\n"
             "    (∀ z ∈ YM.Paley.high, ‖F z‖ ≤ C * Real.exp (-Δ * z.im)) ∧\n",
             "  -- PORT: the two half-planes written out; the source took them from OpenAI's `YM.Paley`.\n"
             "  ∃ (F : ℂ → ℂ) (C : ℝ), ContinuousOn F {z : ℂ | 0 ≤ z.im} ∧ DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧\n"
             "    (∀ z ∈ {z : ℂ | 0 ≤ z.im}, ‖F z‖ ≤ C * Real.exp (-Δ * z.im)) ∧\n"),
            ("  have hsupp := YM.Paley.supports_above (theory.energyMomentum.diagonal ψ) time Δ continuous_time hc hd hb hH\n"
             "  have hae : ∀ᵐ y ∂theory.energyMomentum.diagonal ψ, Δ ≤ time y :=\n"
             "    Filter.Eventually.mono Measure.support_mem_ae fun _ hy => hsupp hy\n"
             "  have hset : {p : Spacetime | time p < Δ} = {y : Spacetime | ¬ Δ ≤ time y} := by\n"
             "    ext y\n"
             "    simp\n"
             "  rw [hset]\n"
             "  exact ae_iff.mp hae\n",
             "  -- PORT: the source used OpenAI's support lemma here; this is `RH.OneTorusChain.measure_lt_eq_zero`, from Mathlib, with\n"
             "  -- the energy nonnegative by `W0.positiveEnergy`.\n"
             "  have h0 : ∀ᵐ y ∂theory.energyMomentum.diagonal ψ, 0 ≤ time y := by\n"
             "    have hcone := theory.energyMomentum.diagonal_eq_zero measurableSet_forwardCone_compl w0.positiveEnergy ψ\n"
             "    have hmem : ∀ᵐ y ∂theory.energyMomentum.diagonal ψ, y ∈ forwardCone := ae_iff.2 hcone\n"
             "    exact hmem.mono fun y hy => (norm_nonneg _).trans (show ‖spatial y‖ ≤ time y from hy)\n"
             "  exact RH.OneTorusChain.measure_lt_eq_zero continuous_time.measurable h0 hc hd (fun z hz => hb z hz) hH\n"),
        ],
    ),
    'Boost': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'Reduction': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'LorentzGap': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[
        ("    · rw [h2, h4, h6, h7, h8]\n      simp [add_comm]\n",
         "    · rw [h2, h4, h6, h7, h8]\n"
         "      exact add_comm _ _ -- PORT: the source's `simp [add_comm]` runs out of heartbeats at this pin.\n"),
    ]),
    'EuclideanGap': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    # The Ward identities of a twist, up to `current_moment`, the ceiling on its current. Tom 2026-12-28: "make it part of the tree".
    'CornerTwist': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'TwistCalculus': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'TwoAxis': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'CommutatorForm': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'FourthWard': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'CommutatorBound': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'TwoSidedWard': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'MixedWard': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    'CurrentMoment': dict(date='2026-12-28', drop=[], extra=[], cuts=[], repairs=[]),
    # `SU(3)` as a simple gauge group of OpenAI's statement: parts 1 to 3 of the source.
    'SU3Group': dict(
        date='2026-12-28',
        drop=['YMGap.MixCount'],
        extra=[HERE + 'WilsonBridge'],
        cuts=[
            (413, 606, "the source's parts 4 to 6 (the Casimir `casimir₃` and the slope `slope₃`, the Migdal–Kadanoff exponent "
                      "`cStar₃` and its two sides, `jointExistenceWithGapAt₃_of_terminal`) are cut here: they need OpenAI's "
                      "`YM.Gauge.Casimir` and ym_gap's `MixCount`, which imports OpenAI's whole construction."),
        ],
        repairs=[
            ("open YangMills.StiffnessDoor YangMills.MixingExponent YangMills.SpecialUnitary",
             "open YangMills.SpecialUnitary -- PORT: the source also opened `YangMills.StiffnessDoor` and "
             "`YangMills.MixingExponent`, used only in the range cut below."),
        ],
    ),
}


def wrap(prefix, text, width=128):
    words, lines, cur = text.split(), [], prefix
    for w in words:
        if len(cur) + 1 + len(w) > width and cur != prefix:
            lines.append(cur)
            cur = '-- ' + w
        else:
            cur = cur + (' ' if cur and not cur.endswith(' ') else '') + w
    lines.append(cur)
    return lines


def bring(name):
    spec = FILES[name]
    src = spec.get('src', os.path.join(SRC, name + '.lean'))
    lines = open(src).read().split('\n')
    out, imports, dropped = [], [], []
    cut_at = {a: (b, note) for a, b, note in spec['cuts']}
    erw_at = set(spec.get('erw', []))
    srcmap = []
    i, n = 1, len(lines)
    in_imports = True
    while i <= n:
        line = lines[i - 1]
        m = re.match(r'import\s+(\S+)\s*$', line)
        if in_imports and m:
            mod = m.group(1)
            if mod in spec['drop']:
                dropped.append(mod)
            else:
                if mod in IMPORTS:
                    imports += IMPORTS[mod]
                elif mod.startswith('YM.'):
                    imports.append('OpenaiYm.' + mod)
                elif mod.startswith('Mathlib.'):
                    imports.append(mod)
                else:
                    raise SystemExit(f'{name}: no mapping for import {mod}')
            i += 1
            continue
        if in_imports and line.strip() and not m:
            in_imports = False
            for e in spec['extra']:
                if e not in imports:
                    imports.append(e)
            out += ['import ' + x for x in dict.fromkeys(imports)]
            out.append('')
            srcmap = [None] * len(out)
            if spec.get('lakeopts'):
                out += ['-- PORT: the two options of ym_gap\'s lakefile, which this library does not set.',
                        'set_option maxHeartbeats 0', 'set_option maxRecDepth 4096', '']
        if i in erw_at:
            if 'rw [' not in line:
                raise SystemExit(f'{name}: no `rw [` on source line {i}')
            ind = line[:len(line) - len(line.lstrip())]
            out.append(ind + "-- PORT: `erw` for `rw` on the next line: this pin's `rw` does not unfold `YM.Wilson.Config` to "
                       "`Configuration`.")
            srcmap.append(None)
            line = line.replace('rw [', 'erw [', 1)
        if i in cut_at:
            b, note = cut_at[i]
            out += wrap(f"-- PORT (unified-field-lean, {spec.get('date', '2026-12-24')}): ", f'{note} Source lines {i} to {b}.')
            srcmap += [None] * (len(out) - len(srcmap))
            i = b + 1
            continue
        out.append(line)
        srcmap.append(i)
        i += 1
    text = '\n'.join(out)
    for old, new in spec['repairs']:
        if text.count(old) != 1:
            raise SystemExit(f'{name}: repair target occurs {text.count(old)} times: {old[:60]!r}')
        text = text.replace(old, new)
    ncut = sum(b - a + 1 for a, b, _ in spec['cuts'])
    if lines and lines[-1] == '':
        n -= 1
    rel = os.path.relpath(src, '.lake/ym_gap')
    head = wrap('-- PORT: ', f"ym_gap `{rel}` (latticedefect/ym_gap; on disk as `{src}`), brought "
                f"into the build beside `LadderGap` on {spec.get('date', '2026-12-24')} by `scripts/ymgap_port/bring_in.py`. The import lines are "
                f"rewritten to this repository's modules" + (f"; the imports {', '.join('`' + d + '`' for d in dropped)} are "
                f"dropped" if dropped else '') + (f"; {len(spec['cuts'])} ranges ({ncut} of {n} lines) that need ym_gap's or "
                f"OpenAI's Yang-Mills library beyond the modules of `Ports/OpenaiYm` are cut, each marked `-- PORT` where it "
                f"stood" if spec['cuts'] else '') + (f"; {len(spec['repairs'])} lines are repaired for "
                f"this pin, each marked `-- PORT`" if spec['repairs'] else '') + (f"; {len(spec['erw'])} rewrites are `erw` for `rw` "
                f"at this pin, each marked `-- PORT`" if spec.get('erw') else '') + ("; the two options of ym_gap's lakefile are set after "
                f"the imports" if spec.get('lakeopts') else '') + ". Nothing else is changed.")
    os.makedirs(DST, exist_ok=True)
    open(os.path.join(DST, name + '.lean'), 'w').write('\n'.join(head) + '\n' + text)
    if os.environ.get('BRING_MAP'):
        # for the session that is finding the repairs: output line -> source line
        import json
        json.dump([None] * len(head) + srcmap, open(os.environ['BRING_MAP'], 'w'))
    print(f'{name}: {n} source lines, {ncut} cut, {len(spec["repairs"])} repairs -> {DST}/{name}.lean')


def copy_openai():
    for mod in OPENAI:
        src = os.path.join(OPENAI_SRC, *mod.split('.')) + '.lean'
        dst = os.path.join(OPENAI_DST, *mod.split('.')) + '.lean'
        if mod in REPAIRED:
            text = subprocess.run(['git', 'show', f'{REPAIRED[mod]}:{dst}'], capture_output=True, text=True, check=True).stdout
            how = f'restored from {REPAIRED[mod]}'
        else:
            text = open(src).read()
            text = re.sub(r'^((?:public )?import )(YM\.|PublicTheory|PublicWilson|ChallengeSpec)', r'\1OpenaiYm.\2', text, flags=re.M)
            how = 'copied'
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if not os.path.exists(dst) or open(dst).read() != text:
            open(dst, 'w').write(text)
            print(how, mod, '->', dst)


if __name__ == '__main__':
    copy_openai()
    for name in (sys.argv[1:] or list(FILES)):
        bring(name)
