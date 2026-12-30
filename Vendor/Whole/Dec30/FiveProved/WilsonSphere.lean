import Vendor.Whole.Dec25.VortexJoins.RoundThree
import Vendor.Whole.Dec29.PatchWide.Gap

/-!
# The Ricci flow of SU(2) = S³ carries the coupling into the proved gap, in a window of flow time 11/100

Tom, 2026-12-30: "where not using hodge, beal, bsd, or naviar stokes, poincelari enough in the proof's", "they are all proved
we're not using them enough", then "all of them", "if we don't have the full port just name and cite from the proof and see if it
solves".

**Found first.** Tom's ym_gap proves that one block step toward the coarser lattice is the Ricci flow of the gauge group's
bi-invariant metric, for the leading term of the running coupling: `YangMills.RicciFlow.hatBeta_coarse`
(`.lake/ym_gap/YMGap/RicciFlow.lean`: `hatBeta m = flow (hatBeta (m+1)) (ricci G) (flowTime (log block m))`, `flow β₀ ρ t = β₀ − 2ρt`,
`ricci G = casimir/4`), with `flow_extinction` and `accumulated_tendsto`. Its definitions are those of OpenAI's submission
(`YM.Spec.Closed`, `YM.Shoot.Race`, `YM.RG.History`), which the tree's port (`Ports/OpenaiYm`, 43 modules) does not hold, so it is
cited here and not compiled. On the tree's side: the unit three-sphere is Einstein with `Ric = 2g` and flows as `(1 − 4t)` times
itself (`RH.VortexJoins.isEinstein_roundThree`, `roundThree_ricciFlow`); rescalings of an Einstein metric solve the flow exactly when
the factor moves at `−2λ` (`RH.VortexJoins.isRicciFlow_smul_iff`); and the 4D SU(2) lattice theory has a volume-uniform gap for
`0 ≤ β ≤ 11/25` (`RH.PatchWide.uniformGap_wide`).

**The coupling as the size of the group.** Near the identity the Wilson weight of one plaquette at coupling `β` is
`exp(−β(1 − ½ tr U)) ≈ exp(−½ β θ²)` with `θ` the distance from `1` on the unit three-sphere, the Gaussian of the metric
`β · roundThree`. This dictionary is a reading, not a theorem here; with it the statements below are about the coupling.

* **`coupling_ricciFlow_iff`**: `c(t) · roundThree` solves the Ricci flow exactly when `c' = −4`.
* `flowCoupling β₀ t = β₀ − 4t`, **`flowCoupling_ricciFlow`**, `flowCoupling_extinct`: the flow from `β₀` ends at `t = β₀/4`.
* **`flow_gap`**: at every flow time in `[(β₀ − 11/25)/4, β₀/4]` the SU(2) theory at the flowed coupling has a uniform gap.
* `gap_window_length`: that window has length `11/100`, whatever `β₀`.
* **`ricci_flow_reaches_gap`**: the five together.

**The same rate in the tree's block step.** `RH.CurvatureBite.peak_step_sharp` (`Vendor/Whole/Dec28/CurvatureBite/SharpStep.lean`):
a Migdal–Kadanoff step sends the curvature `K` of `−log ω` (`Peak K ω`: `ω(gk) ω(gk⁻¹) ≥ e^{−K θ²} ω(g)²`, the convention of the
Gaussian of `K · roundThree` above) to `K − K/(4(K + 2))`, a quarter of a unit at weak coupling, and `steps_sharp` counts at most
`4β + 8 log β + 36` steps from `β` into the gap region. The flow here takes `β` to `0` in flow time `β/4` at rate `4`, so one quarter
is flow time `1/16` and the `4β` steps are the flow's whole life. CurvatureBite's docstring computes by hand that the quarter is the
heat kernel's bite on the three-sphere, that is, its curvature (`light_stays`: on a flat line nothing is bitten). A reading: the
identification of one step with flow time `1/16` is not a theorem here.

**Does it solve the gap at weak coupling? No.** The flow carries the coupling into the gap region in finite time, as
`blockSteps` counts the block steps before the entry (`RH.WeakCoupling.OneStepAbove`). What is open is the way back: that the gap at
the end of the flow gives the gap at `β₀`, one doubling at a time (`OneStepAbove`, `RH.WeakCoupling.blockRateAbove_of_oneStep`).

**What it teaches.** On the group the flow is a homothety (`isRicciFlow_smul_iff`), and Perelman's entropy and reduced volume are
scale-invariant, so along this flow they are constant: the Ricci flow of the gauge group carries no information beyond the coupling.
What has to be controlled is the flow of the measure on the space of fields, where the curvature of the group enters with the
Hessian of the action (Bakry–Émery); a positive lower bound on the sum is a Poincaré inequality for that measure, which is a spectral
gap. ym_gap's own note in `RicciFlow.lean` says the same: the Hessian term "is not bounded here, so no Poincaré inequality and no
gap follow". That is where Poincaré enters the gap. At strong coupling Shen, Zhu and Zhu carry it out, with the Ricci curvature of
the group beating the Hessian of the action for `β < N²/48` (`PoincareGap.lean`, `RH.FiveProved.ShenZhuZhu`); at weak coupling the
Hessian wins and it is open.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open RH.GravityLaw RH.VortexJoins RH.TransferOperator

/-- The unit round metric of the three-sphere is not the zero field. -/
theorem roundThree_ne : ∃ p ∈ (Set.univ : Set (Coord 3)), ∃ k j : Fin 3, roundThree p k j ≠ 0 :=
  ⟨0, Set.mem_univ _, 0, 0, ((posDef_roundThree 0).diag_pos (i := 0)).ne'⟩

/-- **The Ricci flow of SU(2) = S³ moves the size of the group at rate 4**: `c(t) · roundThree` solves `∂_t g = −2 Ric(g)` exactly
when `c' = −4`. -/
theorem coupling_ricciFlow_iff {c : ℝ → ℝ} {I : Set ℝ} (hc : ∀ t ∈ I, c t ≠ 0) :
    IsRicciFlow (fun t => c t • roundThree) I Set.univ ↔ ∀ t ∈ I, HasDerivAt c (-4) t := by
  rw [isRicciFlow_smul_iff isEinstein_roundThree roundThree_ne hc]
  norm_num

/-- The coupling at flow time `t`, from `β₀`: `β₀ − 4t`. -/
def flowCoupling (β₀ t : ℝ) : ℝ := β₀ - 4 * t

theorem hasDerivAt_flowCoupling (β₀ t : ℝ) : HasDerivAt (flowCoupling β₀) (-4) t :=
  (((hasDerivAt_id' t).const_mul 4).const_sub β₀).congr_deriv (by ring)

/-- **The flowed coupling solves the Ricci flow of the group**, at every time before extinction. -/
theorem flowCoupling_ricciFlow (β₀ : ℝ) :
    IsRicciFlow (fun t => flowCoupling β₀ t • roundThree) {t | flowCoupling β₀ t ≠ 0} Set.univ :=
  (coupling_ricciFlow_iff fun _ ht => ht).2 fun t _ => hasDerivAt_flowCoupling β₀ t

theorem flowCoupling_zero (β₀ : ℝ) : flowCoupling β₀ 0 = β₀ := by
  unfold flowCoupling; ring

/-- **Extinction at `β₀/4`.** -/
theorem flowCoupling_extinct (β₀ : ℝ) : flowCoupling β₀ (β₀ / 4) = 0 := by
  unfold flowCoupling; ring

/-- **The flow enters the proved gap region and stays in it until extinction.** -/
theorem flow_gap {β₀ t : ℝ} (h1 : (β₀ - 11 / 25) / 4 ≤ t) (h2 : t ≤ β₀ / 4) : UniformGap 2 (flowCoupling β₀ t) :=
  RH.PatchWide.uniformGap_wide (by unfold flowCoupling; linarith) (by unfold flowCoupling; linarith)

/-- The window of flow time in which the gap is proved has length `11/100`, whatever the start. -/
theorem gap_window_length (β₀ : ℝ) : β₀ / 4 - (β₀ - 11 / 25) / 4 = 11 / 100 := by ring

/-- **The Ricci flow of SU(2) = S³ carries every coupling into the proved gap**: it solves the flow, starts at `β₀`, ends at
`β₀/4`, and in the last `11/100` of its flow time the 4D SU(2) theory at the flowed coupling has a volume-uniform gap. -/
theorem ricci_flow_reaches_gap (β₀ : ℝ) :
    IsRicciFlow (fun t => flowCoupling β₀ t • roundThree) {t | flowCoupling β₀ t ≠ 0} Set.univ ∧
      flowCoupling β₀ 0 = β₀ ∧ flowCoupling β₀ (β₀ / 4) = 0 ∧
      (∀ t, (β₀ - 11 / 25) / 4 ≤ t → t ≤ β₀ / 4 → UniformGap 2 (flowCoupling β₀ t)) ∧
      β₀ / 4 - (β₀ - 11 / 25) / 4 = 11 / 100 :=
  ⟨flowCoupling_ricciFlow β₀, flowCoupling_zero β₀, flowCoupling_extinct β₀, fun _ h1 h2 => flow_gap h1 h2,
    gap_window_length β₀⟩

end RH.FiveProved

end
