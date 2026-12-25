import Vendor.Whole.Dec24.PenroseProcess.WilsonStiffness

/-!
# Bounds on the stiffness of the sheet, on the lattice

Tom, 2026-12-24: "now bound the stiffness of the sheet". `WilsonStiffness.lean` bounds the Wilson loops of the lattice of OpenAI's
statement by the stiffness of the time sheet's pair, `pairStiff (cellX) (cellY)`, for a centre element of order two. Here that
stiffness is bounded with what the build has.

* `stiffness_eq_flux`: the stiffness is the mean of the electric flux of one unit through the sheet,
  `pairStiff = Re ⟨F¹⟩` (the two fluxes add to one, `YangMills.KanazawaTheorem2.sum_electricObs`).
* **`sheet_stiffness_nonneg`**: `0 ≤ pairStiff`, at every `β`, on every torus of even side, from the reflection positivity of
  the fluxes (`YangMills.KanazawaTheorem2.re_integral_electric_nonneg`).
* **`sheet_pair_is_hole`**: so the inner level of the sheet's pair is nonnegative and at most the outer: the pair is a hole.
  `StiffnessAreaLaw.lean` and ym_gap's `StiffnessPair` left this open for a general cell; for the time sheet it holds.
* **`wilson_le_mined'`**: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − irrShare)^{RT/n²}` with no hypothesis on the pair.
* `stiffness_lt_half`: every cell under every twist has `pairStiff < ½`.
* `stiffness_le_start`: for `β ≥ 0`, `pairStiff ≤ (1 − e^{−β · fieldEnergy τ})/2 ≤ β · fieldEnergy τ / 2`.
* `wilson_le_start`: the Wilson loops with that base, with no input.

What is not here: a bound that falls with the cross-section, `pairStiff ≤ K e^{−ρ n²}`. In two dimensions it is
`TorusSheet.lean`. On this lattice it is ym_gap's `VortexDecay.VortexArea`, which is open.

On the proof path: the sheet's pair is a hole at every coupling, so the base of the Wilson bound is always a share that can be
mined; what an area law asks is that this share be exponentially small in the area of the plane.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open MeasureTheory
open YangMills YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.PinnedStiffness YangMills.StiffnessPair YangMills.TwistRatio
  YangMills.SurfaceGravity
open YangMills.ErgoStiffness (pairStiff)

variable {g : GaugeGroup} {l : ℕ+}

/-- **The stiffness is the mean of the electric flux of one unit**: for a scalar centre element `z` with `z² = 1`,
`pairStiff = Re ⟨F¹⟩`. -/
theorem stiffness_eq_flux (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzz : z * z = 1)
    (n : Site l × Directions → ℤ) :
    pairStiff (cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ n p))
        (cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ n p)) =
      (∫ U, electricObs β ω 2 n 1 U ∂wilsonLaw g l β (coreHaar g)).re := by
  have := isProbabilityMeasure_wilsonLaw (l := l) β (coreHaar g)
  have hω := hz.norm_eq_one
  have hi : ∀ m : ZMod 2, Integrable (fun U : Configuration g l => electricObs β ω 2 n m U) (wilsonLaw g l β (coreHaar g)) :=
    fun m => integrable_of_bound (coreHaar g) β (continuous_electricObs β ω 2 n m).measurable (norm_electricObs_le hω β 2 n m)
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∀ U : Configuration g l, electricObs β ω 2 n 0 U + electricObs β ω 2 n 1 U = 1 := fun U => by
    have h := sum_electricObs β ω 2 n U
    rwa [hu, Finset.sum_pair (by decide)] at h
  have h1 : ∫ U, electricObs β ω 2 n 0 U ∂wilsonLaw g l β (coreHaar g) +
      ∫ U, electricObs β ω 2 n 1 U ∂wilsonLaw g l β (coreHaar g) = 1 := by
    rw [← integral_add (hi 0) (hi 1)]
    simp only [hsum, integral_const, probReal_univ, one_smul]
  have h2 := congrArg Complex.re h1
  rw [Complex.add_re, Complex.one_re] at h2
  rw [← deficit_eq_stiffness β hz hzz n]
  linarith

/-- **The stiffness of the time sheet is nonnegative**, at every `β`, on every torus of even side. -/
theorem sheet_stiffness_nonneg {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (hzz : z * z = 1) (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) :
    0 ≤ pairStiff (cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p))
      (cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p)) := by
  have hL0 : 0 < L := by have := l.pos; omega
  have h := re_integral_electric_nonneg hL (coreHaar g) β hz (pow_q_of_chi hωχ) hi 0 hL0 (1 : ZMod 2)
  rw [stiffness_eq_flux β hz hzz]
  simpa using h

/-- **The pair of the time sheet is a hole**: its inner level is nonnegative and at most the outer one, which is positive. -/
theorem sheet_pair_is_hole {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (hzz : z * z = 1) (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) :
    0 ≤ cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) ∧
      cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) ≤
        cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) := by
  have h := sheet_stiffness_nonneg hL β hz hzz hωχ hi
  have hsum : 0 < cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) +
      cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) := by
    rw [cellX_add_cellY]
    exact cellZ_pos β _ _
  refine ⟨?_, by unfold cellX cellY; exact pairY_le_pairX _ _ _⟩
  unfold pairStiff at h
  rcases div_nonneg_iff.1 h with h1 | h1
  · exact h1.1
  · exact absurd h1.2 (not_le.2 hsum)

/-- **The Wilson loops are bounded by what can be mined from the hole of the sheet**, with no hypothesis on the pair. -/
theorem wilson_le_mined' {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzz : z * z = 1)
    (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val)
    (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        (1 - irrShare
          ((cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) +
            cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p)) / 2)
          (√(cellX β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p) *
            cellY β (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p))))
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) :=
  wilson_le_mined hL β hz hzz hωχ hi p q' R T hR hT hq' (sheet_pair_is_hole hL β hz hzz hωχ hi).1

/-- **Every cell under every twist has stiffness below `½`.** -/
theorem stiffness_lt_half (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) : pairStiff (cellX β ν τ) (cellY β ν τ) < 1 / 2 := by
  have hne : cellX β ν τ + cellY β ν τ ≠ 0 := by
    rw [cellX_add_cellY]
    exact (cellZ_pos β ν _).ne'
  have h1 := one_sub_two_pairStiff hne
  have h2 := cell_velocity_pos β ν τ
  linarith

/-- **The starting bound**: for `β ≥ 0`, `pairStiff ≤ (1 − e^{−β · fieldEnergy τ})/2 ≤ β · fieldEnergy τ / 2`. -/
theorem stiffness_le_start {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) :
    pairStiff (cellX β ν τ) (cellY β ν τ) ≤ (1 - Real.exp (-(β * fieldEnergy τ))) / 2 ∧
      (1 - Real.exp (-(β * fieldEnergy τ))) / 2 ≤ β * fieldEnergy τ / 2 := by
  refine ⟨pairStiff_cell_le hβ ν τ, ?_⟩
  have := Real.add_one_le_exp (-(β * fieldEnergy τ))
  linarith

/-- **The Wilson loops with the starting bound**, with no input: for `β ≥ 0`,
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) ((1 − e^{−β · fieldEnergy})/2)^{RT/n²}`, the field energy being that of the sheet's twist. -/
theorem wilson_le_start {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (hzz : z * z = 1) (hωχ : ω = chi 2 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val)
    (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        ((1 - Real.exp (-(β * fieldEnergy (fun p : Site l × Directions => z ^ sheet i 0 0 p)))) / 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := wilson_le_stiffness hL β hz hzz hωχ hi p q' R T hR hT hq'
  have h0 := sheet_stiffness_nonneg hL β hz hzz hωχ hi
  have h1 := (stiffness_le_start hβ (Measure.pi fun _ : Site l × Axis => coreHaar g) (fun p => z ^ sheet i 0 0 p)).1
  have he : (0 : ℝ) ≤ (R * T : ℝ) / ((l.val : ℝ) * l.val) := by positivity
  have hd : (0 : ℝ) ≤ ((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1 := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 he) hd)

end RH.PenroseProcess
