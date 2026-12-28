import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec26.JitterbugPhase.PrimeTwo

/-!
# The gap of a step is how far the turning cell stands past wide open

Tom, 2026-12-28: "isns't there a bit of error in the video we have like the difference between the magic and wickrotaiton boost dacay opens up the curvature gap"; "why don't we update it based on the lean maybe as well".

**What the tree had**, used by name: the gap `(√q − 1)²` between light and the cheapest turning wave of the step `q` (`LadderGap.gap_eq_rot_sub_wick`), the Wick angle of the step and that it is twice the cell's vertex angle less a right angle (`WickAngle.wickAngle_eq_arctan`), the magic
angle `arctan √2` and the golden `arctan φ` as the steps `2` and `φ²`; the jitterbug as one uniform turn `θ`, `t = tan θ`, whose cell stands wide open at `45°` (`five_stages`), where the mirror of the prime two stands still (`two_turns_phase_back`). The gap had not been read on the cell.

* **`gap_on_cell`**: at the stage `θ` of the cell, with `√q = tan θ`, the gap is `(tan θ − 1)²`. **`closed_iff`**: it is closed exactly at `45°`, the cell wide open.
* **`turn_past_open`**: the Wick angle of the step is twice the angle past `45°`. `share_on_cell`: what a wave keeps of light at each step is at most `sin 2θ`. `share_mirror`: the same at the mirror stage `90° − θ`.
* **`magic_and_golden`**: the magic angle and the golden one are two stages past open, the second further; their gaps are `3 − 2√2` and `1/φ²`. `golden_less_magic`: the two gaps differ by `2√2 − 1 − φ`, the two stretches by `φ² − 2 = 1/φ`.
* **`turn_lt_boost`**: the turn that goes with a boost is always less than the boost, and the shortfall grows (`shortfall_grows`).

**What it says about the question.** The two angles do differ, by `1/φ` in the square of the tangent, and it is exact, no error. The gap does not open between them: it opens from `45°`, and at the magic angle it is open already.

**Triviality check.** Everything is trigonometry of `t = √q`. What is new is the place where the gap closes: it is the stage of the cell that the tree has as the resonance and as the fixed point of the mirror. **What is not here.** The mass gap of the strong force: this is the gap of a Hecke step.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CellGap

open Real Set
open scoped goldenRatio

/-- **The gap on the cell**: at the stage `θ`, `√q = tan θ`, light lies below the cheapest turning wave by `(tan θ − 1)²`. -/
theorem gap_on_cell {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    LadderGap.rotEnergy (tan θ ^ 2) 0 - LadderGap.wickEnergy (tan θ ^ 2) (log (tan θ ^ 2) / 2) = (tan θ - 1) ^ 2 := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  rw [← LadderGap.gap_eq_rot_sub_wick (by positivity), sqrt_sq ht.le]

/-- The stage of the step `q` is `arctan √q`. -/
theorem stage {q : ℝ} (hq : 0 < q) : 0 < arctan √q ∧ arctan √q < π / 2 ∧ tan (arctan √q) ^ 2 = q :=
  ⟨by rw [← arctan_zero]; exact arctan_strictMono (sqrt_pos.2 hq), arctan_lt_pi_div_two _, by rw [tan_arctan, sq_sqrt hq.le]⟩

/-- **The gap is closed exactly when the cell stands wide open**, at `45°`. -/
theorem closed_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : (tan θ - 1) ^ 2 = 0 ↔ θ = π / 4 := by
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor
  · intro h
    have : tan θ = tan (π / 4) := by rw [h, tan_pi_div_four]
    exact injOn_tan ⟨by linarith, h1⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ this
  · rintro rfl; exact tan_pi_div_four

/-- **The Wick angle of a step is twice the angle past open.** -/
theorem turn_past_open {q : ℝ} (hq : 0 < q) : WickAngle.wickAngle q = 2 * (arctan √q - π / 4) := by
  rw [WickAngle.wickAngle_eq_arctan hq]; ring

/-- What a wave keeps of light at each step is at most the sine of twice the stage: all of it only at `45°`. -/
theorem share_on_cell {q : ℝ} (hq : 0 < q) : 2 * √q / (q + 1) = sin (2 * arctan √q) := by
  rw [← WickAngle.cos_wickAngle hq, WickAngle.wickAngle_eq_arctan hq, cos_sub_pi_div_two]

theorem share_mirror (θ : ℝ) : sin (2 * (π / 2 - θ)) = sin (2 * θ) := by
  rw [show 2 * (π / 2 - θ) = π - 2 * θ by ring, sin_pi_sub]

lemma sqrt_two_lt_phi : √2 < φ := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 := goldenRatio_sq
  have h4 := one_lt_goldenRatio
  nlinarith [sqrt_nonneg 2, goldenRatio_pos]

/-- **The magic angle and the golden one are two stages past open, the golden one further**, and their gaps are `3 − 2√2` and `1/φ²`. -/
theorem magic_and_golden :
    (π / 4 < WickAngle.magicAngle ∧ WickAngle.magicAngle < arctan φ) ∧
      (WickAngle.wickAngle 2 = 2 * (WickAngle.magicAngle - π / 4) ∧ WickAngle.wickAngle (φ ^ 2) = 2 * (arctan φ - π / 4)) ∧
        ((√2 - 1) ^ 2 = 3 - 2 * √2 ∧ (φ - 1) ^ 2 = (φ ^ 2)⁻¹) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by rw [lt_sqrt zero_le_one]; norm_num
  have hs := goldenRatio_sq
  refine ⟨⟨?_, arctan_strictMono sqrt_two_lt_phi⟩, ⟨turn_past_open two_pos, ?_⟩, by linear_combination h2, ?_⟩
  · rw [← arctan_one]; exact arctan_strictMono h1
  · rw [WickAngle.wickAngle_goldenSq]; ring
  · refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (φ ^ 2 - φ + 1) * hs

/-- The gap is open at both; the golden one is wider by `2√2 − 1 − φ`, and the stretches differ by `φ² − 2 = 1/φ`. -/
theorem golden_less_magic : 0 < (√2 - 1) ^ 2 ∧ (√2 - 1) ^ 2 < (φ - 1) ^ 2 ∧ (φ - 1) ^ 2 - (√2 - 1) ^ 2 = 2 * √2 - 1 - φ ∧ φ ^ 2 - 2 = 1 / φ := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by rw [lt_sqrt zero_le_one]; norm_num
  have hs := goldenRatio_sq
  refine ⟨by have : 0 < √2 - 1 := by linarith
             positivity, pow_lt_pow_left₀ (by linarith [sqrt_two_lt_phi]) (by linarith) two_ne_zero, by linear_combination hs - h2, ?_⟩
  rw [eq_div_iff goldenRatio_ne_zero]
  linear_combination (φ + 1) * hs

/-! ### The boost and its turn -/

lemma hasDerivAt_gd (u : ℝ) : HasDerivAt WickAngle.gd (1 / cosh u) u := by
  have h := (hasDerivAt_arctan (sinh u)).comp u (hasDerivAt_sinh u)
  refine h.congr_deriv ?_
  have hc := cosh_pos u
  rw [show 1 + sinh u ^ 2 = cosh u ^ 2 by rw [cosh_sq]; ring]
  field_simp

/-- What the turn falls short of its boost by grows with the boost. -/
theorem shortfall_grows : StrictMonoOn (fun u => u - WickAngle.gd u) (Ici 0) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u - WickAngle.gd u) (1 - 1 / cosh u) u := fun u => (hasDerivAt_id u).sub (hasDerivAt_gd u)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ici] at hu
  rw [(hd u).deriv, sub_pos, div_lt_one (cosh_pos u)]
  exact one_lt_cosh.2 (ne_of_gt hu)

/-- **The turn that goes with a boost is less than the boost.** -/
theorem turn_lt_boost {u : ℝ} (hu : 0 < u) : WickAngle.gd u < u := by
  have h := shortfall_grows (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
  simp only [WickAngle.gd_zero, sub_zero] at h
  linarith

open RH.JitterbugPhase in
open scoped Matrix in
/-- The stage where the gap closes is the one where the mirror of the prime two stands still. -/
theorem open_is_fixed : proj (π / 4) = mirrorWᵀ * proj (π / 4) * mirrorW ∧ (tan (π / 4) - 1) ^ 2 = 0 := by
  constructor
  · have h := two_turns_phase_back (π / 4)
    rwa [show π / 2 - π / 4 = π / 4 by ring] at h
  · rw [tan_pi_div_four]; ring

end RH.CellGap

end

#print axioms RH.CellGap.gap_on_cell
#print axioms RH.CellGap.stage
#print axioms RH.CellGap.closed_iff
#print axioms RH.CellGap.turn_past_open
#print axioms RH.CellGap.share_on_cell
#print axioms RH.CellGap.share_mirror
#print axioms RH.CellGap.sqrt_two_lt_phi
#print axioms RH.CellGap.magic_and_golden
#print axioms RH.CellGap.golden_less_magic
#print axioms RH.CellGap.hasDerivAt_gd
#print axioms RH.CellGap.shortfall_grows
#print axioms RH.CellGap.turn_lt_boost
#print axioms RH.CellGap.open_is_fixed
