import Vendor.Whole.Dec28.CurvatureBite.Bite

/-!
# Light has no bite: on a flat line the coupling stays where it is

Light's angle lies on a line, where any two turns commute. The weight `e^{-K x²/2}` is the one with `Peak K` and nothing to spare.

* `flat_glue`: a gluing sends `K` to exactly `K/2`.
* **`light_stays`**: the same Migdal–Kadanoff step (fourth power, then two gluings) gives back the coupling `K`, exactly, at every `K > 0`. For SU(2) it takes at least `min K 1/160` (`peak_step`).
* **`bite_or_not`**: the two side by side.

The line is light with its angle not wound round a circle; on the circle there is a loss, of the size `e^{-c K}`, from the winding.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureBite

open Real MeasureTheory StatementsV3 RH.HurwitzGauge RH.WeakCoupling

/-- The weight of a flat plaquette. -/
def flatW (K x : ℝ) : ℝ := exp (-(K * x ^ 2 / 2))

/-- Two flat weights glued along their link. -/
def flatGlue (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ g : ℝ, f g * f (x - g)

/-- **On the line a gluing halves the coupling, exactly.** -/
theorem flat_glue {K : ℝ} (C x : ℝ) : flatGlue (fun y => C * flatW K y) x = C ^ 2 * √(π / K) * flatW (K / 2) x := by
  have e : ∀ g : ℝ, C * flatW K g * (C * flatW K (x - g)) = C ^ 2 * flatW (K / 2) x * exp (-K * (g - x / 2) ^ 2) := fun g => by
    unfold flatW
    rw [show C * exp (-(K * g ^ 2 / 2)) * (C * exp (-(K * (x - g) ^ 2 / 2))) = C ^ 2 * (exp (-(K * g ^ 2 / 2)) * exp (-(K * (x - g) ^ 2 / 2))) by ring, mul_assoc, ← exp_add, ← exp_add]
    congr 2; ring
  unfold flatGlue
  simp only [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun g => exp (-K * g ^ 2)), integral_gaussian]
  ring

/-- **Light's coupling does not move**: fourth power, two gluings, and the weight is the same up to a constant. -/
theorem light_stays {K : ℝ} (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ x, flatGlue (flatGlue fun y => flatW K y ^ 4) x = C * flatW K x := by
  have h4 : (fun y => flatW K y ^ 4) = fun y => 1 * flatW (4 * K) y := by
    funext y; unfold flatW; rw [← exp_nat_mul, one_mul]; congr 1; push_cast; ring
  have h1 : flatGlue (fun y => flatW K y ^ 4) = fun x => √(π / (4 * K)) * flatW (2 * K) x := by
    funext x; rw [h4, flat_glue]; rw [show 4 * K / 2 = 2 * K by ring]; ring
  refine ⟨√(π / (4 * K)) ^ 2 * √(π / (2 * K)), by have := pi_pos; positivity, fun x => ?_⟩
  rw [h1, flat_glue, show 2 * K / 2 = K by ring]

/-- **The bite is the curvature's**: the same step leaves light's coupling where it is, and takes at least `min K 1/160` from SU(2)'s. -/
theorem bite_or_not {K : ℝ} (hK : 0 < K) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, flatGlue (flatGlue fun y => flatW K y ^ 4) x = C * flatW K x) ∧ ∀ ω : PlaqWeight 2, Peak K ω → Peak (K - min K 1 / 160) (mkStep ω) :=
  ⟨light_stays hK, fun _ h => peak_step hK.le h⟩

end RH.CurvatureBite

end
