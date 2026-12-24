import Vendor.Whole.Dec24.GravityLaw.TwoDim
namespace RH.GravityLaw.TwoDim
/-- The jumping curve satisfies the second differentiability hypothesis of `geodesic_classification`. -/
theorem stepCurve_second : ∀ k, Differentiable ℝ (deriv fun t => stepCurve t k) := by
  have e : ∀ k, (deriv fun t => stepCurve t k) = fun _ => 0 :=
    Fin.forall_fin_two.2 ⟨funext fun t => (hasDerivAt_const t (0 : ℝ)).deriv, funext deriv_step⟩
  intro k; rw [e k]; exact differentiable_const 0
/-- `billiard_space`'s first disjunct contains the constant curve. -/
theorem const_vertical : ∀ _t : ℝ, (![0, 1] : Coord 2) = toCoord (LadderGap.verticalPoint 0 (0 * _t + 0)) := by
  intro t; rw [vertical_coords]; simp
#print axioms stepCurve_second
end RH.GravityLaw.TwoDim
