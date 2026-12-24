import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGraph

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem chi_corr (k : ℕ) (z : G) :
    (∫ t, chiK k t * chiK k (t * z) ∂H) = chiK k z / ((k : ℝ) + 1) := by
  let f := fun g t : G => chiK k t * chiK k (g * t * g⁻¹ * z)
  have hi (g : G) : (∫ t, f g t ∂H) = ∫ t, chiK k t * chiK k (t * z) ∂H := by
    rw [← integral_conj_invariant (fun t => chiK k t * chiK k (t * z)) g]
    simp only [f, chiK_conj]
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_chiK k).comp continuous_snd).mul ((continuous_chiK k).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
  have h : (∫ t, chiK k t * chiK k (t * z) ∂H) = ∫ t, ∫ g, f g t ∂H ∂H := by
    rw [← swap_H hc]
    simp [hi]
  rw [h]
  have he (t : G) : (∫ g, f g t ∂H) =
      chiK k t * chiK k t * (chiK k z / ((k : ℝ) + 1)) := by
    unfold f
    rw [integral_const_mul, schur_junction_native]
    ring
  simp_rw [he]
  rw [integral_mul_const, char_orthonormal openSU2CharacterStatements, if_pos rfl, one_mul]

/-- The marked character autocorrelation carries one dimension factor. -/
theorem J_eq (β : ℝ) (k : ℕ) (z : G) :
    J β k z = ((k : ℝ) + 1) * cHat β k ^ 2 * chiK k z := by
  have he (t : G) : phi β k t * phi β k (z * t) =
      wilsonMode β k ^ 2 * (chiK k t * chiK k (t * z)) := by
    rw [phi_mul_comm β k z t]
    unfold phi
    ring
  rw [← J_inv, J, inv_inv]
  simp_rw [he]
  rw [integral_const_mul, chi_corr, wilsonMode]
  field_simp

theorem J_mul_comm (β : ℝ) (k : ℕ) (x y : G) :
    J β k (x * y) = J β k (y * x) := by
  rw [J_eq, J_eq, chi_mul_comm]

private theorem D_chi (β : ℝ) (z : G) (k : ℕ) :
    (∫ t, D β t * phi β k (z * t) ∂H) = J β k z := by
  have he (t : G) : D β t * phi β k (z * t) =
      (wilsonMode β k / Zβ β) * (plaqWeight β t * chiK k (t * z)) := by
    rw [phi_mul_comm β k z t]
    unfold D phi
    ring
  simp_rw [he]
  rw [integral_const_mul, step_eigen openSU2CharacterStatements,
    kappa_eq_cHat openSU2CharacterStatements, J_eq, wilsonMode]
  field_simp [(Zβ_pos β).ne']

/-- Each unmarked edge is the untruncated doubled Wilson kernel. -/
theorem K_hasSum {β : ℝ} (hβ : 0 < β) (z : G) :
    HasSum (fun k => J β k z) (K β z) := by
  let f := fun k t => D β t * phi β k (z * t)
  have hi (k : ℕ) : Integrable (f k) H :=
    integrable_sunHaar ((continuous_D β).mul
      ((continuous_phi β k).comp (continuous_const.mul continuous_id)))
  have hs : Summable (fun k : ℕ => ∫ t, ‖f k t‖ ∂H) := by
    apply (summable_nat_add_iff 3).mp
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (wilson_poly_evaluation hβ).1
    let c := ((n : ℝ) + 4) ^ 2 * cHat β (n+3)
    have hc (t : G) : ‖f (n+3) t‖ ≤ D β t * c := by
      have hd : 0 < D β t := div_pos (plaqWeight_pos β t) (Zβ_pos β)
      have hj := cHat_pos hβ (n+3)
      unfold f phi wilsonMode
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd, abs_mul, abs_of_pos (mul_pos (by positivity) hj)]
      apply mul_le_mul_of_nonneg_left _ hd.le
      apply (mul_le_mul_of_nonneg_left (abs_chiK_dimension (n+3) _)
        (mul_pos (by positivity) hj).le).trans
      unfold c
      exact le_of_eq (by push_cast; ring)
    apply (integral_mono (hi (n+3)).norm ((integrable_sunHaar (continuous_D β)).mul_const c) hc).trans
    rw [integral_mul_const, normalized_D, one_mul]
  have he (t : G) : (∑' k, f k t) = D β t * D β (z*t) :=
    ((wilson_normalized_hasSum hβ (z*t)).mul_left (D β t)).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hh (k : ℕ) : (∫ t, f k t ∂H) = J β k z := D_chi β z k
  rw [← K_inv, K, inv_inv]
  simpa only [he, hh] using h

end R35.Triangle
