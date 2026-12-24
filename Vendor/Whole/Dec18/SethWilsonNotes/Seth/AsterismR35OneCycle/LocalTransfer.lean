import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleCollapse

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
open YMCentre.StrongCoupling (fourD_link_boltzmann_collapse linkRestAction)

namespace R35

private theorem exp_cross (a b t : ℝ) (h : a ≤ b) (ht : t ≤ 1) :
    Real.exp a * Real.exp (b * t) ≤ Real.exp b * Real.exp (a * t) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]

/-- Comparison of the maxima of the normalized one-link densities. -/
theorem exp_div_Zβ_mono : Monotone (fun a => Real.exp a / Zβ a) := by
  intro a b hab
  apply (div_le_div_iff₀ (Zβ_pos a) (Zβ_pos b)).mpr
  rw [Zβ, Zβ, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono (integrable_sunHaar (continuous_plaqWeight b) |>.const_mul _)
    (integrable_sunHaar (continuous_plaqWeight a) |>.const_mul _)
    (fun g => exp_cross a b (halfReTr g) hab ((le_abs_self _).trans (abs_halfReTr_le g)))

variable {L : ℕ} [NeZero L] {β B : ℝ}

/-- Exact single-link weight compared to its integral over that same link.
The constant uses only the six incident plaquettes, uniformly in the exterior. -/
theorem wilson_link_density_le (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN 2) :
    Real.exp (-wilsonAction 2 L β (linkUpdate U x ρ g)) ≤
      Real.exp (6 * β) / Zβ (6 * β) *
        ∫ v, Real.exp (-wilsonAction 2 L β (linkUpdate U x ρ v)) ∂(sunHaar 2) := by
  obtain ⟨r, V, hr, hr6, _, _, he⟩ := fourD_link_boltzmann_collapse hL β U x ρ
  let c := Real.exp (-linkRestAction L β U x ρ - 6 * β)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hmax : plaqWeight (β * r) (g * V) ≤ Real.exp (β * r) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hβ hr)
      ((le_abs_self _).trans (abs_halfReTr_le (g * V))))
  have hr' : β * r ≤ 6 * β := by rw [mul_comm β]; exact mul_le_mul_of_nonneg_right hr6 hβ
  unfold YMCentre.StrongCoupling.updateLink at he
  simp_rw [he]
  rw [integral_const_mul, integral_mul_right_eq_self (μ := sunHaar 2) (plaqWeight (β * r))]
  calc
    c * plaqWeight (β * r) (g * V) ≤ c * Real.exp (β * r) := mul_le_mul_of_nonneg_left hmax hc
    _ = Real.exp (β * r) / Zβ (β * r) * (c * Zβ (β * r)) := by
      rw [mul_left_comm, div_mul_cancel₀ _ (Zβ_pos _).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_div_Zβ_mono hr') (mul_nonneg hc (Zβ_pos _).le)

/-- Transfer any continuous nonnegative observable with a uniform Haar bound
after refilling one fixed link. The original Wilson denominator cancels exactly. -/
theorem wilson_link_upper (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (x : LatticeSite L) (ρ : Fin 4) {F : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hB : ∀ U, (∫ g, F (linkUpdate U x ρ g) ∂(sunHaar 2)) ≤ B) :
    wilsonExpectation 2 L β F ≤ Real.exp (6 * β) / Zβ (6 * β) * B := by
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  let A := Real.exp (6 * β) / Zβ (6 * β)
  have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (Zβ_pos _).le
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi : Integrable (fun U => F U * w U) (latticeHaar 2 L) :=
    integrable_config_of_continuous (hF.mul hw)
  have hj := (integrable_config_of_continuous hw).const_mul (A * B)
  apply (div_le_iff₀ (wilsonPartitionFunction_pos 2 L β)).mpr
  change (∫ U, F U * w U ∂(latticeHaar 2 L)) ≤ A * B * ∫ U, w U ∂(latticeHaar 2 L)
  rw [← sub_nonpos, ← integral_const_mul, ← integral_sub hi hj,
    integral_linkUpdate (fun U => F U * w U - A * B * w U) (hi.sub hj) x ρ]
  apply integral_nonpos
  intro U
  let u := linkUpdate U x ρ
  have hu : Continuous u := by
    unfold u linkUpdate
    exact continuous_const.update x (continuous_const.update ρ continuous_id)
  have hf := hF.comp hu
  have hv := hw.comp hu
  let M := ∫ g, w (u g) ∂(sunHaar 2)
  have hM : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  change (∫ g, F (u g) * w (u g) - A * B * w (u g) ∂(sunHaar 2)) ≤ 0
  erw [integral_sub (integrable_sunHaar (hf.mul hv))
    ((integrable_sunHaar hv).const_mul _), integral_const_mul, sub_nonpos]
  calc
    _ ≤ ∫ g, F (u g) * (A * M) ∂(sunHaar 2) :=
      integral_mono (integrable_sunHaar (hf.mul hv)) ((integrable_sunHaar hf).mul_const _)
        (fun g => mul_le_mul_of_nonneg_left (wilson_link_density_le hL hβ U x ρ g) (hn _))
    _ ≤ B * (A * M) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hB U) (mul_nonneg hA hM)
    _ = A * B * M := by ring

end R35
