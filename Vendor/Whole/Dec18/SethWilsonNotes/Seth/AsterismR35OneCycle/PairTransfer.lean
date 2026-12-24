import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- A bound on the Haar integral over the marked link can itself depend
on the frozen exterior. The remaining expectation uses the same Wilson law. -/
theorem wilson_link_exterior_le (hL : 2 ≤ L) (hβ : 0 ≤ β)
    (x : LatticeSite L) (ρ : Fin 4) {F B : LatticeConfig 2 L → ℝ}
    (hF : Continuous F) (hn : ∀ U, 0 ≤ F U) (hB : Continuous B)
    (he : ∀ U g, B (linkUpdate U x ρ g) = B U)
    (hh : ∀ U, (∫ g, F (linkUpdate U x ρ g) ∂(sunHaar 2)) ≤ B U) :
    wilsonExpectation 2 L β F ≤
      Real.exp (6 * β) / Zβ (6 * β) * wilsonExpectation 2 L β B := by
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  let A := Real.exp (6 * β) / Zβ (6 * β)
  have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (Zβ_pos _).le
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi : Integrable (fun U => F U * w U) (latticeHaar 2 L) :=
    integrable_config_of_continuous (hF.mul hw)
  have hj : Integrable (fun U => A * (B U * w U)) (latticeHaar 2 L) :=
    (integrable_config_of_continuous (hB.mul hw)).const_mul A
  unfold wilsonExpectation
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (wilsonPartitionFunction_pos 2 L β).le
  change (∫ U, F U * w U ∂(latticeHaar 2 L)) ≤ A * ∫ U, B U * w U ∂(latticeHaar 2 L)
  rw [← sub_nonpos, ← integral_const_mul, ← integral_sub hi hj,
    integral_linkUpdate (fun U => F U * w U - A * (B U * w U)) (hi.sub hj) x ρ]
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
  change (∫ g, F (u g) * w (u g) - A * (B (u g) * w (u g)) ∂(sunHaar 2)) ≤ 0
  have he' (g : SUN 2) : B (u g) = B U := he U g
  simp_rw [he', ← mul_assoc]
  erw [integral_sub (integrable_sunHaar (hf.mul hv))
    ((integrable_sunHaar hv).const_mul _), integral_const_mul, sub_nonpos]
  calc
    _ ≤ ∫ g, F (u g) * (A * M) ∂(sunHaar 2) :=
      integral_mono (integrable_sunHaar (hf.mul hv)) ((integrable_sunHaar hf).mul_const _)
        (fun g => mul_le_mul_of_nonneg_left (wilson_link_density_le hL hβ U x ρ g) (hn _))
    _ ≤ B U * (A * M) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hh U) (mul_nonneg hA hM)
    _ = A * B U * M := by ring

/-- Local Minkowski bound before centering. -/
theorem wilson_density_moment {p : ℝ} (hβ : 0 < β) (hp : p = 3 ∨ p = 4) :
    (∫ g, (plaqWeight β g / Zβ β) ^ p ∂(sunHaar 2)) ≤ (1 + wilsonLp1c β p) ^ p := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp0 := zero_lt_one.trans_le hp1
  let d := fun g => plaqWeight β g / Zβ β
  let f := fun g => |d g - 1|
  have hn (g : SUN 2) : 0 ≤ d g := div_nonneg (plaqWeight_pos β g).le (Zβ_pos β).le
  have hm : Continuous d := (continuous_plaqWeight β).div_const _
  obtain ⟨hi, ha⟩ := wilson_plaquette_lp1c hβ hp
  obtain ⟨ij, hj⟩ := moment_add_le (a := fun _ => 1) (b := f) hp1
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const _) hi
  have hc : moment (sunHaar 2) p (fun _ => 1) = 1 := by
    rw [moment, integral_const, probReal_univ, one_smul, Real.one_rpow, Real.one_rpow]
  have hd : ∀ᵐ g ∂sunHaar 2, d g ≤ 1 + f g :=
    ae_of_all _ fun g => by unfold f; linarith only [le_abs_self (d g - 1)]
  have he := (moment_mono hp0 (ae_of_all _ hn) hm.aestronglyMeasurable hd ij).2
  exact link_moment_pow_le hp0 hn (he.trans (hj.trans (add_le_add hc.le ha)))

end R35
