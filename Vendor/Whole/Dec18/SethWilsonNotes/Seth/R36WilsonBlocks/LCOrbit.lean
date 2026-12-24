import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

local notation "G" => SUN 2
local notation "ν" => sunHaar 2

open YMCentre.Compactified (cartan sun2_ext_col)
open YMCentre.StrongCoupling (quatMat)
open YMCentre.Toy2D (cartan_zero_zero cartan_zero_one cartan_one_zero cartan_one_one)
open Real

def orbitLaw (W : C(G, ℝ)) : C(G, ℝ) :=
  ⟨fun p => ∫ b, W (b*p*b⁻¹) ∂ν, by
    have h : Continuous (Function.uncurry (fun p b : G => W (b*p*b⁻¹))) :=
      W.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ)⟩

theorem orbit_fixed (W : C(G, ℝ)) (r p : G) : orbitLaw W (r*p*r⁻¹) = orbitLaw W p := by
  let F := fun b : G => W (b*p*b⁻¹)
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := ν) F r)
  change (∫ b, W (b*(r*p*r⁻¹)*b⁻¹) ∂ν) = ∫ b, W (b*r*p*(b*r)⁻¹) ∂ν
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  change W (b*(r*p*r⁻¹)*b⁻¹) = W (b*r*p*(b*r)⁻¹)
  congr 1
  group

theorem orbit_integral (W H : C(G, ℝ)) (hh : ∀ b p, H (b*p*b⁻¹) = H p) :
    (∫ p, H p * W p ∂ν) = ∫ p, H p * orbitLaw W p ∂ν := by
  let K := fun p b : G => H p * W (b*p*b⁻¹)
  have hc : Continuous (Function.uncurry K) := (H.continuous.comp continuous_fst).mul
    (W.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv))
  have hi : Integrable (Function.uncurry K) ((sunHaar 2).prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (b : G) : (∫ p, K p b ∂ν) = ∫ p, H p * W p ∂ν := by
    let F := fun p : G => H p * W p
    calc
      _ = ∫ p, F (b*p*b⁻¹) ∂ν := by
        simp only [F, hh, K]
      _ = ∫ p, F (p*b⁻¹) ∂ν :=
        integral_mul_left_eq_self (μ := ν) (fun p => F (p*b⁻¹)) b
      _ = _ := integral_mul_right_eq_self (μ := ν) F b⁻¹
  have hu := integral_integral_swap (f:=K) hi
  simp_rw [he] at hu
  rw [integral_const, probReal_univ, one_smul] at hu
  refine hu.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  exact integral_const_mul _ _

private theorem mirror (t : ℝ) : rot * diagU t * rot⁻¹ = diagU (-t) := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold diagU
  apply sun2_ext_col
  · simp only [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cartan_one_zero, cartan_zero_one]
    simp [rot, quatMat]
  · simp only [coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cartan_one_zero, cartan_one_zero, cartan_one_one, cartan_zero_zero]
    simp [rot, quatMat]

private theorem diag_eq (s t : ℝ) (hc : cos s = cos t) (hs : sin s = sin t) :
    diagU s = diagU t := by
  unfold diagU
  apply sun2_ext_col
  · rw [cartan_zero_zero, cartan_zero_zero, hc, hs]
  · rw [cartan_one_zero, cartan_one_zero]

theorem orbit_radial (W : C(G, ℝ)) (p : G) :
    orbitLaw W p = orbitLaw W (diagU (phase p)) := by
  obtain ⟨b,t,ht⟩ := YMCentre.Toy2D.exists_conj_cartan p
  change p = b * diagU t * b⁻¹ at ht
  have hc : cos (phase p) = cos t := by
    rw [ht, phase_conj, cos_phase]
    exact diagU_cos t
  have hs : sin (phase p)^2 = sin t^2 := by rw [sin_sq, hc, ← sin_sq]
  have h : orbitLaw W p = orbitLaw W (diagU t) := by rw [ht, orbit_fixed]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h₁ | h₁
  · rw [diag_eq _ _ hc h₁, h]
  · have he : diagU (phase p) = diagU (-t) :=
      diag_eq _ _ (by rw [hc, cos_neg]) (by rw [h₁, sin_neg])
    rw [he, ← mirror, orbit_fixed, h]

theorem diag_dist (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ π) (ht : 0 ≤ t) (ht' : t ≤ π) :
    phase (diagU s * (diagU t)⁻¹) = |s-t| := by
  have he : diagU (s-t) = diagU s * (diagU t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← diagU_add, sub_add_cancel]
  rw [← he]
  change arccos (YMCentre.Compactified.halfReTr (diagU (s-t))) = _
  rw [diagU_cos, ← cos_abs, arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)]

/-- A microscopic change of class angle, with the Wilson exterior fixed. -/
theorem orbit_near (W : C(G, ℝ)) (hw : ∀ p, 0 ≤ W p)
    (K : ℝ) (hlog : ∀ p q : G, exp (-(K*phase (p*q⁻¹))) * W p ≤ W q)
    (p q : G) (h : K * |phase p - phase q| ≤ 1/100) :
    99/100 * orbitLaw W p ≤ orbitLaw W q := by
  rw [orbit_radial W p, orbit_radial W q]
  let s := diagU (phase p)
  let t := diagU (phase q)
  have hi (r : G) : Integrable (fun b : G => W (b*r*b⁻¹)) ν :=
    (W.continuous.comp ((continuous_id.mul continuous_const).mul continuous_id.inv)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change 99/100 * (∫ b, W (b*s*b⁻¹) ∂ν) ≤ ∫ b, W (b*t*b⁻¹) ∂ν
  rw [← integral_const_mul]
  refine integral_mono ((hi s).const_mul _) (hi t) ?_
  intro b
  have hd : phase (b*s*b⁻¹ * (b*t*b⁻¹)⁻¹) = |phase p - phase q| := by
    rw [show b*s*b⁻¹ * (b*t*b⁻¹)⁻¹ = b*(s*t⁻¹)*b⁻¹ by group, phase_conj]
    exact diag_dist _ _ (arccos_nonneg _) (arccos_le_pi _) (arccos_nonneg _) (arccos_le_pi _)
  have he := hlog (b*s*b⁻¹) (b*t*b⁻¹)
  rw [hd] at he
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hw _)) he
  linarith only [h, add_one_le_exp (-(K*|phase p-phase q|))]

end R35.Twist
