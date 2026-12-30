import Vendor.Whole.Dec30.WaveSystem.TrackJ1.ConstantTerm
import Vendor.Whole.Dec30.WaveSystem.Plancherel
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Symmetry

/-!
# Wave system, Track J1, module 3: the even smoothing operator maps cusp forms to cusp forms

**Hits used by name** (found-table in module 1, `Decay.lean`).
* Module 2: **`integral_op_eq_zero`** (no constant term in, none out), `ConstantTerm.lean`.
* `Plancherel.lean`: **`cusp`** `= (span Ψ)ᗮ`, **`mem_cusp_iff`** (`f ∈ cusp ↔ ctHalf f = 0` a.e. on `y > 0`).
* `TrackD1/Orthogonal.lean`: `ctHalf`, **`orthogonal_iff_forall`**; `TrackD1/Unfold.lean`: **`integral_tile_pseis_coord`**,
  **`lintegral_strip_le`**, `cpt`, `coe_cpt`; `TrackD1/Pseis.lean`: `pseis`, `pseisH_ae`, `enorm_window`, `measurable_h`.
* `TrackC2/EvenExt.lean`: `EvenF`, `EE`, `measurable_EE`, `even_EE`, `locInt_EE`, `psiE`, `psiE_smooth`, `psiE_even`,
  `psiE_continuous`, **`KopE`**, `KopE_ae`, `EE_KopE`, **`KopE_symm`**.
* `TrackC2/Symmetry.lean`: `Sym`, **`integral_half`** (`∫₀^{½} = ½ ∫₀¹` for symmetric continuous functions), `coe_T_smul`,
  `coe_S_smul`.
* `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean`: `exists_W_SL`, `exists_W_J`; `Operator.lean`: `inner_eq`.
* Mathlib: `UpperHalfPlane.coe_J_smul`, `intervalIntegral.integral_comp_sub_left`, `IntervalIntegrable.comp_sub_left`,
  `intervalIntegral.integral_undef`, `Submodule.starProjection_eq_self_iff`, `Submodule.starProjection_apply_eq_zero_iff`.

## Here

* `cpt_add_one`, `cpt_neg`: `x + 1 + iv = T(x + iv)`, `−x + iv = J(x + iv)`; `EvenF.T`, `EvenF.J`.
* **`ct_full_eq`**: for an even `F` and `v > 0`, `∫₀¹ F(x + iv) dx = 2 ∫₀^{½} F(x + iv) dx` (no integrability assumed: both sides
  vanish together when the slice is not integrable).
* `sym_of_even`: an even function on `ℍ` satisfies C2's `Sym`.
* **`psiE_ct_zero`**: for `f ∈ cusp`, `∫₀^{½} psiE f (x + iy) dx = 0` at **every** height `y > 0`.
* **`KopE_mem_cusp`**: `f ∈ cusp → KopE f ∈ cusp`. **`KopC : cusp →L[ℂ] cusp`**, `KopC_symm`.
* **`KopE_starProjection`**: `KopE` commutes with the orthogonal projection onto `cusp` (a self-adjoint operator that keeps a
  closed subspace keeps its complement).

## What is not here

The tail bound (module 4) and compactness (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip op Phi0 inner_eq exists_W_SL exists_W_J upper)
open RH.WaveSystem.TrackD1 (cpt coe_cpt cpt_im ctHalf pseis pseisH pseisH_ae)
open RH.WaveSystem.TrackC2 (EvenF EE psiE KopE extE)
open scoped ENNReal Topology ComplexConjugate MatrixGroups

/-! ## 1. The two symmetries on a horizontal line -/

theorem cpt_add_one (x : ℝ) {v : ℝ} (hv : 0 < v) : cpt (x + 1) v = ModularGroup.T • cpt x v := by
  apply UpperHalfPlane.ext
  rw [RH.WaveSystem.TrackC2.coe_T_smul, coe_cpt hv, coe_cpt hv]
  push_cast; ring

theorem cpt_neg (x : ℝ) {v : ℝ} (hv : 0 < v) : cpt (-x) v = J • cpt x v := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul, coe_cpt hv, coe_cpt hv]
  apply Complex.ext <;> simp

theorem even_T {F : ℍ → ℂ} (hF : EvenF F) (z : ℍ) : F (ModularGroup.T • z) = F z := by
  obtain ⟨g, -, hg⟩ := exists_W_SL ModularGroup.T
  rw [← hg z, hF g z]

theorem even_S {F : ℍ → ℂ} (hF : EvenF F) (z : ℍ) : F (ModularGroup.S • z) = F z := by
  obtain ⟨g, -, hg⟩ := exists_W_SL ModularGroup.S
  rw [← hg z, hF g z]

theorem even_J {F : ℍ → ℂ} (hF : EvenF F) (z : ℍ) : F (J • z) = F z := by
  obtain ⟨g, -, hg⟩ := exists_W_J
  rw [← hg z, hF g z]

theorem even_per {F : ℍ → ℂ} (hF : EvenF F) (x : ℝ) {v : ℝ} (hv : 0 < v) : F (cpt (x + 1) v) = F (cpt x v) := by
  rw [cpt_add_one x hv, even_T hF]

theorem even_refl {F : ℍ → ℂ} (hF : EvenF F) (x : ℝ) {v : ℝ} (hv : 0 < v) : F (cpt (1 - x) v) = F (cpt x v) := by
  rw [show 1 - x = -x + 1 by ring, even_per hF _ hv, cpt_neg x hv, even_J hF]

/-! ## 2. A full period is two half periods -/

theorem integral_Ioo_eq {g : ℝ → ℂ} : ∫ x in Ioo (0 : ℝ) (1 / 2), g x = ∫ x in (0 : ℝ)..1 / 2, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- **A full period is two half periods**: for even `F` and `v > 0`, `∫₀¹ F(x + iv) dx = 2 ∫₀^{½} F(x + iv) dx`. -/
theorem ct_full_eq {F : ℍ → ℂ} (hF : EvenF F) {v : ℝ} (hv : 0 < v) :
    ∫ x in (0 : ℝ)..1, F (cpt x v) = 2 * ∫ x in Ioo (0 : ℝ) (1 / 2), F (cpt x v) := by
  set g : ℝ → ℂ := fun x => F (cpt x v) with hg
  have hsym : ∀ x, g (1 - x) = g x := fun x => even_refl hF x hv
  have hfun : (fun x => g (1 - x)) = g := funext hsym
  rw [integral_Ioo_eq]
  by_cases hi : IntervalIntegrable g volume 0 (1 / 2)
  · have hi2 : IntervalIntegrable g volume (1 / 2) 1 := by
      have h := hi.comp_sub_left 1
      rw [hfun] at h
      norm_num at h
      exact h.symm
    have h1 : ∫ x in (1 / 2 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1 / 2, g x := by
      have h := intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := 1 / 2) (1 : ℝ)
      rw [hfun] at h
      norm_num at h
      exact h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2, h1]
    ring
  · have hsub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc le_rfl (by norm_num)
    have h0 : ¬IntervalIntegrable g volume 0 1 := fun h => hi (h.mono_set hsub)
    rw [intervalIntegral.integral_undef h0, intervalIntegral.integral_undef hi, mul_zero]

/-! ## 3. The smoothed cusp form has no constant term at any height -/

/-- An even function on `ℍ` has C2's three symmetries. -/
theorem sym_of_even {G : ℂ → ℂ} (hG : EvenF fun z : ℍ => G z) : RH.WaveSystem.TrackC2.Sym G := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h := even_T hG (⟨w, hw⟩ : ℍ)
    rwa [RH.WaveSystem.TrackC2.coe_T_smul] at h
  · have h := even_S hG (⟨w, hw⟩ : ℍ)
    rwa [RH.WaveSystem.TrackC2.coe_S_smul] at h
  · have h := even_J hG (⟨w, hw⟩ : ℍ)
    rwa [coe_J_smul] at h

/-- **The smoothed cusp form has no constant term at any height**: for `f ∈ cusp` and every `y > 0`,
`∫₀^{½} psiE f (x + iy) dx = 0`. -/
theorem psiE_ct_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), psiE f (cpt x y) = 0 := by
  have hct : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), ∫ x in (0 : ℝ)..1, EE f (cpt x v) = 0 := by
    filter_upwards [(RH.WaveSystem.mem_cusp_iff f).1 hf, ae_restrict_mem measurableSet_Ioi] with v hv hv0
    rw [ct_full_eq (RH.WaveSystem.TrackC2.even_EE f) hv0]
    have e : ∫ x in Ioo (0 : ℝ) (1 / 2), EE f (cpt x v) = ctHalf f v := rfl
    rw [e, hv, mul_zero]
  have h1 := integral_op_eq_zero (RH.WaveSystem.TrackC2.measurable_EE f) (RH.WaveSystem.TrackC2.locInt_EE f)
    (fun x v hv => even_per (RH.WaveSystem.TrackC2.even_EE f) x hv) hct (cpt 0 y)
  have h2 : ∫ x in (0 : ℝ)..1, psiE f ((x : ℂ) + (y : ℂ) * I) = 0 := by
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [psiE, coe_cpt hy]
    congr 1; push_cast; ring
  have hc : ContinuousOn (psiE f) upper := (RH.WaveSystem.TrackC2.psiE_smooth f 0).continuousOn
  have h3 := RH.WaveSystem.TrackC2.integral_half (sym_of_even (RH.WaveSystem.TrackC2.psiE_even f)) hc hy
  rw [h2, mul_zero] at h3
  rw [integral_Ioo_eq, ← h3]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [coe_cpt hy]

/-! ## 4. `KopE` keeps the cusp forms -/

/-- **The even smoothing operator maps cusp forms to cusp forms.** -/
theorem KopE_mem_cusp {f : H} (hf : f ∈ RH.WaveSystem.cusp) : KopE f ∈ RH.WaveSystem.cusp := by
  rw [RH.WaveSystem.cusp, RH.WaveSystem.TrackD1.orthogonal_iff_forall]
  intro P
  have hF : Measurable fun z : ℍ => psiE f z := (RH.WaveSystem.TrackC2.psiE_continuous f).measurable
  have hint : ∫⁻ w in halfStrip, ‖psiE f w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤ := by
    obtain ⟨R, M, -, -, hlow, hhigh, hM, -⟩ := RH.WaveSystem.TrackD1.enorm_window P
    have h := RH.WaveSystem.TrackD1.lintegral_strip_le (KopE f) (RH.WaveSystem.TrackD1.measurable_h P).enorm
      (Real.exp_pos (-R)) hlow hhigh hM ENNReal.ofReal_ne_top
    have e : ∫⁻ w in halfStrip, ‖extE (KopE f) w‖ₑ * ‖P.h w.im‖ₑ =
        ∫⁻ w in halfStrip, ‖psiE f w‖ₑ * ‖P.h w.im‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (RH.WaveSystem.TrackC2.EE_KopE f)] with w hw
      have hw' : extE (KopE f) w = psiE f w := hw
      rw [hw']
    rwa [← e]
  have h := RH.WaveSystem.TrackD1.integral_tile_pseis_coord hF (RH.WaveSystem.TrackC2.psiE_even f) P hint
  have h0 : ∫ z in tile, conj (psiE f z) * pseis P z = 0 := by
    rw [h]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have e : ∫ x in Ioo (0 : ℝ) (1 / 2), conj (psiE f (cpt x y)) = 0 := by
      rw [integral_conj, psiE_ct_zero hf hy, map_zero]
    rw [e, zero_mul, smul_zero]
  rw [inner_eq _ _ (pseisH_ae P) (RH.WaveSystem.TrackC2.KopE_ae f)]
  have h1 := congrArg conj h0
  rw [← integral_conj, map_zero] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, Complex.conj_conj, mul_comm]

instance instCompleteCusp : CompleteSpace RH.WaveSystem.cusp :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

instance instHasOrthogonalProjectionCusp : RH.WaveSystem.cusp.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- **`KopE` on the cuspidal subspace.** -/
def KopC : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp :=
  (KopE.comp RH.WaveSystem.cusp.subtypeL).codRestrict RH.WaveSystem.cusp fun v => KopE_mem_cusp v.2

theorem KopC_apply (v : RH.WaveSystem.cusp) : (KopC v : H) = KopE v := rfl

theorem KopC_symm : KopC.IsSymmetric := fun x y => RH.WaveSystem.TrackC2.KopE_symm x y

/-- **`KopE` commutes with the projection onto the cusp forms.** -/
theorem KopE_starProjection (f : H) :
    KopE (RH.WaveSystem.cusp.starProjection f) = RH.WaveSystem.cusp.starProjection (KopE f) := by
  set c := RH.WaveSystem.cusp
  have hu : f - c.starProjection f ∈ cᗮ := c.sub_starProjection_mem_orthogonal f
  have hKu : KopE (f - c.starProjection f) ∈ cᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← RH.WaveSystem.TrackC2.KopE_symm]
    exact Submodule.inner_right_of_mem_orthogonal (KopE_mem_cusp hv) hu
  have e : KopE f = KopE (c.starProjection f) + KopE (f - c.starProjection f) := by
    rw [← map_add, add_sub_cancel]
  rw [e, map_add, Submodule.starProjection_eq_self_iff.2 (KopE_mem_cusp (c.starProjection_apply_mem f)),
    (Submodule.starProjection_apply_eq_zero_iff c).2 hKu, add_zero]

end RH.WaveSystem.TrackJ1
