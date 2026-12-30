import Vendor.Whole.Dec30.WaveSystem.TrackK2.HeckeCusp

/-!
# Wave system, Track K2, module 7: `T_p` keeps every cusp form

Module 4 showed `HopE p` keeps the smoothed cusp forms, whose representatives are continuous. For a general `f ∈ cusp` the
representative `T_p (EE f)` is only measurable, and the constant-term rule `ct(T_p F)(y) = ct F(py) + p ct F(y/p)` needs the slices
of `EE f` at the heights `py` and `y/p` to be integrable. They are, at almost every height: `EE f` is square-integrable on the
tile, so `|EE f|` times a window in the height is integrable on the half strip (`lintegral_strip_le`), and Fubini hands this to
almost every horizontal slice. Scaling the height by `p` or `1/p` keeps null sets null. So `HopE p` maps `cusp` to `cusp`
(`HopE_mem_cusp`), and `T_p` is an operator on the cusp forms (`HopC`).

**Hits used by name.**
* `TrackD1/Unfold.lean`: **`integrableOn_coord`**, **`lintegral_strip_le`**, `halfStripR_eq`, `cpt_im`.
  `TrackD1/Orthogonal.lean`: `measurable_extE_f`, and the window argument of `locallyIntegrable_ct`.
* `TrackJ1/CuspInvariant.lean`: `even_refl`, **`ct_full_eq`**, `KopC`.
* `ColeyProblems/RamanujanBianchi.lean`: **`heckeOp_even`**. `BilliardBound/Hecke.lean`: `heckeOp`; `HeckeCount.lean`:
  `continuous_gen`.
* Modules 1, 3, 4: **`mem_cusp_of_rep`**, **`ct_EE_zero`**, `HopE`, **`EE_HopE`**, `heckeOp_EE`, `per_of_even`, `KopE_HopE`,
  `LopE_HopE`, `HopE_comm`, **`ct_heckeOp`**, `pos_p`.
* Mathlib: `Integrable.prod_left_ae`, `Real.volume_preimage_mul_left`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`,
  `IntervalIntegrable.comp_sub_left`, `ae_all_iff`.

## Here

* `slice_integrable_window`: for `f ∈ L²(tile)` and every `R`, at a.e. height `y ∈ [e^{−R}, e^R]` the slice
  `x ↦ EE f (x + iy)` is integrable on `(0, ½)`.
* **`slice_intervalIntegrable_ae`**: at a.e. height `y > 0` the slice is integrable on `[0, 1]` (reflection `x ↦ 1 − x`).
* `ae_scale`: a property of a.e. `v > 0` holds at `cy` for a.e. `y > 0`, `c > 0`.
* **`HopE_mem_cusp`**: `f ∈ cusp → HopE p f ∈ cusp`. `HopC : cusp →L[ℂ] cusp`, `KopC_HopC`, `LopC_HopC`, `HopC_comm`.

## What it teaches

The cusp is a Hecke-stable subspace for the same reason it is stable under smoothing: both act on the constant term alone, the
smoothing by averaging it over heights, `T_p` by moving it to the heights `py` and `y/p`. Zero stays zero.

## What is not here

The symmetry of `HopE` on `cusp` (the odd `heckeOp_symm` has no even form in the tree), which would make the Hecke eigenvalues
real and the joint eigenvectors orthogonal.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile halfStrip heckeOp continuous_gen)
open RH.WaveSystem.TrackD1 (cpt cpt_im)
open RH.WaveSystem.TrackC2 (EvenF EE extE even_EE measurable_EE)
open scoped ENNReal

/-! ## 1. Integrable slices -/

/-- At almost every height in a window, the slice of the even extension is integrable on `(0, ½)`. -/
theorem slice_integrable_window (f : H) (R : ℝ) :
    ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi 0)), y ∈ Icc (Real.exp (-R)) (Real.exp R) →
      IntegrableOn (fun x => extE f (cpt x y)) (Ioo (0 : ℝ) (1 / 2)) := by
  set χ : ℝ → ℂ := (Icc (Real.exp (-R)) (Real.exp R)).indicator fun _ => 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Icc
  set F : ℍ → ℂ := fun w => extE f w * χ w.im with hF
  have hFm : Measurable F :=
    (RH.WaveSystem.TrackD1.measurable_extE_f f).mul (hχm.comp UpperHalfPlane.continuous_im.measurable)
  have hFint : ∫⁻ w in halfStrip, ‖F w‖ₑ ≠ ⊤ := by
    have h := RH.WaveSystem.TrackD1.lintegral_strip_le f (H' := fun y => ‖χ y‖ₑ) hχm.enorm (Real.exp_pos (-R))
      (fun y _ hy => by
        rw [hχ, indicator_of_notMem (fun hm => absurd hm.1 (not_le.2 hy)), enorm_zero])
      (Y := Real.exp R) (fun y hy => by
        rw [hχ, indicator_of_notMem (fun hm => absurd hm.2 (not_le.2 hy)), enorm_zero])
      (M := 1) (fun y => by
        rw [hχ]
        by_cases hy : y ∈ Icc (Real.exp (-R)) (Real.exp R)
        · rw [indicator_of_mem hy, enorm_one]
        · rw [indicator_of_notMem hy, enorm_zero]; exact zero_le_one) ENNReal.one_ne_top
    simp_rw [hF, enorm_mul]
    exact h
  have hΦ := RH.WaveSystem.TrackD1.integrableOn_coord hFm hFint
  rw [IntegrableOn, RH.WaveSystem.TrackD1.halfStripR_eq, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦ
  filter_upwards [hΦ.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y hy hy0 hyw
  have hy0' : 0 < y := hy0
  have hχy : χ y = 1 := by rw [hχ, indicator_of_mem hyw]
  have hy2 : ((y ^ 2 : ℝ) : ℂ) * (((y ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  refine (hy.const_mul ((y ^ 2 : ℝ) : ℂ)).congr (ae_of_all _ fun x => ?_)
  simp only [hF, cpt_im hy0', hχy, mul_one, Complex.real_smul]
  rw [← mul_assoc, hy2, one_mul]

/-- **At almost every height the slice of the even extension is integrable on a period.** -/
theorem slice_intervalIntegrable_ae (f : H) :
    ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), IntervalIntegrable (fun x => EE f (cpt x v)) volume 0 1 := by
  have h := ae_all_iff.2 fun n : ℕ => slice_integrable_window f n
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with v hv hv0
  have hv0' : 0 < v := hv0
  obtain ⟨n, hn⟩ := exists_nat_ge |Real.log v|
  have hl := abs_le.1 hn
  have hw : v ∈ Icc (Real.exp (-(n : ℝ))) (Real.exp n) := by
    refine ⟨?_, ?_⟩
    · calc Real.exp (-(n : ℝ)) ≤ Real.exp (Real.log v) := Real.exp_le_exp.2 hl.1
        _ = v := Real.exp_log hv0'
    · calc v = Real.exp (Real.log v) := (Real.exp_log hv0').symm
        _ ≤ Real.exp n := Real.exp_le_exp.2 hl.2
  have h1 : IntervalIntegrable (fun x => EE f (cpt x v)) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hv n hw
  have hfun : (fun x => EE f (cpt (1 - x) v)) = fun x => EE f (cpt x v) :=
    funext fun x => RH.WaveSystem.TrackJ1.even_refl (even_EE f) x hv0'
  have h2 : IntervalIntegrable (fun x => EE f (cpt x v)) volume (1 / 2) 1 := by
    have h := h1.comp_sub_left 1
    rw [hfun] at h
    norm_num at h
    exact h.symm
  exact h1.trans h2

/-- A property of almost every height holds at `c` times almost every height. -/
theorem ae_scale {P : ℝ → Prop} (hP : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), P v) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi 0)), P (c * y) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hP ⊢
  rw [ae_iff] at hP ⊢
  have hsub : {y : ℝ | ¬(y ∈ Ioi 0 → P (c * y))} ⊆ (fun y => c * y) ⁻¹' {v : ℝ | ¬(v ∈ Ioi 0 → P v)} := by
    intro y hy
    have hy' : ¬(y ∈ Ioi 0 → P (c * y)) := hy
    have hc' : ¬(c * y ∈ Ioi 0 → P (c * y)) := fun h => hy' fun hy0 => h (mul_pos hc hy0)
    exact hc'
  refine measure_mono_null hsub ?_
  rw [Real.volume_preimage_mul_left hc.ne', hP, mul_zero]

/-! ## 2. `T_p` keeps the cusp forms -/

variable (p : ℕ) [Fact p.Prime]

theorem measurable_heckeOp_EE (f : H) : Measurable (heckeOp p (EE f)) := by
  rw [heckeOp_EE]
  exact ((measurable_EE f).comp (continuous_gen _ _ _).measurable).add
    (Finset.measurable_sum _ fun j _ => (measurable_EE f).comp (continuous_gen _ _ _).measurable)

/-- **`T_p` maps cusp forms to cusp forms.** -/
theorem HopE_mem_cusp {f : H} (hf : f ∈ RH.WaveSystem.cusp) : HopE p f ∈ RH.WaveSystem.cusp := by
  have hGe : EvenF (heckeOp p (EE f)) := RH.ColeyProblems.heckeOp_even p (G := EE f) (even_EE f)
  refine mem_cusp_of_rep (measurable_heckeOp_EE p f) hGe (EE_HopE p f) ?_
  have hp0 := pos_p p
  filter_upwards [ae_scale (ct_EE_zero hf) hp0, ae_scale (ct_EE_zero hf) (inv_pos.2 hp0),
    ae_scale (slice_intervalIntegrable_ae f) hp0, ae_scale (slice_intervalIntegrable_ae f) (inv_pos.2 hp0),
    ae_restrict_mem measurableSet_Ioi] with y h1 h2 h3 h4 hy
  have hy0 : 0 < y := hy
  have e : (p : ℝ)⁻¹ * y = y / p := by rw [div_eq_inv_mul]
  rw [e] at h2 h4
  have h := RH.WaveSystem.TrackJ1.ct_full_eq hGe (v := y) hy0
  rw [ct_heckeOp p (per_of_even (even_EE f)) hy0 h3 h4, h1, h2, mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- **`T_p` on the cuspidal subspace.** -/
def HopC : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp :=
  ((HopE p).comp RH.WaveSystem.cusp.subtypeL).codRestrict RH.WaveSystem.cusp fun v => HopE_mem_cusp p v.2

theorem HopC_apply (v : RH.WaveSystem.cusp) : (HopC p v : H) = HopE p v := rfl

theorem KopC_HopC (v : RH.WaveSystem.cusp) :
    RH.WaveSystem.TrackJ1.KopC (HopC p v) = HopC p (RH.WaveSystem.TrackJ1.KopC v) :=
  Subtype.ext (KopE_HopE p v)

theorem LopC_HopC (v : RH.WaveSystem.cusp) : LopC (HopC p v) = HopC p (LopC v) :=
  Subtype.ext (LopE_HopE p v)

theorem HopC_comm (q : ℕ) [Fact q.Prime] (v : RH.WaveSystem.cusp) : HopC p (HopC q v) = HopC q (HopC p v) :=
  Subtype.ext (HopE_comm p q v)

end RH.WaveSystem.TrackK2
