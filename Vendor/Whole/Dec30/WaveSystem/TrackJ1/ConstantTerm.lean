import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PointPair
import Vendor.Whole.Dec30.WaveSystem.TrackD1.Unfold

/-!
# Wave system, Track J1, module 2: the constant term passes through the smoothing operator

C2's missing step 2 (`dag/plans/2026-12-30_wave_system.md`, L2b status): the point-pair kernel `Φ₀(z, w) = hb(u(z, w))` is
invariant under simultaneous real translation, so the constant term of `op Φ₀ F` at height `y` is an average of the constant
terms of `F` against the kernel.

**Hits used by name** (found-table in module 1, `Decay.lean`).
* `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PointPair.lean`: **`opk`**, **`opk_smul`** (`opk k (F ∘ g) z = opk k F (g z)` for
  `det g > 0`), `affM`, `affM_coe`, `affM_det` (`w ↦ yw + x`), `crd`, `upP`, **`integral_H`** (`∫_ℍ G(crd w) = ∫_{y>0} y⁻² G`).
* `Vendor/Whole/Dec21/BilliardBound/`: `op`, `Phi0`, `hb`, `hb_cut`, `Cut.bounded`, `Cut.zero_of_dist`, `uu`, `uu_nonneg`,
  `continuous_uu`, `LocInt`.
* `TrackD1/Unfold.lean`: `cpt`, `coe_cpt`, `cpt_im`.
* Mathlib: `measurePreserving_smul` (the hyperbolic area is `GL₂(ℝ)`-invariant), `MeasurePreserving.lintegral_comp`,
  `integral_integral_swap`, `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegral.integral_comp_add_left`,
  `Measure.quasiMeasurePreserving_snd`.

## Here

* `tr t = affM t 1`, the real translation `w ↦ w + t` as an element of `GL₂(ℝ)`; `coe_tr`, `tr_eq_cpt`, `continuous_tr`.
* **`op_tr`**: `op Φ₀ F (z + t) = opk hb (F ∘ (· + t)) z`: smoothing commutes with real translation.
* **`integrable_prod`**: `(t, w) ↦ F(w + t) hb(u(z, w))` is integrable on `(0, 1] × ℍ` for locally integrable `F` (the kernel has
  compact support, the translates of its support for `t ∈ [0, 1]` stay in one compact set).
* **`integral_op`**: `∫₀¹ op Φ₀ F (z + t) dt = ∫_ℍ (∫₀¹ F(w + t) dt) hb(u(z, w)) dμ(w)` (Fubini).
* `integral_tr_eq`: for `F` of period `1`, `∫₀¹ F(w + t) dt = ∫₀¹ F(x + i Im w) dx`, the constant term at the height of `w`.
* **`ct_op`**: for `F` of period `1`, **`∫₀¹ op Φ₀ F (z + t) dt = ∫_ℍ ct F (Im w) · hb(u(z, w)) dμ(w)`**, `ct F v = ∫₀¹ F(x + iv) dx`:
  the constant term of the smoothed function at the height of `z` is the constant term of `F` averaged against the kernel.
* `integral_ct_eq_zero`: if `c v = 0` for a.e. `v > 0`, then `∫_ℍ c(Im w) hb(u(z, w)) = 0` (the heights of a null set are null
  for the area).
* **`integral_op_eq_zero`**: if `ct F v = 0` for a.e. `v > 0`, then `∫₀¹ op Φ₀ F (z + t) dt = 0` at every point `z`: no constant
  term in, no constant term out, at every height.

## What is not here

The even sector (`EE f`, half periods, the cuspidal subspace): module 3, `CuspInvariant.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (op Phi0 hb hb_cut uu uu_nonneg continuous_uu LocInt)
open RH.GravityLaw.ClassicalLimit (opk opk_smul affM affM_coe affM_det crd upP integral_H)
open RH.WaveSystem.TrackD1 (cpt coe_cpt cpt_im)
open scoped ENNReal Topology

/-! ## 1. Real translation -/

/-- The real translation `w ↦ w + t`, as an element of `GL₂(ℝ)`. -/
def tr (t : ℝ) : GL (Fin 2) ℝ := affM t 1 one_pos

theorem tr_det (t : ℝ) : 0 < (tr t).det.val := affM_det t 1 one_pos

theorem coe_tr (t : ℝ) (w : ℍ) : ((tr t • w : ℍ) : ℂ) = (w : ℂ) + t := by
  rw [tr, affM_coe]; push_cast; ring

theorem tr_eq_cpt (t : ℝ) (w : ℍ) : tr t • w = cpt (w.re + t) w.im := by
  apply UpperHalfPlane.ext
  rw [coe_tr, coe_cpt w.im_pos]
  apply Complex.ext <;> simp

theorem continuous_tr : Continuous fun p : ℝ × ℍ => tr p.1 • p.2 := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
  have e : (UpperHalfPlane.coe ∘ fun p : ℝ × ℍ => tr p.1 • p.2) = fun p => (p.2 : ℂ) + (p.1 : ℂ) :=
    funext fun p => coe_tr p.1 p.2
  rw [e]
  fun_prop

/-- **Smoothing commutes with real translation**: `op Φ₀ F (z + t) = opk hb (F ∘ (· + t)) z`. -/
theorem op_tr (F : ℍ → ℂ) (t : ℝ) (z : ℍ) :
    op Phi0 F ((z : ℂ) + t) = opk hb (fun w => F (tr t • w)) z := by
  rw [opk_smul hb F (tr_det t) z, ← coe_tr]
  simp only [op, opk, Phi0, smul_eq_mul]

/-! ## 2. Fubini -/

theorem measurable_kernel (z : ℍ) : Measurable fun w : ℍ => ((hb (uu z w) : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (hb_cut.1.comp (continuous_uu.comp
    (continuous_const.prodMk continuous_id)))).measurable

/-- **The Fubini integrand is integrable** on `(0, 1] × ℍ`. -/
theorem integrable_prod {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F) (z : ℍ) :
    Integrable (fun p : ℝ × ℍ => F (tr p.1 • p.2) * ((hb (uu z p.2) : ℝ) : ℂ))
      (((volume : Measure ℝ).restrict (Ioc 0 1)).prod volume) := by
  obtain ⟨M, -, hM⟩ := hb_cut.bounded
  set B : Set ℍ := Metric.closedBall z 1 with hB
  set K : Set ℍ := (fun p : ℝ × ℍ => tr p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ B) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall z 1)).image continuous_tr
  have hKm : MeasurableSet K := hK.measurableSet
  have hKi : ∫⁻ w in K, ‖F w‖ₑ < ⊤ := (hF K hK).2
  have hm1 : Measurable fun p : ℝ × ℍ => F (tr p.1 • p.2) := hFm.comp continuous_tr.measurable
  have hm2 : Measurable fun p : ℝ × ℍ => ((hb (uu z p.2) : ℝ) : ℂ) := (measurable_kernel z).comp measurable_snd
  have hm : Measurable fun p : ℝ × ℍ => F (tr p.1 • p.2) * ((hb (uu z p.2) : ℝ) : ℂ) := hm1.mul hm2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hGm : Measurable (K.indicator fun w => ‖F w‖ₑ) := hFm.enorm.indicator hKm
  have inner : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ w, ‖F (tr t • w) * ((hb (uu z w) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ := by
    intro t ht
    calc ∫⁻ w, ‖F (tr t • w) * ((hb (uu z w) : ℝ) : ℂ)‖ₑ
        ≤ ∫⁻ w, ENNReal.ofReal M * K.indicator (fun w => ‖F w‖ₑ) (tr t • w) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ B
          · have hk : tr t • w ∈ K := ⟨(t, w), ⟨Ioc_subset_Icc_self ht, hw⟩, rfl⟩
            rw [indicator_of_mem hk, enorm_mul, mul_comm]
            gcongr
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hM _ (uu_nonneg z w))
          · have hd : 1 < dist z w := by
              rw [hB, Metric.mem_closedBall, not_le, dist_comm] at hw; exact hw
            rw [hb_cut.zero_of_dist hd]
            simp
      _ = ENNReal.ofReal M * ∫⁻ w, K.indicator (fun w => ‖F w‖ₑ) (tr t • w) :=
          lintegral_const_mul _ (hGm.comp (measurable_const_smul (tr t)))
      _ = ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ := by
          rw [(measurePreserving_smul (tr t) (volume : Measure ℍ)).lintegral_comp hGm,
            lintegral_indicator hKm]
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w, ‖F (tr (t, w).1 • (t, w).2) * ((hb (uu z (t, w).2) : ℝ) : ℂ)‖ₑ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc inner
    _ = ENNReal.ofReal M * (∫⁻ w in K, ‖F w‖ₑ) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
    _ < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKi) ENNReal.ofReal_lt_top

/-- **Fubini**: `∫₀¹ op Φ₀ F (z + t) dt = ∫_ℍ (∫₀¹ F(w + t) dt) hb(u(z, w)) dμ(w)`. -/
theorem integral_op {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, op Phi0 F ((z : ℂ) + t) =
      ∫ w : ℍ, (∫ t in (0 : ℝ)..1, F (tr t • w)) * ((hb (uu z w) : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ t : ℝ, op Phi0 F ((z : ℂ) + t) = ∫ w : ℍ, F (tr t • w) * ((hb (uu z w) : ℝ) : ℂ) := fun t => by
    rw [op_tr]; rfl
  simp_rw [e]
  rw [integral_integral_swap (f := fun (t : ℝ) (w : ℍ) => F (tr t • w) * ((hb (uu z w) : ℝ) : ℂ))
    (integrable_prod hFm hF z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const]

/-! ## 3. Periodicity -/

/-- For `F` of period `1`, the average of `F` over the translates of `w` is the constant term at the height of `w`. -/
theorem integral_tr_eq {F : ℍ → ℂ} (hper : ∀ x v : ℝ, 0 < v → F (cpt (x + 1) v) = F (cpt x v)) (w : ℍ) :
    ∫ t in (0 : ℝ)..1, F (tr t • w) = ∫ x in (0 : ℝ)..1, F (cpt x w.im) := by
  have hp : Function.Periodic (fun x => F (cpt x w.im)) 1 := fun x => hper x w.im w.im_pos
  simp_rw [tr_eq_cpt]
  rw [intervalIntegral.integral_comp_add_left (fun x => F (cpt x w.im)) w.re, add_zero]
  have h := hp.intervalIntegral_add_eq w.re 0
  rw [zero_add] at h
  exact h

/-- **The constant term of the smoothed function**: for `F` of period `1`,
`∫₀¹ op Φ₀ F (z + t) dt = ∫_ℍ ct F (Im w) · hb(u(z, w)) dμ(w)`. -/
theorem ct_op {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F)
    (hper : ∀ x v : ℝ, 0 < v → F (cpt (x + 1) v) = F (cpt x v)) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, op Phi0 F ((z : ℂ) + t) =
      ∫ w : ℍ, (∫ x in (0 : ℝ)..1, F (cpt x w.im)) * ((hb (uu z w) : ℝ) : ℂ) := by
  rw [integral_op hFm hF z]
  simp_rw [integral_tr_eq hper]

/-! ## 4. No constant term in, none out -/

/-- If `c v = 0` for a.e. `v > 0`, then `∫_ℍ c(Im w) hb(u(z, w)) dμ(w) = 0`. -/
theorem integral_ct_eq_zero {c : ℝ → ℂ} (hc : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), c v = 0) (z : ℍ) :
    ∫ w : ℍ, c w.im * ((hb (uu z w) : ℝ) : ℂ) = 0 := by
  set G : ℝ × ℝ → ℂ := fun p => c p.2 * ((hb (uu z ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) : ℝ) : ℂ) with hG
  have e : ∀ w : ℍ, c w.im * ((hb (uu z w) : ℝ) : ℂ) = G (crd w) := by
    intro w
    simp only [hG, crd]
    congr 4
    exact (Complex.re_add_im (w : ℂ)).symm
  simp_rw [e]
  rw [integral_H]
  have h1 : ∀ᵐ v ∂(volume : Measure ℝ), 0 < v → c v = 0 := (ae_restrict_iff' measurableSet_Ioi).1 hc
  have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.2 → c p.2 = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h1
  refine integral_eq_zero_of_ae ?_
  have hup : MeasurableSet upP := measurableSet_lt measurable_const measurable_snd
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hup] with p hp hpm
  have hp0 : 0 < p.2 := hpm
  simp only [hG, hp hp0, zero_mul, smul_zero, Pi.zero_apply]

/-- **No constant term in, no constant term out**: if `F` has period `1` and `ct F v = 0` for a.e. `v > 0`, then
`∫₀¹ op Φ₀ F (z + t) dt = 0` at every point `z`. -/
theorem integral_op_eq_zero {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F)
    (hper : ∀ x v : ℝ, 0 < v → F (cpt (x + 1) v) = F (cpt x v))
    (hct : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), ∫ x in (0 : ℝ)..1, F (cpt x v) = 0) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, op Phi0 F ((z : ℂ) + t) = 0 := by
  rw [ct_op hFm hF hper z]
  exact integral_ct_eq_zero hct z

end RH.WaveSystem.TrackJ1
