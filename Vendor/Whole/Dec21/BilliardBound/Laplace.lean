import Vendor.Whole.Dec21.BilliardBound.Operator
import Vendor.Whole.Dec21.BilliardBound.Parts

/-!
# The Laplacian and the smoothing operator commute

`Lh ψ z = (Im z)² (ψ_xx + ψ_yy)(z)`, the negative of the hyperbolic Laplacian.

* `Lh_op`: `Lh` of a smoothed function is the integral against the point-pair kernel `−b2(uu z w)`, so it is odd when the
  function is (`op2_odd`) and square-integrable on the tile (`op2_sq`).
* `Lh_comm`: `Lh (op Phi0 ψ) = op Phi0 (Lh ψ)`, because the kernel has the same Laplacian in either variable.
* `openPos`: the hyperbolic area is positive on nonempty open sets.

On the proof path: the Laplacian acts on the eigenspaces of the smoothing operator; used in
`RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ENNReal

/-- `(Im z)² (ψ_xx + ψ_yy)` at a point of `ℍ`. -/
noncomputable def Lh (ψ : ℂ → ℂ) (z : ℍ) : ℂ := (z.im : ℂ) ^ 2 * lapE ψ (z.re, z.im)

/-- The operator of the kernel `−b2(uu z w)`. -/
noncomputable def op2 (F : ℍ → ℂ) (z : ℍ) : ℂ := ∫ w : ℍ, F w * -((b2 (uu z w) : ℝ) : ℂ)

theorem Lh_op {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) : Lh (op Phi0 F) z = op2 F z := by
  rw [Lh, lapE_op good_Phi0 hF (p := (z.re, z.im)) z.im_pos, ← integral_const_mul, op2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h := lapE_Phi0 w (p := (z.re, z.im)) z.im_pos
  have e : (((z.re, z.im) : ℝ × ℝ).1 + ((z.re, z.im) : ℝ × ℝ).2 * Complex.I : ℂ) = z := Complex.re_add_im (z : ℂ)
  rw [e] at h
  simp only
  rw [← h]
  ring

theorem Lh_slice (z w : ℍ) :
    (w.im : ℂ) ^ 2 * lapE (fun ζ => Phi0 (ζ, z)) (w.re, w.im) = -((b2 (uu z w) : ℝ) : ℂ) := by
  have h := lapE_Phi0 z (p := (w.re, w.im)) w.im_pos
  have e : (((w.re, w.im) : ℝ × ℝ).1 + ((w.re, w.im) : ℝ × ℝ).2 * Complex.I : ℂ) = w := Complex.re_add_im (w : ℂ)
  rw [e, uu_symm] at h
  exact h

theorem locInt_of_continuous {F : ℍ → ℂ} (h : Continuous F) : LocInt F := fun _ hK =>
  h.continuousOn.integrableOn_compact hK

/-- **The Laplacian commutes with the smoothing operator.** -/
theorem Lh_comm {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) (z : ℍ) :
    Lh (op Phi0 fun w : ℍ => ψ w) z = op Phi0 (Lh ψ) z := by
  have hc : Continuous fun w : ℍ => ψ w := by
    rw [← continuousOn_univ]
    exact hψ.continuousOn.comp continuous_coe.continuousOn fun w _ => coe_mem_upper w
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have h0 : ∀ w : ℍ, w ∉ Metric.closedBall z 2 → (fun ζ : ℂ => Phi0 (ζ, z)) w = 0 := by
    intro w hw
    simp only [Phi0]
    rw [uu_symm, kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw, Complex.ofReal_zero]
  have h := lapE_parts (A := fun ζ : ℂ => Phi0 (ζ, z)) (F := ψ) (good_Phi0.slice z) hψ hK h0
  rw [Lh_op (locInt_of_continuous hc), op2, op]
  calc ∫ w : ℍ, ψ w * -((b2 (uu z w) : ℝ) : ℂ)
      = ∫ w : ℍ, ((w.im : ℂ) ^ 2 * lapE (fun ζ : ℂ => Phi0 (ζ, z)) (w.re, w.im)) * ψ w := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Lh_slice]
        ring
    _ = ∫ w : ℍ, Phi0 (w, z) * ((w.im : ℂ) ^ 2 * lapE ψ (w.re, w.im)) := h
    _ = ∫ w : ℍ, Lh ψ w • Phi0 (z, w) := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Lh, Phi0_symm (w : ℂ) z, smul_eq_mul]
        ring

theorem Lh_continuous {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) : Continuous (Lh ψ) := by
  have h1 : ContinuousOn (lapE ψ) {p | 0 < p.2} := (continuousOn_pxx hψ).add (continuousOn_pyy hψ)
  have h2 : Continuous fun z : ℍ => lapE ψ (z.re, z.im) := by
    rw [← continuousOn_univ]
    exact h1.comp (continuous_re.prodMk continuous_im).continuousOn fun z _ => z.im_pos
  have h3 : Continuous fun z : ℍ => (z.im : ℂ) ^ 2 := (Complex.continuous_ofReal.comp continuous_im).pow 2
  exact h3.mul h2

/-! ## The kernel of the Laplacian -/

theorem op2_odd {F : ℍ → ℂ} (hF : Odd F) : Odd (op2 F) := by
  intro g z
  simp only [op2]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w * -((b2 (uu (g • z : ℍ) w) : ℝ) : ℂ)) (g := g),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, uu_smul]
  ring

theorem op2_congr {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) (z : ℍ) : op2 F z = op2 G z := by
  refine integral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [hw]

theorem op2_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖op2 (E f) z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tile b2_cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← sq_E f]
  refine le_trans (lintegral_mono fun z => ?_) (h (E f) (measurable_E f) (odd_E f))
  gcongr
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [enorm_mul, mul_comm, enorm_neg]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

theorem op2_integrable (f : H) (z : ℍ) : Integrable (fun w : ℍ => E f w * -((b2 (uu z w) : ℝ) : ℂ)) volume := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have hc : Continuous fun w : ℍ => -((b2 (uu z w) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (b2_cut.1.comp (continuous_uu.comp (continuous_const.prodMk continuous_id)))).neg
  have h1 : IntegrableOn (fun w : ℍ => E f w * -((b2 (uu z w) : ℝ) : ℂ)) (Metric.closedBall z 2) volume :=
    (locInt_E f _ hK).mul_continuousOn hc.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
  by_contra hn
  refine hw ?_
  simp only
  rw [kernel_support b2_cut (by rw [dist_self]; exact one_pos) hn]
  simp

theorem op2_add (f g : H) (z : ℍ) : op2 (E (f + g)) z = op2 (E f) z + op2 (E g) z := by
  rw [op2_congr (E_add f g), op2, op2, op2, ← integral_add (op2_integrable f z) (op2_integrable g z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  ring

theorem op2_smul (c : ℂ) (f : H) (z : ℍ) : op2 (E (c • f)) z = c * op2 (E f) z := by
  rw [op2_congr (E_smul c f), op2, op2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  ring

/-! ## Open sets have positive area -/

/-- The hyperbolic area is positive on nonempty open sets. -/
instance openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 => ?_⟩
  have hV : IsOpen (UpperHalfPlane.coe '' U) := isOpenEmbedding_coe.isOpenMap _ hU
  have h1 : volume (UpperHalfPlane.coe '' U) ≠ 0 := (hV.measure_pos volume (hne.image _)).ne'
  have hm : Measurable fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞) := by
    have h : Measurable fun z : ℂ => ‖z.im‖₊ := Complex.measurable_im.nnnorm
    exact ((h.const_div 1).pow_const 2).coe_nnreal_ennreal
  rw [volume_eq_lintegral, lintegral_eq_zero_iff hm] at h0
  have h2 : ∀ᵐ z ∂(volume.restrict (UpperHalfPlane.coe '' U)), False := by
    filter_upwards [h0, ae_restrict_mem hV.measurableSet] with z hz hzU
    obtain ⟨w, -, rfl⟩ := hzU
    have h3 := w.im_ne_zero
    simp at hz
    exact h3 hz
  rw [ae_iff] at h2
  simp only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] at h2
  exact h1 h2

end RH.BilliardBound
