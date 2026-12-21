import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# Integral operators with smooth kernels of local compact support

`op Φ F z = ∫_ℍ F(w) Φ(z, w) dμ(w)`.

* `Good Φ`: `Φ` is smooth on the product of two upper half planes, and for `z` near a point it vanishes off a fixed compact
  set of `w`. `Good.D1`: so is its derivative in `z`.
* `op_hasFDerivAt`, `op_contDiffOn`: for `F` integrable on compact sets, `op Φ F` is differentiable under the integral
  sign, and smooth.
* `px_op`, `py_op`, `lapE_op`: the first partial derivatives and `∂²/∂x² + ∂²/∂y²` of `op Φ F` are the integrals of those
  of the kernel.

On the proof path: a wave is made as `op Φ F`, so it is smooth on the half plane; used in `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ContDiff

/-- `F` is integrable on every compact set. -/
def LocInt (F : ℍ → ℂ) : Prop := ∀ K : Set ℍ, IsCompact K → IntegrableOn F K volume

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A smooth kernel of local compact support. -/
structure Good (Φ : ℂ × ℂ → E) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ (upper ×ˢ upper)
  supp : ∀ z₀ ∈ upper, ∃ U ∈ 𝓝 z₀, ∃ K : Set ℍ, IsCompact K ∧ ∀ z ∈ U, ∀ w : ℍ, w ∉ K → Φ (z, w) = 0

/-- The derivative of a kernel in its first variable. -/
noncomputable def D1 (Φ : ℂ × ℂ → E) (p : ℂ × ℂ) : ℂ →L[ℝ] E :=
  (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

theorem isOpen_upper2 : IsOpen (upper ×ˢ upper) := isOpen_upper.prod isOpen_upper

theorem coe_mem_upper (w : ℍ) : (w : ℂ) ∈ upper := w.im_pos

theorem Good.hasFDerivAt {Φ : ℂ × ℂ → E} (h : Good Φ) {z : ℂ} (hz : z ∈ upper) (w : ℍ) :
    HasFDerivAt (fun z => Φ (z, w)) (D1 Φ (z, w)) z := by
  have hd : HasFDerivAt Φ (fderiv ℝ Φ (z, w)) (z, w) :=
    ((h.smooth.differentiableOn (by simp)).differentiableAt
      (isOpen_upper2.mem_nhds ⟨hz, coe_mem_upper w⟩)).hasFDerivAt
  exact hd.comp z (hasFDerivAt_prodMk_left z (w : ℂ))

theorem Good.D1 {Φ : ℂ × ℂ → E} (h : Good Φ) : Good (D1 Φ) := by
  refine ⟨?_, fun z₀ hz₀ => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Φ) (upper ×ˢ upper) := h.smooth.fderiv_of_isOpen isOpen_upper2 (by simp)
    exact h1.clm_comp contDiffOn_const
  · obtain ⟨U, hU, K, hK, hz⟩ := h.supp z₀ hz₀
    refine ⟨interior U, interior_mem_nhds.2 hU, K, hK, fun z hzU w hw => ?_⟩
    have hopen : IsOpen (interior U ×ˢ (UpperHalfPlane.coe '' Kᶜ)) :=
      isOpen_interior.prod (isOpenEmbedding_coe.isOpenMap _ hK.isClosed.isOpen_compl)
    have he : Φ =ᶠ[𝓝 (z, (w : ℂ))] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds ⟨hzU, ⟨w, hw, rfl⟩⟩] with p hp
      obtain ⟨h1, v, hv, h2⟩ := hp
      have := hz p.1 (interior_subset h1) v hv
      rw [h2] at this
      exact this
    unfold RH.BilliardBound.D1
    rw [he.fderiv_eq, fderiv_const_apply]
    simp

/-- The integral operator of a kernel. -/
noncomputable def op (Φ : ℂ × ℂ → E) (F : ℍ → ℂ) (z : ℂ) : E := ∫ w : ℍ, F w • Φ (z, w)

theorem Good.continuous_right {Φ : ℂ × ℂ → E} (h : Good Φ) {z : ℂ} (hz : z ∈ upper) :
    Continuous fun w : ℍ => Φ (z, w) := by
  rw [← continuousOn_univ]
  exact h.smooth.continuousOn.comp (by fun_prop) fun w _ => ⟨hz, coe_mem_upper w⟩

theorem LocInt.aestronglyMeasurable {F : ℍ → ℂ} (h : LocInt F) : AEStronglyMeasurable F volume := by
  have h1 : LocallyIntegrable F volume := fun x => by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, h K hK⟩
  exact h1.aestronglyMeasurable

/-- The integrand of `op`, dominated near a point. -/
theorem Good.dominated {Φ : ℂ × ℂ → E} (h : Good Φ) {F : ℍ → ℂ} (hF : LocInt F) {z₀ : ℂ} (hz₀ : z₀ ∈ upper) :
    ∃ V ∈ 𝓝 z₀, V ⊆ upper ∧ ∃ bound : ℍ → ℝ, Integrable bound volume ∧
      ∀ z ∈ V, ∀ w : ℍ, ‖F w • Φ (z, w)‖ ≤ bound w := by
  obtain ⟨U, hU, K, hK, hz⟩ := h.supp z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hU (isOpen_upper.mem_nhds hz₀))
  have hc : IsCompact (Metric.closedBall z₀ r ×ˢ (UpperHalfPlane.coe '' K)) :=
    (isCompact_closedBall z₀ r).prod (hK.image continuous_coe)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (f := Φ) (h.smooth.continuousOn.mono (by
    rintro ⟨a, b⟩ ⟨ha, v, -, hv⟩
    exact ⟨(hball ha).2, by rw [← hv]; exact coe_mem_upper v⟩))
  refine ⟨Metric.closedBall z₀ r, Metric.closedBall_mem_nhds z₀ hr, fun z hz => (hball hz).2,
    K.indicator fun w => ‖F w‖ * M, ?_, fun z hzr w => ?_⟩
  · exact (integrable_indicator_iff hK.measurableSet).2 ((hF K hK).norm.mul_const M)
  · by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (z, w) ⟨hzr, w, hw, rfl⟩) (norm_nonneg _)
    · rw [indicator_of_notMem hw, hz z (hball hzr).1 w hw, smul_zero, norm_zero]

theorem Good.measurable_integrand {Φ : ℂ × ℂ → E} (h : Good Φ) {F : ℍ → ℂ} (hF : LocInt F) {z : ℂ}
    (hz : z ∈ upper) : AEStronglyMeasurable (fun w : ℍ => F w • Φ (z, w)) volume :=
  hF.aestronglyMeasurable.smul (h.continuous_right hz).aestronglyMeasurable

theorem Good.integrable {Φ : ℂ × ℂ → E} (h : Good Φ) {F : ℍ → ℂ} (hF : LocInt F) {z : ℂ} (hz : z ∈ upper) :
    Integrable (fun w : ℍ => F w • Φ (z, w)) volume := by
  obtain ⟨V, hV, -, bound, hb, hle⟩ := h.dominated hF hz
  exact hb.mono' (h.measurable_integrand hF hz) (ae_of_all _ (hle z (mem_of_mem_nhds hV)))

/-- **Differentiation under the integral sign.** -/
theorem op_hasFDerivAt {Φ : ℂ × ℂ → E} (h : Good Φ) {F : ℍ → ℂ} (hF : LocInt F) {z : ℂ} (hz : z ∈ upper) :
    HasFDerivAt (op Φ F) (op (D1 Φ) F z) z := by
  obtain ⟨V, hV, hVu, bound, hb, hle⟩ := h.D1.dominated hF hz
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun z (w : ℍ) => F w • Φ (z, w))
    (F' := fun z (w : ℍ) => F w • D1 Φ (z, w)) hV ?_ (h.integrable hF hz) (h.D1.measurable_integrand hF hz)
    (ae_of_all _ fun w z hz => hle z hz w) hb (ae_of_all _ fun w z hz => ?_)
  · filter_upwards [isOpen_upper.mem_nhds hz] with z hz using h.measurable_integrand hF hz
  · exact (h.hasFDerivAt (hVu hz) w).const_smul (F w)

theorem fderiv_op {Φ : ℂ × ℂ → E} (h : Good Φ) {F : ℍ → ℂ} (hF : LocInt F) {z : ℂ} (hz : z ∈ upper) :
    fderiv ℝ (op Φ F) z = op (D1 Φ) F z := (op_hasFDerivAt h hF hz).fderiv

end

/-- **`op Φ F` is smooth on the upper half plane.** -/
theorem op_contDiffOn {F : ℍ → ℂ} (hF : LocInt F) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : ℂ × ℂ → E}, Good Φ →
      ContDiffOn ℝ n (op Φ F) upper := by
  induction n with
  | zero =>
    intro E _ _ Φ h
    exact contDiffOn_zero.2 fun z hz => (op_hasFDerivAt h hF hz).continuousAt.continuousWithinAt
  | succ n ih =>
    intro E _ _ Φ h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upper]
    refine ⟨fun z hz => (op_hasFDerivAt h hF hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih h.D1).congr fun z hz => fderiv_op h hF hz

/-! ## The partial derivatives of `op Φ F` -/

/-- `∂²ψ/∂x² + ∂²ψ/∂y²`. -/
noncomputable def lapE (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pxx ψ p + pyy ψ p

theorem pxx_eq {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx ψ p = fderiv ℝ (fderiv ℝ ψ) (p.1 + p.2 * Complex.I) 1 1 := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have h2 := contDiffOn_fderiv h 1
  have h3 : ContDiffOn ℝ 1 (fderiv ℝ ψ) upper := h.fderiv_of_isOpen isOpen_upper (by norm_num)
  have e : (fun x : ℝ => px ψ (x, p.2)) = fun x : ℝ => (fun z => fderiv ℝ ψ z 1) (x + p.2 * Complex.I) :=
    funext fun x => px_eq h1 (p := (x, p.2)) hp
  have hd := (h3.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (mem_upper (x := p.1) hp))
  unfold pxx
  rw [e, (fderiv_x h2 hp p.1).deriv, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem pyy_eq {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pyy ψ p = fderiv ℝ (fderiv ℝ ψ) (p.1 + p.2 * Complex.I) Complex.I Complex.I := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have h2 := contDiffOn_fderiv h Complex.I
  have h3 : ContDiffOn ℝ 1 (fderiv ℝ ψ) upper := h.fderiv_of_isOpen isOpen_upper (by norm_num)
  have e : (fun y : ℝ => py ψ (p.1, y)) =ᶠ[𝓝 p.2]
      fun y : ℝ => (fun z => fderiv ℝ ψ z Complex.I) (p.1 + y * Complex.I) := by
    filter_upwards [lt_mem_nhds hp] with t ht
    exact py_eq h1 (p := (p.1, t)) ht
  have hd := (h3.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (mem_upper (x := p.1) hp))
  unfold pyy
  rw [e.deriv_eq, (fderiv_y h2 hp p.1).deriv, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem Good.slice {Φ : ℂ × ℂ → ℂ} (h : Good Φ) (w : ℍ) : ContDiffOn ℝ 2 (fun z => Φ (z, w)) upper :=
  (h.smooth.of_le (by norm_cast)).comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hz => ⟨hz, coe_mem_upper w⟩

theorem Good.fderiv_slice {Φ : ℂ × ℂ → ℂ} (h : Good Φ) (w : ℍ) {z : ℂ} (hz : z ∈ upper) :
    fderiv ℝ (fun z => Φ (z, w)) z = RH.BilliardBound.D1 Φ (z, w) := (h.hasFDerivAt hz w).fderiv

theorem Good.fderiv2_slice {Φ : ℂ × ℂ → ℂ} (h : Good Φ) (w : ℍ) {z : ℂ} (hz : z ∈ upper) :
    fderiv ℝ (fderiv ℝ fun z => Φ (z, w)) z = RH.BilliardBound.D1 (RH.BilliardBound.D1 Φ) (z, w) := by
  have e : (fderiv ℝ fun z => Φ (z, w)) =ᶠ[𝓝 z] fun z => RH.BilliardBound.D1 Φ (z, w) := by
    filter_upwards [isOpen_upper.mem_nhds hz] with t ht using h.fderiv_slice w ht
  rw [e.fderiv_eq, (h.D1.hasFDerivAt hz w).fderiv]

section

variable {Φ : ℂ × ℂ → ℂ} {F : ℍ → ℂ}

theorem fderiv_op_apply (h : Good Φ) (hF : LocInt F) {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    fderiv ℝ (op Φ F) z v = ∫ w : ℍ, F w * fderiv ℝ (fun z => Φ (z, w)) z v := by
  rw [fderiv_op h hF hz, op, ContinuousLinearMap.integral_apply (h.D1.integrable hF hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [h.fderiv_slice w hz]
  rfl

theorem fderiv2_op_apply (h : Good Φ) (hF : LocInt F) {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (op Φ F)) z v v = ∫ w : ℍ, F w * fderiv ℝ (fderiv ℝ fun z => Φ (z, w)) z v v := by
  have e : fderiv ℝ (op Φ F) =ᶠ[𝓝 z] op (D1 Φ) F := by
    filter_upwards [isOpen_upper.mem_nhds hz] with t ht using fderiv_op h hF ht
  have hi := h.D1.D1.integrable hF hz
  rw [e.fderiv_eq, fderiv_op h.D1 hF hz, op, ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [h.fderiv2_slice w hz]
  rfl

theorem px_op (h : Good Φ) (hF : LocInt F) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px (op Φ F) p = ∫ w : ℍ, F w * px (fun z => Φ (z, w)) p := by
  rw [px_eq (by exact_mod_cast op_contDiffOn hF 1 h) hp, fderiv_op_apply h hF (mem_upper hp)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [px_eq ((h.slice w).of_le (by norm_num)) hp]

theorem py_op (h : Good Φ) (hF : LocInt F) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py (op Φ F) p = ∫ w : ℍ, F w * py (fun z => Φ (z, w)) p := by
  rw [py_eq (by exact_mod_cast op_contDiffOn hF 1 h) hp, fderiv_op_apply h hF (mem_upper hp)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [py_eq ((h.slice w).of_le (by norm_num)) hp]

/-- **The Laplacian passes under the integral.** -/
theorem lapE_op (h : Good Φ) (hF : LocInt F) {p : ℝ × ℝ} (hp : 0 < p.2) :
    lapE (op Φ F) p = ∫ w : ℍ, F w * lapE (fun z => Φ (z, w)) p := by
  have hz := mem_upper (x := p.1) hp
  have hc : ContDiffOn ℝ 2 (op Φ F) upper := by exact_mod_cast op_contDiffOn hF 2 h
  have hi : ∀ v : ℂ, Integrable (fun w : ℍ =>
      F w * fderiv ℝ (fderiv ℝ fun z => Φ (z, w)) (p.1 + p.2 * Complex.I) v v) volume := by
    intro v
    have := ((h.D1.D1.integrable hF hz).apply_continuousLinearMap v).apply_continuousLinearMap v
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [h.fderiv2_slice w hz]
    rfl
  rw [lapE, pxx_eq hc hp, pyy_eq hc hp, fderiv2_op_apply h hF hz, fderiv2_op_apply h hF hz,
    ← integral_add (hi 1) (hi Complex.I)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [lapE, pxx_eq (h.slice w) hp, pyy_eq (h.slice w) hp]
  ring

end

end RH.BilliardBound
