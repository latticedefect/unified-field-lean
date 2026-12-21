import Vendor.Whole.Dec21.BilliardBound.Smoothing

/-!
# Integration by parts on the half plane

* `integral_halfPlane`: `∫_ℍ G dμ = ∫_{y > 0} G(x + iy)/y² dx dy`.
* `lapE_parts`: `∫ (Im w)² ΔA · F dμ = ∫ A · (Im w)² ΔF dμ` for `C²` functions `A`, `F` on the half plane, `A` zero off a
  compact set, `Δ = ∂²/∂x² + ∂²/∂y²`.

On the proof path: the Laplacian passes through the smoothing operator to the function it acts on; used in
`RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

/-- The integral over `ℍ` as an integral over `y > 0`. -/
theorem integral_halfPlane (G : ℂ → ℂ) :
    ∫ w : ℍ, G w = ∫ p in {p : ℝ × ℝ | 0 < p.2}, ((p.2 ^ 2)⁻¹ : ℝ) • G (p.1 + p.2 * Complex.I) := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  have hm : Measurable fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le) ^ 2 := (measurable_const.div h0).pow_const 2
  have hrange : MeasurableSet (range UpperHalfPlane.coe) := measurableEmbedding_coe.measurableSet_range
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  have e1 : ∫ w : ℍ, G w = ∫ z in range UpperHalfPlane.coe, ((z.im ^ 2)⁻¹ : ℝ) • G z := by
    rw [← mp.integral_comp measurableEmbedding_coe, volume_def, integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [NNReal.smul_def]
    congr 1
    simp
  have hr : range UpperHalfPlane.coe = Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | 0 < p.2} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩; exact w.im_pos
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
  have e2 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • G (p.1 + p.2 * Complex.I)) {p : ℝ × ℝ | 0 < p.2}
  rw [e1, hr, ← e2]
  refine setIntegral_congr_fun (hr ▸ hrange) fun z _ => ?_
  simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im]

section

variable {A F : ℂ → ℂ}

/-- A function that is zero off a compact set of `ℍ` is zero near every other point. -/
theorem eventually_zero {K : Set ℍ} (hK : IsCompact K) (hA : ∀ w : ℍ, w ∉ K → A w = 0) {w : ℍ} (hw : w ∉ K) :
    A =ᶠ[𝓝 (w : ℂ)] fun _ => 0 := by
  have ho : IsOpen (UpperHalfPlane.coe '' Kᶜ) := isOpenEmbedding_coe.isOpenMap _ hK.isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds ⟨w, hw, rfl⟩] with z hz
  obtain ⟨v, hv, rfl⟩ := hz
  exact hA v hv

/-- A compact set of `ℍ` lies in an open box `|x| < R`, `ε < y < R`, with `0 < ε < R`. -/
theorem exists_box {K : Set ℍ} (hK : IsCompact K) :
    ∃ ε R : ℝ, 0 < ε ∧ ε < R ∧ ∀ w ∈ K, |w.re| < R ∧ ε < w.im ∧ w.im < R := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℍ => (w : ℂ)) continuous_coe.continuousOn
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℍ => (w.im)⁻¹)
    (continuous_im.inv₀ fun w => w.im_ne_zero).continuousOn
  have hN0 : 0 < |N| + 1 := by positivity
  refine ⟨(|N| + 1)⁻¹, |M| + 1 + (|N| + 1)⁻¹, by positivity, by linarith [abs_nonneg M], fun w hw => ⟨?_, ?_, ?_⟩⟩
  · have h1 := (Complex.abs_re_le_norm (w : ℂ)).trans (hM w hw)
    have h2 : (0 : ℝ) < (|N| + 1)⁻¹ := by positivity
    rw [coe_re] at h1
    linarith [le_abs_self M]
  · have h1 := hN w hw
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 w.im_pos)] at h1
    refine inv_lt_of_inv_lt₀ w.im_pos ?_
    linarith [le_abs_self N]
  · have h1 := (Complex.abs_im_le_norm (w : ℂ)).trans (hM w hw)
    have h2 : (0 : ℝ) < (|N| + 1)⁻¹ := by positivity
    rw [coe_im] at h1
    linarith [le_abs_self M, le_abs_self w.im]

theorem ftc_zero {a b : ℝ} (hab : a ≤ b) {f f' f'' g g' g'' : ℝ → ℂ} (h0 : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (k0 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (k1 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x) (hc : ContinuousOn f'' (Icc a b)) (kc : ContinuousOn g'' (Icc a b))
    (ha : f a = 0) (ha' : f' a = 0) (hb : f b = 0) (hb' : f' b = 0) :
    ∫ x in Icc a b, (f'' x * g x - f x * g'' x) = 0 := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => f' x * g x - f x * g' x) (f'' x * g x - f x * g'' x) x := by
    intro x hx
    rw [hIcc] at hx
    refine (((h1 x hx).mul (k0 x hx)).sub ((h0 x hx).mul (k1 x hx))).congr_deriv ?_
    ring
  have c0 : ContinuousOn f (Icc a b) := fun x hx => (h0 x hx).continuousAt.continuousWithinAt
  have d0 : ContinuousOn g (Icc a b) := fun x hx => (k0 x hx).continuousAt.continuousWithinAt
  have hci : ContinuousOn (fun x => f'' x * g x - f x * g'' x) (Icc a b) := (hc.mul d0).sub (c0.mul kc)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIcc ▸ hci).intervalIntegrable, ha, ha', hb, hb']
  simp

/-- **Integration by parts on the half plane.** -/
theorem lapE_parts (hA : ContDiffOn ℝ 2 A upper) (hF : ContDiffOn ℝ 2 F upper) {K : Set ℍ} (hK : IsCompact K)
    (h0 : ∀ w : ℍ, w ∉ K → A w = 0) :
    ∫ w : ℍ, ((w.im : ℂ) ^ 2 * lapE A (w.re, w.im)) * F w =
      ∫ w : ℍ, A w * ((w.im : ℂ) ^ 2 * lapE F (w.re, w.im)) := by
  have hA1 : ContDiffOn ℝ 1 A upper := hA.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  obtain ⟨ε, R, hε, hεR, hbox⟩ := exists_box hK
  have hR : 0 < R := hε.trans hεR
  set B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc ε R with hB
  have hBu : B ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => hε.trans_le hp.2.1
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  -- outside `K` the function and its derivatives vanish
  have hz : ∀ (x y : ℝ) (hy : 0 < y), (¬(|x| < R ∧ ε < y ∧ y < R)) →
      A =ᶠ[𝓝 (x + y * Complex.I : ℂ)] fun _ => 0 := by
    intro x y hy hn
    let w : ℍ := ⟨x + y * Complex.I, mem_upper hy⟩
    have hre : w.re = x := by show (x + y * Complex.I : ℂ).re = x; simp
    have him : w.im = y := by show (x + y * Complex.I : ℂ).im = y; simp
    refine eventually_zero hK h0 (w := w) fun hw => hn ?_
    have := hbox w hw
    rwa [hre, him] at this
  have hzx : ∀ (x y : ℝ) (hy : 0 < y), (¬(|x| < R ∧ ε < y ∧ y < R)) →
      A (x + y * Complex.I) = 0 ∧ px A (x, y) = 0 ∧ py A (x, y) = 0 ∧ pxx A (x, y) = 0 ∧ pyy A (x, y) = 0 := by
    intro x y hy hn
    have h := hz x y hy hn
    have hf : fderiv ℝ A =ᶠ[𝓝 (x + y * Complex.I : ℂ)] fun _ => 0 := by
      have := h.fderiv (𝕜 := ℝ)
      refine this.trans (Eventually.of_forall fun z => ?_)
      simp
    refine ⟨h.eq_of_nhds, ?_, ?_, ?_, ?_⟩
    · rw [px_eq hA1 hy, hf.eq_of_nhds]; simp
    · rw [py_eq hA1 hy, hf.eq_of_nhds]; simp
    · rw [pxx_eq hA hy, hf.fderiv_eq]; simp
    · rw [pyy_eq hA hy, hf.fderiv_eq]; simp
  -- the two sides differ by the integral of a divergence over the box
  have cA := continuousOn_pt hA.continuousOn
  have cF := continuousOn_pt hF.continuousOn
  have cX : ContinuousOn (fun p : ℝ × ℝ => pxx A p * F (p.1 + p.2 * Complex.I) -
      A (p.1 + p.2 * Complex.I) * pxx F p) {p | 0 < p.2} :=
    ((continuousOn_pxx hA).mul cF).sub (cA.mul (continuousOn_pxx hF))
  have cY : ContinuousOn (fun p : ℝ × ℝ => pyy A p * F (p.1 + p.2 * Complex.I) -
      A (p.1 + p.2 * Complex.I) * pyy F p) {p | 0 < p.2} :=
    ((continuousOn_pyy hA).mul cF).sub (cA.mul (continuousOn_pyy hF))
  have iX := (cX.mono hBu).integrableOn_compact (μ := volume) hBc
  have iY := (cY.mono hBu).integrableOn_compact (μ := volume) hBc
  have hX : ∫ p in B, (pxx A p * F (p.1 + p.2 * Complex.I) - A (p.1 + p.2 * Complex.I) * pxx F p) = 0 := by
    unfold IntegrableOn at iX
    rw [hB, Measure.volume_eq_prod, ← Measure.prod_restrict] at iX ⊢
    rw [integral_prod_symm _ iX]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy0 : 0 < y := hε.trans_le hy.1
    have hl := hzx (-R) y hy0 (by rw [abs_neg, abs_of_pos hR]; exact fun h => lt_irrefl _ h.1)
    have hr := hzx R y hy0 (by rw [abs_of_pos hR]; exact fun h => lt_irrefl _ h.1)
    exact ftc_zero (by linarith) (f := fun x : ℝ => A (x + y * Complex.I)) (f' := fun x => px A (x, y))
      (f'' := fun x => pxx A (x, y)) (g := fun x : ℝ => F (x + y * Complex.I)) (g' := fun x => px F (x, y))
      (g'' := fun x => pxx F (x, y)) (fun x _ => hasDerivAt_px hA1 hy0 x) (fun x _ => hasDerivAt_pxx hA hy0 x)
      (fun x _ => hasDerivAt_px hF1 hy0 x) (fun x _ => hasDerivAt_pxx hF hy0 x)
      ((continuousOn_pxx hA).comp (by fun_prop) fun x _ => hy0)
      ((continuousOn_pxx hF).comp (by fun_prop) fun x _ => hy0) hl.1 hl.2.1 hr.1 hr.2.1
  have hY : ∫ p in B, (pyy A p * F (p.1 + p.2 * Complex.I) - A (p.1 + p.2 * Complex.I) * pyy F p) = 0 := by
    unfold IntegrableOn at iY
    rw [hB, Measure.volume_eq_prod, ← Measure.prod_restrict] at iY ⊢
    rw [integral_prod _ iY]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    have hl := hzx x ε hε fun h => lt_irrefl _ h.2.1
    have hr := hzx x R hR fun h => lt_irrefl _ h.2.2
    have hp : ∀ y ∈ Icc ε R, 0 < y := fun y hy => hε.trans_le hy.1
    exact ftc_zero hεR.le (f := fun y : ℝ => A (x + y * Complex.I)) (f' := fun y => py A (x, y))
      (f'' := fun y => pyy A (x, y)) (g := fun y : ℝ => F (x + y * Complex.I)) (g' := fun y => py F (x, y))
      (g'' := fun y => pyy F (x, y)) (fun y hy => hasDerivAt_py hA1 (hp y hy) x)
      (fun y hy => hasDerivAt_pyy hA (hp y hy) x)
      (fun y hy => hasDerivAt_py hF1 (hp y hy) x) (fun y hy => hasDerivAt_pyy hF (hp y hy) x)
      ((continuousOn_pyy hA).comp (by fun_prop) fun y hy => hp y hy)
      ((continuousOn_pyy hF).comp (by fun_prop) fun y hy => hp y hy) hl.1 hl.2.2.1 hr.1 hr.2.2.1
  -- each side as an integral over the box
  have side : ∀ G : ℝ × ℝ → ℂ, (∀ p : ℝ × ℝ, 0 < p.2 → p ∉ B → G p = 0) →
      ∫ p in {p : ℝ × ℝ | 0 < p.2}, G p = ∫ p in B, G p := fun G hG =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_lt measurable_const measurable_snd) hBu
      fun p hp => hG p hp.1 hp.2
  have hout : ∀ p : ℝ × ℝ, p ∉ B → ¬(|p.1| < R ∧ ε < p.2 ∧ p.2 < R) := fun p hp h =>
    hp ⟨⟨(abs_lt.1 h.1).1.le, (abs_lt.1 h.1).2.le⟩, h.2.1.le, h.2.2.le⟩
  have L : ∫ w : ℍ, ((w.im : ℂ) ^ 2 * lapE A (w.re, w.im)) * F w =
      ∫ p in B, lapE A p * F (p.1 + p.2 * Complex.I) := by
    refine (integral_halfPlane fun z => ((z.im : ℂ) ^ 2 * lapE A (z.re, z.im)) * F z).trans ?_
    rw [← side]
    · refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun p hp => ?_
      have hp0 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < p.2 from hp).ne'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp
    · intro p hp hpB
      obtain ⟨-, -, -, h1, h2⟩ := hzx p.1 p.2 hp (hout p hpB)
      rw [lapE, h1, h2]; simp
  have Rr : ∫ w : ℍ, A w * ((w.im : ℂ) ^ 2 * lapE F (w.re, w.im)) =
      ∫ p in B, A (p.1 + p.2 * Complex.I) * lapE F p := by
    refine (integral_halfPlane fun z => A z * ((z.im : ℂ) ^ 2 * lapE F (z.re, z.im))).trans ?_
    rw [← side]
    · refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun p hp => ?_
      have hp0 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < p.2 from hp).ne'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp
    · intro p hp hpB
      rw [(hzx p.1 p.2 hp (hout p hpB)).1, zero_mul]
  have cL : ContinuousOn (fun p => lapE A p * F (p.1 + p.2 * Complex.I)) {p : ℝ × ℝ | 0 < p.2} :=
    ((continuousOn_pxx hA).add (continuousOn_pyy hA)).mul cF
  have cR : ContinuousOn (fun p => A (p.1 + p.2 * Complex.I) * lapE F p) {p : ℝ × ℝ | 0 < p.2} :=
    cA.mul ((continuousOn_pxx hF).add (continuousOn_pyy hF))
  rw [L, Rr, ← sub_eq_zero, ← integral_sub ((cL.mono hBu).integrableOn_compact hBc)
    ((cR.mono hBu).integrableOn_compact hBc)]
  have hs := integral_add iX iY
  rw [hX, hY, add_zero] at hs
  rw [← hs]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [lapE]
  ring

end

end RH.BilliardBound
