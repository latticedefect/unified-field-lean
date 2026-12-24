import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Vendor.Whole.Dec22.HartnollAdelic.WaveL

/-!
# Point-pair kernels on the half plane and their transform

For a continuous `k` that vanishes from `R` on and `u(z, w) = |z − w|²/(Im z · Im w)`:

* `opk k F z = ∫ F(w) k(u(z, w))` over the half plane; `opk_smul`: it commutes with the real matrices of positive determinant.
* `abel k t = ∫ k(ξ² + 4 sinh²(t/2)) dξ` and `hsel k s = ∫ abel k t · e^{(s − ½)t} dt`.
* `opk_im_cpow`: `(Im w)^s` is an eigenfunction with eigenvalue `hsel k s`.

On the proof path: the sum of `k(u(z, γz))` over the reflection group of the table is the kernel whose trace is both the sum over the
waves and the sum over the closed orbits; `hsel` is its eigenvalue and `abel` the weight of an orbit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

/-! ## The area in coordinates -/

/-- The half plane in the plane of pairs. -/
def upP : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem isOpen_upP : IsOpen upP := isOpen_lt continuous_const continuous_snd

theorem upP_eq : upP = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp [upP]

/-- The coordinates. -/
def crd (w : ℍ) : ℝ × ℝ := (w.re, w.im)

theorem continuous_crd : Continuous crd := continuous_re.prodMk continuous_im

theorem measurableEmbedding_crd : MeasurableEmbedding crd :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp measurableEmbedding_coe

theorem mp_crd : MeasurePreserving crd ((volume : Measure ℂ).comap UpperHalfPlane.coe) ((volume : Measure (ℝ × ℝ)).restrict upP) := by
  have h1 : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have h2 := Complex.volume_preserving_equiv_real_prod.restrict_preimage isOpen_upP.measurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' upP = range UpperHalfPlane.coe := by
    ext z
    constructor
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨w, rfl⟩; exact w.im_pos
  rw [e] at h2
  exact h2.comp h1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dens_eq (w : ℍ) (x : E) : ((1 / NNReal.mk w.im w.im_pos.le : NNReal) ^ 2) • x = ((crd w).2 ^ 2)⁻¹ • x := by
  rw [NNReal.smul_def]
  congr 1
  simp [crd]

theorem measurable_dens : Measurable fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  exact (measurable_const.div h0).pow_const 2

/-- **The integral over the half plane**: `∫ G dx dy/y²`. -/
theorem integral_H (G : ℝ × ℝ → E) : ∫ w : ℍ, G (crd w) = ∫ p in upP, (p.2 ^ 2)⁻¹ • G p := by
  rw [volume_def, integral_withDensity_eq_integral_smul measurable_dens, ← mp_crd.integral_comp measurableEmbedding_crd]
  exact integral_congr_ae (ae_of_all _ fun w => dens_eq w _)

theorem integrable_H (G : ℝ × ℝ → E) : Integrable (fun w : ℍ => G (crd w)) ↔ IntegrableOn (fun p => (p.2 ^ 2)⁻¹ • G p) upP := by
  rw [volume_def, integrable_withDensity_iff_integrable_smul measurable_dens, IntegrableOn, ← mp_crd.integrable_comp_emb measurableEmbedding_crd]
  exact integrable_congr (ae_of_all _ fun w => dens_eq w _)

/-- `∫₀^∞ φ(y) dy = ∫ eᵗ φ(eᵗ) dt`. -/
theorem integral_Ioi_exp (φ : ℝ → E) : ∫ y in Ioi (0 : ℝ), φ y = ∫ t : ℝ, Real.exp t • φ (Real.exp t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn φ
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  simp only [abs_of_pos (Real.exp_pos _)]

/-- The integral over the half plane along the horocycles `y = eᵗ`, `x = e^{t/2} ξ`. -/
theorem integral_H_exp [CompleteSpace E] (G : ℝ × ℝ → E) (hG : Integrable fun w : ℍ => G (crd w)) :
    ∫ w : ℍ, G (crd w) = ∫ t : ℝ, Real.exp (-t / 2) • ∫ ξ : ℝ, G (Real.exp (t / 2) * ξ, Real.exp t) := by
  have h1 := (integrable_H G).1 hG
  rw [integral_H, upP_eq, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  rw [upP_eq, Measure.volume_eq_prod] at h1
  have h3 : IntegrableOn (fun z : ℝ × ℝ => (z.swap.2 ^ 2)⁻¹ • G z.swap) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    h1.swap
  rw [setIntegral_prod _ h3]
  simp only [Prod.swap, setIntegral_univ]
  rw [integral_Ioi_exp]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [integral_smul, smul_smul]
  have h2 := Measure.integral_comp_mul_left (fun x : ℝ => G (x, Real.exp t)) (Real.exp (t / 2))
  rw [h2, smul_smul, abs_of_pos (inv_pos.2 (Real.exp_pos _))]
  congr 1
  rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1; push_cast; ring

/-! ## Profiles and their operators -/

/-- `k` is continuous and vanishes from `R` on. -/
structure Prf (k : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous k
  zero : ∀ u, R ≤ u → k u = 0

/-- `u ≥ d²`. -/
theorem sq_dist_le_uu (z w : ℍ) : dist z w ^ 2 ≤ uu z w := by
  have h1 : dist z w / 2 ≤ Real.sinh (dist z w / 2) := Real.self_le_sinh_iff.2 (by have := dist_nonneg (x := z) (y := w); linarith)
  have h2 := Real.cosh_two_mul (dist z w / 2)
  have h3 := Real.cosh_sq (dist z w / 2)
  rw [show 2 * (dist z w / 2) = dist z w by ring] at h2
  have h0 := dist_nonneg (x := z) (y := w)
  rw [uu_cosh, h2]
  nlinarith

/-- The radius of the kernel. -/
def rad (R : ℝ) : ℝ := |R| + 1

theorem Prf.zero_of_dist {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) {z w : ℍ} (hd : rad R < dist z w) : k (uu z w) = 0 := by
  refine h.zero _ (le_trans ?_ (sq_dist_le_uu z w))
  have h1 := le_abs_self R
  have h2 := abs_nonneg R
  unfold rad at hd
  nlinarith

theorem Prf.bounded {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, 0 ≤ u → |k u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn h.cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u hu => ?_⟩
  rcases le_or_gt R u with h1 | h1
  · rw [h.zero u h1, abs_zero]; exact le_max_right _ _
  · exact (hM u ⟨hu, h1.le⟩).trans (le_max_left _ _)

/-- The operator with the kernel `k(u(z, w))`. -/
def opk (k : ℝ → ℝ) (F : ℍ → ℂ) (z : ℍ) : ℂ := ∫ w : ℍ, F w * (k (uu z w) : ℂ)

theorem Prf.continuous_right {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (z : ℍ) : Continuous fun w : ℍ => (k (uu z w) : ℂ) :=
  Complex.continuous_ofReal.comp (h.cont.comp (continuous_uu.comp (continuous_const.prodMk continuous_id)))

theorem Prf.integrable {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) {F : ℍ → ℂ} (hF : Continuous F) (z : ℍ) :
    Integrable fun w : ℍ => F w * (k (uu z w) : ℂ) := by
  refine (hF.mul (h.continuous_right z)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall z (rad R)) fun w hw => ?_
  rw [Metric.mem_closedBall, not_le, dist_comm] at hw
  show F w * (k (uu z w) : ℂ) = 0
  rw [h.zero_of_dist hw]; simp

/-- **The operator commutes with the isometries.** -/
theorem opk_smul (k : ℝ → ℝ) (F : ℍ → ℂ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℍ) :
    opk k (fun w => F (g • w)) z = opk k F (g • z) := by
  rw [opk, opk, ← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w * (k (uu (g • z : ℍ) w) : ℂ)) (g := g)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [WaveBasis.uu_gl hg]

theorem opk_const_mul (k : ℝ → ℝ) (c : ℂ) (F : ℍ → ℂ) (z : ℍ) : opk k (fun w => c * F w) z = c * opk k F z := by
  rw [opk, opk, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only; ring)

/-! ## The transform -/

/-- The integral of the kernel along a horocycle. -/
def abel (k : ℝ → ℝ) (t : ℝ) : ℝ := ∫ ξ : ℝ, k (ξ ^ 2 + 4 * Real.sinh (t / 2) ^ 2)

/-- **The transform of the kernel**: `∫ abel k t · e^{(s − ½)t} dt`. -/
def hsel (k : ℝ → ℝ) (s : ℂ) : ℂ := ∫ t : ℝ, (abel k t : ℂ) * Complex.exp ((s - 1 / 2) * t)

/-- The matrix `w ↦ y w + x`. -/
def affM (x y : ℝ) (hy : 0 < y) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![y, x; 0, 1] (by simp [hy.ne'])

theorem affM_det (x y : ℝ) (hy : 0 < y) : 0 < (affM x y hy).det.val := by
  simp [affM, Matrix.GeneralLinearGroup.mkOfDetNeZero, hy]

theorem affM_coe (x y : ℝ) (hy : 0 < y) (w : ℍ) : ((affM x y hy • w : ℍ) : ℂ) = y * w + x := by
  rw [coe_smul_of_det_pos (affM_det x y hy)]
  simp [num, denom, affM, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem affM_im (x y : ℝ) (hy : 0 < y) (w : ℍ) : (affM x y hy • w : ℍ).im = y * w.im := by
  rw [← coe_im, affM_coe]; simp

theorem affM_re (x y : ℝ) (hy : 0 < y) (w : ℍ) : (affM x y hy • w : ℍ).re = y * w.re + x := by
  rw [← coe_re, affM_coe]; simp

theorem affM_I (z : ℍ) : affM z.re z.im z.im_pos • I = z := by
  ext1
  rw [affM_coe]
  apply Complex.ext <;> simp

theorem uu_I (w : ℍ) : uu I w = ((crd w).1 ^ 2 + ((crd w).2 - 1) ^ 2) / (crd w).2 := by
  simp only [uu, crd, Complex.normSq_apply, coe_I, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, coe_re, coe_im]
  ring

theorem uu_exp (t ξ : ℝ) : ((Real.exp (t / 2) * ξ) ^ 2 + (Real.exp t - 1) ^ 2) / Real.exp t = ξ ^ 2 + 4 * Real.sinh (t / 2) ^ 2 := by
  have h1 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := Real.exp_pos (t / 2)
  rw [Real.sinh_eq, Real.exp_neg, h1]
  field_simp; ring

theorem continuous_im_cpow (s : ℂ) : Continuous fun w : ℍ => (w.im : ℂ) ^ s := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact ContinuousAt.comp (g := fun x : ℝ => (x : ℂ) ^ s) (Complex.continuousAt_ofReal_cpow_const w.im s (Or.inr w.im_pos.ne'))
    continuous_im.continuousAt

theorem opk_I_cpow {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (s : ℂ) : opk k (fun w => (w.im : ℂ) ^ s) I = hsel k s := by
  set G : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) ^ s * (k ((p.1 ^ 2 + (p.2 - 1) ^ 2) / p.2) : ℂ) with hG
  have e : (fun w : ℍ => (w.im : ℂ) ^ s * (k (uu I w) : ℂ)) = fun w => G (crd w) := by
    funext w; rw [uu_I]; rfl
  have hi : Integrable fun w : ℍ => G (crd w) := by rw [← e]; exact h.integrable (continuous_im_cpow s) I
  rw [opk, e, integral_H_exp G hi, hsel]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hG, uu_exp]
  rw [integral_const_mul, integral_complex_ofReal, abel, Complex.real_smul]
  have e1 : ((Real.exp t : ℝ) : ℂ) ^ s = Complex.exp (t * s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'), ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  rw [e1, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2; push_cast; ring

/-- **`(Im w)^s` is an eigenfunction**, with eigenvalue `hsel k s`. -/
theorem opk_im_cpow {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (s : ℂ) (z : ℍ) :
    opk k (fun w => (w.im : ℂ) ^ s) z = hsel k s * (z.im : ℂ) ^ s := by
  have h1 := opk_smul k (fun w => (w.im : ℂ) ^ s) (affM_det z.re z.im z.im_pos) I
  rw [affM_I] at h1
  have e : (fun w : ℍ => ((affM z.re z.im z.im_pos • w : ℍ).im : ℂ) ^ s) = fun w => (z.im : ℂ) ^ s * (w.im : ℂ) ^ s := by
    funext w
    rw [affM_im]; push_cast
    exact Complex.mul_cpow_ofReal_nonneg z.im_pos.le w.im_pos.le s
  rw [← h1, e, opk_const_mul, opk_I_cpow h, mul_comm]

end RH.GravityLaw.ClassicalLimit
