import Vendor.Whole.Dec26.DiracTwistor.AngularKernel
import Vendor.Whole.Dec26.DiracTwistor.AngularValues

/-!
# A limit of polynomial pairs that solves the equation is a true solution

If polynomial pairs `sₙ` converge to `S` in the space of square-integrable pairs and `T sₙ → ℓ S + (spin and mass) S`, then `S` has a representative that is differentiable between the poles, solves the two angular equations
with spin and mass, and is bounded (`limit_is_solution`). The pointwise values come from the integrals from the two poles (`solFrom`); the derivative from the integrals themselves; the bound near each pole from the size of the
vector, and at the far pole from the other component.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-! ## The integral from the pole, for a square-integrable function -/

/-- The solution of the first-order equation with the source `h/√sin`, from the pole `θ = 0`. -/
def solFrom (m : ℕ) (h : One) (θ : ℝ) : ℂ := (∫ t in (0 : ℝ)..θ, -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) / (fac m θ : ℂ)

theorem solFrom_eq (m : ℕ) (h : One) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : solFrom m h θ = ⟪poleVec m hθ, h⟫_ℂ / (fac m θ : ℂ) := by rw [solFrom, poleVec_inner]

theorem facC_ne (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : (fac m θ : ℂ) ≠ 0 := by exact_mod_cast (fac_pos m hθ).ne'

theorem solFrom_continuous (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : Continuous fun h : One => solFrom m h θ := by
  simp only [solFrom_eq m _ hθ]
  fun_prop

/-- Up to the equator it is no larger than its source. -/
theorem solFrom_near (m : ℕ) (h : One) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (h2 : θ ≤ Real.pi / 2) : ‖solFrom m h θ‖ ≤ ‖h‖ := by
  rw [solFrom_eq m h hθ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fac_pos m hθ), div_le_iff₀ (fac_pos m hθ), mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (poleVec_norm m hθ h2) (norm_nonneg _))

theorem pole_integrable (m : ℕ) (h : One) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : IntegrableOn (fun t => -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) (Ioo 0 θ) := by
  have sub : Ioo 0 θ ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  have hi : IntegrableOn (fun t => h t) (Ioo 0 θ) := ((Lp.memLp h).integrable one_le_two : Integrable _ angν).mono_measure (Measure.restrict_mono sub le_rfl)
  obtain ⟨y1, y2⟩ := half_pos hθ
  refine (hi.const_mul (-Complex.I)).mul_bdd (c := √(1 / (2 * Real.cos (θ / 2) ^ (2 * m + 1)))) ?_ ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
  · exact ((Complex.continuous_ofReal.comp_continuousOn (fac_div_cont m)).mono sub).aestronglyMeasurable measurableSet_Ioo
  · rw [Complex.norm_real, Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [fac_div_sq m (sub ht)]
    exact fac_sq_le m ht hθ.2

theorem solFrom_cont (m : ℕ) (h : One) : ContinuousOn (solFrom m h) (Ioo 0 Real.pi) := by
  intro θ hθ
  have hb : (θ + Real.pi) / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hi : IntegrableOn (fun t => -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) (uIcc 0 ((θ + Real.pi) / 2)) := by
    rw [uIcc_of_le hb.1.le, integrableOn_Icc_iff_integrableOn_Ioo]
    exact pole_integrable m h hb
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hb.1.le] at hc
  have hn : ContinuousAt (fun x => ∫ t in (0 : ℝ)..x, -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) θ := hc.continuousAt (Icc_mem_nhds hθ.1 (by linarith [hθ.2]))
  exact (hn.div (Complex.continuous_ofReal.continuousAt.comp (fac_deriv m hθ).continuousAt) (facC_ne m hθ)).continuousWithinAt

/-- With a continuous source `G`, `h = √sin · G`: the integral with the plain factor. -/
theorem solFrom_source (m : ℕ) {h : One} {G : ℝ → ℂ} (hae : ∀ᵐ t ∂angν, h t = ((√(Real.sin t) : ℝ) : ℂ) * G t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < Real.pi) :
    ∫ t in x..y, -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ) = ∫ t in x..y, -Complex.I * G t * (fac m t : ℂ) := by
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have sub : Ioo x y ⊆ Ioo 0 Real.pi := fun t ht => ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hae, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have hs : ((√(Real.sin t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (Real.sin_pos_of_mem_Ioo (sub ht))).ne'
  rw [h1]
  push_cast
  field_simp

/-- **It solves the first-order equation** wherever the source is continuous. -/
theorem solFrom_deriv (m : ℕ) {h : One} {G : ℝ → ℂ} (hG : ContinuousOn G (Ioo 0 Real.pi)) (hae : ∀ᵐ t ∂angν, h t = ((√(Real.sin t) : ℝ) : ℂ) * G t) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (solFrom m h) (-Complex.I * G θ - (((m + 1 / 2) / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * solFrom m h θ) θ := by
  have hφc : ContinuousOn (fun t => -Complex.I * G t * (fac m t : ℂ)) (Ioo 0 Real.pi) := (continuousOn_const.mul hG).mul (Complex.continuous_ofReal.comp_continuousOn (fac_cont m))
  have hint : IntervalIntegrable (fun t => -Complex.I * G t * (fac m t : ℂ)) volume 0 θ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.1.le]
    refine (pole_integrable m h hθ).congr ?_
    have sub : Ioo 0 θ ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hae, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have hs : ((√(Real.sin t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (Real.sin_pos_of_mem_Ioo (sub ht))).ne'
    rw [h1]; push_cast; field_simp
  have hF := intervalIntegral.integral_hasDerivAt_right hint (hφc.stronglyMeasurableAtFilter isOpen_Ioo θ hθ) (hφc.continuousAt (isOpen_Ioo.mem_nhds hθ))
  have hd := hF.fun_div (fac_deriv m hθ).ofReal_comp (facC_ne m hθ)
  have e : solFrom m h =ᶠ[𝓝 θ] fun x => (∫ t in (0 : ℝ)..x, -Complex.I * G t * (fac m t : ℂ)) / (fac m x : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    rw [solFrom, solFrom_source m hae le_rfl hx.1.le hx.2]
  refine (hd.congr_of_eventuallyEq e).congr_deriv ?_
  rw [solFrom, solFrom_source m hae le_rfl hθ.1.le hθ.2]
  have h0 := facC_ne m hθ
  push_cast
  push_cast at h0
  field_simp

/-- **Beyond the equator** it is no larger than its value there and the integral of its source. -/
theorem solFrom_far (m : ℕ) {h : One} {G : ℝ → ℂ} (hae : ∀ᵐ t ∂angν, h t = ((√(Real.sin t) : ℝ) : ℂ) * G t) (hG : IntegrableOn G (Ioo (Real.pi / 2) Real.pi)) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (h2 : Real.pi / 2 ≤ θ) : ‖solFrom m h θ‖ ≤ ‖h‖ + ∫ t in Ioo (Real.pi / 2) Real.pi, ‖G t‖ := by
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf := fac_pos m hθ
  have hN0 : 0 ≤ ∫ t in Ioo (Real.pi / 2) Real.pi, ‖G t‖ := integral_nonneg fun _ => norm_nonneg _
  have int : ∀ {x : ℝ}, x ∈ Ioo 0 Real.pi → IntervalIntegrable (fun t => -Complex.I * h t * ((fac m t / √(Real.sin t) : ℝ) : ℂ)) volume 0 x := fun {x} hx => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]; exact pole_integrable m h hx
  have split := intervalIntegral.integral_add_adjacent_intervals (int hmid) ((int hmid).symm.trans (int hθ))
  have e1 : solFrom m h θ * (fac m θ : ℂ) = solFrom m h (Real.pi / 2) * (fac m (Real.pi / 2) : ℂ) + ∫ t in (Real.pi / 2)..θ, -Complex.I * G t * (fac m t : ℂ) := by
    rw [solFrom, solFrom, div_mul_cancel₀ _ (facC_ne m hθ), div_mul_cancel₀ _ (facC_ne m hmid), ← split, solFrom_source m hae hmid.1.le h2 hθ.2]
  have sub : Ioo (Real.pi / 2) θ ⊆ Ioo (Real.pi / 2) Real.pi := fun t ht => ⟨ht.1, ht.2.trans hθ.2⟩
  have e2 : ‖∫ t in (Real.pi / 2)..θ, -Complex.I * G t * (fac m t : ℂ)‖ ≤ fac m θ * ∫ t in Ioo (Real.pi / 2) Real.pi, ‖G t‖ := by
    rw [intervalIntegral.integral_of_le h2, integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_of_norm_le ((hG.mono_set sub).norm.const_mul (fac m θ)) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))).trans ?_
    · have ht' : t ∈ Ioo 0 Real.pi := ⟨hmid.1.trans ht.1, ht.2.trans hθ.2⟩
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fac_pos m ht'), mul_comm]
      exact mul_le_mul_of_nonneg_right (fac_mono m ht' hθ ht.2.le) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hG.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ sub)) hf.le
  have e3 : ‖solFrom m h (Real.pi / 2) * (fac m (Real.pi / 2) : ℂ)‖ ≤ fac m θ * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fac_pos m hmid), mul_comm]
    exact mul_le_mul (fac_mono m hmid hθ h2) (solFrom_near m h hmid le_rfl) (norm_nonneg _) hf.le
  have e4 : ‖solFrom m h θ‖ * fac m θ ≤ (‖h‖ + ∫ t in Ioo (Real.pi / 2) Real.pi, ‖G t‖) * fac m θ := by
    have := congrArg norm e1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf] at this
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith
  exact le_of_mul_le_mul_right e4 hf

/-! ## Components and the reflection -/

/-- A component of a pair. -/
def part (i : Fin 2) : Lp Two 2 angν →L[ℂ] One := (EuclideanSpace.proj i : Two →L[ℂ] ℂ).compLpL 2 angν

theorem part_ae (i : Fin 2) (h : Lp Two 2 angν) : ∀ᵐ t ∂angν, part i h t = (h t) i := ContinuousLinearMap.coeFn_compLpL _ h

theorem flip_mp : MeasurePreserving (fun t : ℝ => Real.pi - t) angν angν := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi).restrict_preimage (s := Ioo 0 Real.pi) measurableSet_Ioo
  have e : (fun t : ℝ => Real.pi - t) ⁻¹' Ioo 0 Real.pi = Ioo 0 Real.pi := by ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [e] at h

/-- The reflection `θ ↦ π − θ` on square-integrable functions. -/
def flipL : One →L[ℂ] One := (Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => Real.pi - t) flip_mp).toContinuousLinearMap

theorem flipL_ae (h : One) : ∀ᵐ t ∂angν, flipL h t = h (Real.pi - t) := Lp.coeFn_compMeasurePreserving h flip_mp

variable {u v g₁ g₂ : ℝ → ℂ}

theorem vec_part {u v : ℝ → ℂ} (hm : MemLp (vec u v) 2 angν) : (∀ᵐ t ∂angν, part 0 hm.toLp t = ((√(Real.sin t) : ℝ) : ℂ) * u t) ∧ ∀ᵐ t ∂angν, part 1 hm.toLp t = ((√(Real.sin t) : ℝ) : ℂ) * v t := by
  constructor
  · filter_upwards [part_ae 0 hm.toLp, hm.coeFn_toLp] with t h1 h2
    rw [h1, h2]; simp [vec]
  · filter_upwards [part_ae 1 hm.toLp, hm.coeFn_toLp] with t h1 h2
    rw [h1, h2]; simp [vec]

/-- For a bounded pair the components are the integrals from the two poles. -/
theorem Pair.sol {m : ℕ} (h : Pair (m + 1 / 2) u v g₁ g₂) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : v θ = solFrom m (part 0 h.memR.toLp) θ := by
  rw [solFrom, solFrom_source m (vec_part h.memR).1 le_rfl hθ.1.le hθ.2, ← h.from_pole hθ, mul_div_assoc, div_self (facC_ne m hθ), mul_one]

theorem Pair.sol' {m : ℕ} (h : Pair (m + 1 / 2) u v g₁ g₂) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : u θ = solFrom m (-flipL (part 1 h.memR.toLp)) (Real.pi - θ) := by
  have hr : Real.pi - θ ∈ Ioo 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h1 := h.mirror.sol hr
  simp only [sub_sub_cancel] at h1
  rw [h1]
  congr 1
  refine Lp.ext ?_
  filter_upwards [(vec_part h.mirror.memR).1, Lp.coeFn_neg (flipL (part 1 h.memR.toLp)), flipL_ae (part 1 h.memR.toLp), flip_mp.quasiMeasurePreserving.ae (vec_part h.memR).2] with t e1 e2 e3 e4
  rw [e1, e2, Pi.neg_apply, e3, e4, Real.sin_pi_sub]
  ring

/-! ## The spin and the mass as an operator -/

/-- The matrix of the spin of the hole and the mass of the electron at one angle. -/
def spinMat (a w μ θ : ℝ) (g : Two) : Two :=
  !₂[((μ * a * Real.cos θ : ℝ) : ℂ) * g 0 + Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ) * g 1, -(((μ * a * Real.cos θ : ℝ) : ℂ) * g 1) - Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ) * g 0]

variable (a w μ : ℝ)

theorem spinMat_cont : Continuous fun p : ℝ × Two => spinMat a w μ p.1 p.2 := by
  have h0 : ∀ i : Fin 2, Continuous fun p : ℝ × Two => p.2 i := fun i => (EuclideanSpace.proj i : Two →L[ℂ] ℂ).continuous.comp continuous_snd
  have h1 : Continuous fun p : ℝ × Two => ((μ * a * Real.cos p.1 : ℝ) : ℂ) := by fun_prop
  have h2 : Continuous fun p : ℝ × Two => Complex.I * ((a * w * Real.sin p.1 : ℝ) : ℂ) := by fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (h1.mul (h0 0)).add (h2.mul (h0 1))
  · exact ((h1.mul (h0 1)).neg).sub (h2.mul (h0 0))

theorem spinMat_norm (θ : ℝ) (g : Two) : ‖spinMat a w μ θ g‖ ≤ max |a * w| |a * μ| * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (norm_nonneg _))
  have h := spin_size a w μ (fun _ => g 0) (fun _ => g 1) θ
  have e1 : ‖spinMat a w μ θ g‖ ^ 2 = Complex.normSq (spin₁ a w μ (fun _ => g 0) (fun _ => g 1) θ) + Complex.normSq (spin₂ a w μ (fun _ => g 0) (fun _ => g 1) θ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; rfl
  have e2 : ‖g‖ ^ 2 = Complex.normSq (g 0) + Complex.normSq (g 1) := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [mul_pow, e1, h, e2]
  exact mul_le_mul_of_nonneg_right (spin_factor a w μ θ) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem spinMat_symm (θ : ℝ) (g h : Two) : ⟪spinMat a w μ θ g, h⟫_ℂ = ⟪g, spinMat a w μ θ h⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [spinMat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem spinMat_mem (h : Lp Two 2 angν) : MemLp (fun θ => spinMat a w μ θ (h θ)) 2 angν := by
  have hc := spinMat_cont a w μ
  have hn := fun θ => spinMat_norm a w μ θ (h θ)
  generalize spinMat a w μ = M at hc hn ⊢
  have h1 : AEStronglyMeasurable (fun θ : ℝ => ((θ, h θ) : ℝ × Two)) angν := AEStronglyMeasurable.prodMk continuous_id.aestronglyMeasurable (Lp.aestronglyMeasurable h)
  exact MemLp.of_le_mul (Lp.memLp h) (hc.comp_aestronglyMeasurable h1) (ae_of_all _ hn)

/-- **The spin and the mass, as one bounded operator** on square-integrable pairs. -/
def spinOp : Lp Two 2 angν →L[ℂ] Lp Two 2 angν :=
  LinearMap.mkContinuous
    { toFun := fun h => (spinMat_mem a w μ h).toLp
      map_add' := fun h k => by
        refine Lp.ext ?_
        filter_upwards [(spinMat_mem a w μ (h + k)).coeFn_toLp, (spinMat_mem a w μ h).coeFn_toLp, (spinMat_mem a w μ k).coeFn_toLp, Lp.coeFn_add h k,
          Lp.coeFn_add ((spinMat_mem a w μ h).toLp (fun θ => spinMat a w μ θ (h θ))) ((spinMat_mem a w μ k).toLp (fun θ => spinMat a w μ θ (k θ)))] with t e1 e2 e3 e4 e5
        rw [e1, e5, Pi.add_apply, e2, e3, e4]
        ext i; fin_cases i <;> simp [spinMat] <;> ring
      map_smul' := fun c h => by
        refine Lp.ext ?_
        filter_upwards [(spinMat_mem a w μ (c • h)).coeFn_toLp, (spinMat_mem a w μ h).coeFn_toLp, Lp.coeFn_smul c h, Lp.coeFn_smul c ((spinMat_mem a w μ h).toLp (fun θ => spinMat a w μ θ (h θ)))] with t e1 e2 e3 e4
        rw [RingHom.id_apply, e1, e4, Pi.smul_apply, e2, e3]
        ext i; fin_cases i <;> simp [spinMat] <;> ring }
    (max |a * w| |a * μ|) fun h => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(spinMat_mem a w μ h).coeFn_toLp] with t e1
      show ‖((spinMat_mem a w μ h).toLp (fun θ => spinMat a w μ θ (h θ)) : Lp Two 2 angν) t‖ ≤ _
      rw [e1]
      exact spinMat_norm a w μ t (h t)

theorem spinOp_ae (h : Lp Two 2 angν) : ∀ᵐ t ∂angν, spinOp a w μ h t = spinMat a w μ t (h t) := (spinMat_mem a w μ h).coeFn_toLp

theorem spinOp_norm (h : Lp Two 2 angν) : ‖spinOp a w μ h‖ ≤ max |a * w| |a * μ| * ‖h‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [spinOp_ae a w μ h] with t e1
  rw [e1]
  exact spinMat_norm a w μ t (h t)

theorem spinOp_symm (h k : Lp Two 2 angν) : ⟪spinOp a w μ h, k⟫_ℂ = ⟪h, spinOp a w μ k⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spinOp_ae a w μ h, spinOp_ae a w μ k] with t e1 e2
  rw [e1, e2, spinMat_symm]

end RH.DiracTwistor
