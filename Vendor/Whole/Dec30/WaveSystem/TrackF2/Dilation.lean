import Vendor.Whole.Dec30.WaveSystem.TrackF2.FourierShift

/-!
# Wave system, layer L3, Track F2, module 3: the dilation unitary of `L²(ℝ)`

**Tree hits used by name** (found-table in module 1).
* Track B: `L2R`, `transl`, `coeFn_transl`, `ae_eq_comp_sub`. Track E1: `norm_sq_Lp`. Module 1: `chr`, `modL2`,
  `coeFn_modL2`.
* Mathlib: `Real.map_volume_mul_left` (`map (c·) volume = |c⁻¹| • volume`), `MemLp.smul_measure`,
  `MemLp.comp_measurePreserving`, `Measure.integral_comp_mul_left`, `ae_smul_measure`.

**Here.** For `c > 0`:
* **`dil c : L²(ℝ) ≃ₗᵢ L²(ℝ)`**, `(dil c f)(x) = √c · f(cx)` (`coeFn_dil`, `norm_dil`); `dil_dil`: `dil c ∘ dil d = dil (cd)`.
* **`dil_modL2`**: `dil c ∘ modL2 τ = modL2 (cτ) ∘ dil c`; **`dil_transl`**: `dil c ∘ transl s = transl (s/c) ∘ dil c`.

Used in module 5 to absorb the `2π` of Mathlib's Fourier normalisation, so that the wave group becomes `transl τ` exactly.

**What is not here.** The Fourier transform of a dilation (not needed: the translation representation is built as
`FT ∘ dil 2π`, and `dil` commutes with modulation pointwise).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real

open RH.WaveSystem.TrackB (L2R transl coeFn_transl)

/-- `√c` as a complex number. -/
def sqc (c : ℝ) : ℂ := ((Real.sqrt c : ℝ) : ℂ)

theorem norm_sqc_sq {c : ℝ} (hc : 0 ≤ c) : ‖sqc c‖ ^ 2 = c := by
  rw [sqc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc]

theorem sqc_mul {c d : ℝ} (hc : 0 ≤ c) : sqc c * sqc d = sqc (c * d) := by
  rw [sqc, sqc, sqc, ← Complex.ofReal_mul, Real.sqrt_mul hc]

theorem mp_mul {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : ℝ => c * x) volume (ENNReal.ofReal |c⁻¹| • volume) :=
  ⟨measurable_const_mul c, Real.map_volume_mul_left hc.ne'⟩

/-- An almost-everywhere statement pulls back along `x ↦ cx`. -/
theorem ae_comp_mul {c : ℝ} (hc : 0 < c) {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p (c * x) :=
  (mp_mul hc).quasiMeasurePreserving.ae (Measure.ae_smul_measure h _)

theorem memLp_dil {c : ℝ} (hc : 0 < c) (f : L2R) : MemLp (fun x => sqc c * f (c * x)) 2 volume :=
  (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (mp_mul hc)).const_mul (sqc c)

theorem dil_add_aux {c : ℝ} (hc : 0 < c) (f g : L2R) :
    (memLp_dil hc (f + g)).toLp _ = (memLp_dil hc f).toLp _ + (memLp_dil hc g).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_dil hc (f + g)).coeFn_toLp, (memLp_dil hc f).coeFn_toLp, (memLp_dil hc g).coeFn_toLp,
    Lp.coeFn_add ((memLp_dil hc f).toLp _) ((memLp_dil hc g).toLp _), ae_comp_mul hc (Lp.coeFn_add f g)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]

theorem dil_smul_aux {c : ℝ} (hc : 0 < c) (a : ℂ) (f : L2R) :
    (memLp_dil hc (a • f)).toLp _ = a • (memLp_dil hc f).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_dil hc (a • f)).coeFn_toLp, (memLp_dil hc f).coeFn_toLp,
    Lp.coeFn_smul a ((memLp_dil hc f).toLp _), ae_comp_mul hc (Lp.coeFn_smul a f)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem norm_dil_aux {c : ℝ} (hc : 0 < c) (f : L2R) : ‖(memLp_dil hc f).toLp _‖ = ‖f‖ := by
  have h : ‖(memLp_dil hc f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [TrackE1.norm_sq_Lp, TrackE1.norm_sq_Lp]
    have h1 : ∫ x, ‖((memLp_dil hc f).toLp _ : L2R) x‖ ^ 2 = ∫ x, c * ‖f (c * x)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_dil hc f).coeFn_toLp] with x hx
      rw [hx, norm_mul, mul_pow, norm_sqc_sq hc.le]
    rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun y => ‖f y‖ ^ 2) c,
      abs_of_pos (inv_pos.2 hc), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The dilation as a linear isometry. -/
def dilIso (c : ℝ) (hc : 0 < c) : L2R →ₗᵢ[ℂ] L2R where
  toFun f := (memLp_dil hc f).toLp _
  map_add' := dil_add_aux hc
  map_smul' a f := dil_smul_aux hc a f
  norm_map' := norm_dil_aux hc

theorem coeFn_dilIso {c : ℝ} (hc : 0 < c) (f : L2R) :
    (dilIso c hc f : ℝ → ℂ) =ᵐ[volume] fun x => sqc c * f (c * x) :=
  (memLp_dil hc f).coeFn_toLp

theorem dilIso_dilIso {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (f : L2R) :
    dilIso c hc (dilIso d hd f) = dilIso (c * d) (mul_pos hc hd) f := by
  apply Lp.ext
  filter_upwards [coeFn_dilIso hc (dilIso d hd f), ae_comp_mul hc (coeFn_dilIso hd f),
    coeFn_dilIso (mul_pos hc hd) f] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, sqc_mul hc.le]
  congr 2
  ring

theorem dilIso_one (f : L2R) : dilIso 1 one_pos f = f := by
  apply Lp.ext
  filter_upwards [coeFn_dilIso one_pos f] with x hx
  rw [hx, sqc, Real.sqrt_one, Complex.ofReal_one, one_mul, one_mul]

theorem dilIso_eq_one {a : ℝ} (ha : 0 < a) (h : a = 1) (f : L2R) : dilIso a ha f = f := by
  subst h
  exact dilIso_one f

/-- **The dilation unitary**: `(dil c f)(x) = √c · f(cx)` for `c > 0`. -/
def dil (c : ℝ) (hc : 0 < c) : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective (dilIso c hc) fun f =>
    ⟨dilIso c⁻¹ (inv_pos.2 hc) f, by rw [dilIso_dilIso]; exact dilIso_eq_one _ (mul_inv_cancel₀ hc.ne') f⟩

theorem dil_apply {c : ℝ} (hc : 0 < c) (f : L2R) : dil c hc f = dilIso c hc f := rfl

theorem coeFn_dil {c : ℝ} (hc : 0 < c) (f : L2R) : (dil c hc f : ℝ → ℂ) =ᵐ[volume] fun x => sqc c * f (c * x) :=
  coeFn_dilIso hc f

theorem dil_dil {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (f : L2R) : dil c hc (dil d hd f) = dil (c * d) (mul_pos hc hd) f :=
  dilIso_dilIso hc hd f

/-- **Dilation turns modulation into modulation**: `dil c ∘ modL2 τ = modL2 (cτ) ∘ dil c`. -/
theorem dil_modL2 {c : ℝ} (hc : 0 < c) (τ : ℝ) (G : L2R) : dil c hc (modL2 τ G) = modL2 (c * τ) (dil c hc G) := by
  apply Lp.ext
  filter_upwards [coeFn_dil hc (modL2 τ G), ae_comp_mul hc (coeFn_modL2 τ G), coeFn_modL2 (c * τ) (dil c hc G),
    coeFn_dil hc G] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  have e : chr τ (c * x) = chr (c * τ) x := by
    unfold chr
    congr 3
    ring
  rw [e]
  ring

/-- **Dilation turns translation into translation**: `dil c ∘ transl s = transl (s/c) ∘ dil c`. -/
theorem dil_transl {c : ℝ} (hc : 0 < c) (s : ℝ) (f : L2R) : dil c hc (transl s f) = transl (s / c) (dil c hc f) := by
  apply Lp.ext
  filter_upwards [coeFn_dil hc (transl s f), ae_comp_mul hc (coeFn_transl s f), coeFn_transl (s / c) (dil c hc f),
    TrackB.ae_eq_comp_sub (s / c) (coeFn_dil hc f)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 2
  field_simp

end RH.WaveSystem.TrackF2
