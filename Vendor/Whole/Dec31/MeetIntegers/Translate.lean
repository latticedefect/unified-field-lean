import Vendor.Whole.Dec31.MeetIntegers.Dense

/-!
# The flow is the translation of the line

Tom, 2026-12-31: "make the flow the line's translation".

`Eigen.lean` defined the flow on the side of the zeros, and windows are even, so their translates are not windows. Drop the evenness: a *test function* is any smooth real function of compact support on the line. It goes to the family of its Fourier values at the zeros, `√m_ρ ∫ f(w) e^{iγ_ρ w} dw` (`toF`).

* `fr_decay`, `toF`: those are square-summable, by the decay of the Fourier transform of a Schwartz function and `Σ m_ρ/|ρ|² < ∞`.
* **`toF_translate`**: **translating a test function by `t` along the line is the flow for the time `t`**: `toF (f(· − t)) = flow t (toF f)`.
* **`toF_window`**: on windows `toF` is `toH`, so its squared norm there is the Weil form (`norm_sq_toF_window`).
* **`norm_toF_translate`**: so the form `‖toF f‖²` is invariant under translation: the Weil form, extended to all test functions, does not see where on the line a function sits.
* **`translates_dense`**: the translates of the windows are dense in the Hilbert space of the zeros. It is the completion of the windows under the translations of the line.

So the flow whose eigenvalues are the zeros (`eigen_iff`) is the translation of the line of `ℤ` (`line_flow`), acting on functions on it. The only hypothesis is the proved Riemann hypothesis used in `Eigen.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Filter Topology Complex RH.Thesis
open scoped FourierTransform ContDiff
open RH.SorryFill.TowerLimitClosed (reflect eq_half_add)

/-- **A test function on the line**: smooth, of compact support. -/
structure IsTest (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

/-- As a Schwartz function. -/
def IsTest.toS {f : ℝ → ℝ} (hf : IsTest f) : SchwartzMap ℝ ℂ :=
  (hf.compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf.smooth)

theorem IsTest.toS_apply {f : ℝ → ℝ} (hf : IsTest f) (u : ℝ) : hf.toS u = (f u : ℂ) := rfl

theorem IsTest.translate {f : ℝ → ℝ} (hf : IsTest f) (t : ℝ) : IsTest fun w => f (w - t) where
  smooth := hf.smooth.comp (contDiff_id.sub contDiff_const)
  compact := hf.compact.comp_homeomorph (Homeomorph.subRight t)

theorem isTest_of_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsTest g := ⟨hg.smooth, RH.GroundExists.window_hasCompactSupport hg⟩

/-- The Fourier value at the frequency `γ`: `∫ f(w) e^{iγw} dw`. -/
def fr (f : ℝ → ℝ) (γ : ℝ) : ℂ := ∫ w, (f w : ℂ) * Complex.exp ((γ * w : ℝ) * I)

theorem fr_eq_fourier {f : ℝ → ℝ} (hf : IsTest f) (γ : ℝ) : fr f γ = 𝓕 hf.toS (-γ / (2 * Real.pi)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, fr]
  congr 1; funext v
  rw [smul_eq_mul, IsTest.toS_apply, mul_comm]
  congr 3
  field_simp

/-- **Translation multiplies the Fourier value by `e^{iγt}`.** -/
theorem fr_translate (f : ℝ → ℝ) (γ t : ℝ) : fr (fun w => f (w - t)) γ = Complex.exp ((γ * t : ℝ) * I) * fr f γ := by
  rw [fr, fr, ← integral_const_mul]
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun w => (f w : ℂ) * Complex.exp ((γ * (w + t) : ℝ) * I)) t
  simp only [sub_add_cancel] at h
  rw [h]
  congr 1; funext w
  rw [show (γ * (w + t) : ℝ) = γ * t + γ * w by ring, Complex.ofReal_add, add_mul, Complex.exp_add]; ring

/-- The Fourier values decay. -/
theorem fr_decay {f : ℝ → ℝ} (hf : IsTest f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ, ‖fr f γ‖ ≤ C * prof γ := by
  obtain ⟨C0, -, h0⟩ := (𝓕 hf.toS).decay 0 0
  obtain ⟨C2, -, h2⟩ := (𝓕 hf.toS).decay 2 0
  refine ⟨C0 + C2, by linarith [(norm_nonneg _).trans (by simpa using h0 0 : ‖𝓕 hf.toS 0‖ ≤ C0), (mul_nonneg (by positivity : (0 : ℝ) ≤ ‖(0 : ℝ)‖ ^ 2) (norm_nonneg _)).trans (h2 0)], fun γ => ?_⟩
  set y : ℝ := -γ / (2 * Real.pi)
  have a0 := h0 y; have a2 := h2 y
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at a0 a2
  rw [fr_eq_fourier hf, prof, mul_one_div, le_div_iff₀ (by positivity)]
  have hy : ‖y‖ ^ 2 = γ ^ 2 / (4 * Real.pi ^ 2) := by
    simp only [y, Real.norm_eq_abs, sq_abs, div_pow, neg_sq, mul_pow]; norm_num
  rw [hy] at a2
  nlinarith

/-- A test function, as a family over the zeros. -/
def toFFun (f : ℝ → ℝ) (ρ : Z) : ℂ := (Real.sqrt (mult ρ) : ℂ) * fr f (ord ρ)

theorem toFFun_summable {f : ℝ → ℝ} (hf : IsTest f) : Summable fun ρ : Z => ‖toFFun f ρ‖ ^ (2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := fr_decay hf
  refine ((prof_summable 0).mul_left (C ^ 2)).of_nonneg_of_le (fun ρ => by positivity) fun ρ => ?_
  rw [toFFun, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, mul_pow, Real.sq_sqrt (mult_pos ρ).le, sub_zero]
  have h1 : ‖fr f (ord ρ)‖ ^ 2 ≤ (C * prof (ord ρ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb _) 2
  have h2 : (C * prof (ord ρ)) ^ 2 ≤ C ^ 2 * prof (ord ρ) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [prof_le_one (ord ρ), prof_pos (ord ρ)]) (sq_nonneg C)
  have hm := (mult_pos ρ).le
  calc mult ρ * ‖fr f (ord ρ)‖ ^ 2 ≤ mult ρ * (C ^ 2 * prof (ord ρ)) := mul_le_mul_of_nonneg_left (h1.trans h2) hm
    _ = C ^ 2 * (mult ρ * prof (ord ρ)) := by ring

/-- **A test function as a vector of the Hilbert space of the zeros.** -/
def toF {f : ℝ → ℝ} (hf : IsTest f) : H := ⟨toFFun f, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by rw [two_toReal]; exact toFFun_summable hf)⟩

theorem toF_apply {f : ℝ → ℝ} (hf : IsTest f) (ρ : Z) : toF hf ρ = (Real.sqrt (mult ρ) : ℂ) * fr f (ord ρ) := rfl

/-- **Translating a test function along the line is the flow.** -/
theorem toF_translate {f : ℝ → ℝ} (hf : IsTest f) (t : ℝ) : toF (hf.translate t) = turn t (toF hf) := by
  ext ρ
  rw [toF_apply, turn_apply, toF_apply, fr_translate]; ring

/-- On an even function the Fourier value is the cosine transform. -/
theorem fr_even {f : ℝ → ℝ} (hf : IsTest f) (he : ∀ w, f (-w) = f w) (γ : ℝ) : fr f γ = (cosTransform f γ : ℂ) := by
  have hc : Continuous f := hf.smooth.continuous
  have ic : Integrable fun w => f w * Real.cos (γ * w) := (hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (hf.compact.mul_right)
  have is : Integrable fun w => f w * Real.sin (γ * w) := (hc.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (hf.compact.mul_right)
  have hs : ∫ w, f w * Real.sin (γ * w) = 0 := by
    have h := integral_neg_eq_self (fun w => f w * Real.sin (γ * w)) volume
    simp only [he, mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  have e : (fun w => (f w : ℂ) * Complex.exp ((γ * w : ℝ) * I)) = fun w => ((f w * Real.cos (γ * w) : ℝ) : ℂ) + ((f w * Real.sin (γ * w) : ℝ) : ℂ) * I := funext fun w => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [fr, e, integral_add (f := fun w => ((f w * Real.cos (γ * w) : ℝ) : ℂ)) (g := fun w => ((f w * Real.sin (γ * w) : ℝ) : ℂ) * I) ic.ofReal (is.ofReal.mul_const I), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hs]
  simp [cosTransform]

/-- **On windows it is `toH`.** -/
theorem toF_window {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : toF (isTest_of_window hg) = toH hx hg := by
  ext ρ
  rw [toF_apply, toH_apply, fr_even (isTest_of_window hg) hg.even]; push_cast; ring

theorem norm_sq_toF_window {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : ‖toF (isTest_of_window hg)‖ ^ 2 = weilForm x g := by
  rw [toF_window hx hg, norm_sq_toH]

/-- **The form does not see where on the line a function sits.** -/
theorem norm_toF_translate {f : ℝ → ℝ} (hf : IsTest f) (t : ℝ) : ‖toF (hf.translate t)‖ = ‖toF hf‖ := by
  rw [toF_translate, norm_turn]

/-- The span of the translates of the windows. -/
def WinTrans : Submodule ℂ H := Submodule.span ℂ {v : H | ∃ (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (t : ℝ), toF ((isTest_of_window hg).translate t) = v}

/-- **The translates of the windows are dense in the Hilbert space of the zeros.** -/
theorem translates_dense : WinTrans.topologicalClosure = ⊤ := by
  refine eq_top_iff.2 (le_trans (le_of_eq cyclic.symm) (Submodule.topologicalClosure_mono ?_))
  refine Submodule.span_le.2 fun v ⟨t, w, hw, hv⟩ => hv ▸ ?_
  have hmap : ∀ u ∈ Win, turnL t u ∈ WinTrans := fun u hu => by
    refine Submodule.span_induction (p := fun u _ => turnL t u ∈ WinTrans) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, g, hg, rfl⟩
      rw [turnL_apply, ← toF_window hx hg, ← toF_translate]
      exact Submodule.subset_span ⟨x, hx, g, hg, t, rfl⟩
    · rw [map_zero]; exact WinTrans.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact WinTrans.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact WinTrans.smul_mem c ha
  exact hmap w hw

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.toF_translate
#print axioms RH.MeetIntegers.toF_window
#print axioms RH.MeetIntegers.norm_sq_toF_window
#print axioms RH.MeetIntegers.norm_toF_translate
#print axioms RH.MeetIntegers.translates_dense
