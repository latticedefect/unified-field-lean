import Vendor.Whole.Dec28.CircleTime.FieldModulus
import Vendor.Whole.Dec25.CircleBox.SpaceWeight

/-!
# One point of the circle in the vacuum

* `slope_height`: an observable of slope `C` differs from one number by at most `3 C √y` on the table: the hyperbolic distance grows like the logarithm of the height.
* **`height_moment`**: the mean of `y²` at one point of the circle in the vacuum is at most `(1 + ε/π²) e₀/(4π²)`, whatever the number of points: `e₀` the lowest eigenvalue of one table. The walls
  of the table pay for the height (`height_QN`), the translation shares the energy equally among the points, and the energy per point is bounded.
* **`fourth_moment`**: so for couplings `g ≥ c > 0` the fourth moment at one point of a centred observable of slope `C` is at most one number that depends on `C`, `c` and the table alone.

This is where the coupling is kept away from `0`: at `g → 0` the bound `ε = g⁻⁴` is lost.

Used by name: `height_QN` (`CircleBox/SpaceWeight.lean`), `gap_zero` (`SeedGap.lean`), `lamN_bounds` (`Coupled.lean`), `norm_QN'`, `isGround_vac`, `IsGround.energy`, `RN_vac`, `mp_perm`,
`RN_ae` (`ManyPoints/`), `vacMean`, `integral_vac_sq` (`FieldModulus.lean`), `Slope` (`TimesPhase.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal ENNReal Real

/-! ## 1. Slope and height -/

theorem tile_height {z : ℍ} (hz : z ∈ tile) : 17 / 20 < z.im := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hy := z.im_pos
  rw [Complex.normSq_apply] at h3
  have h3 : 1 < z.re * z.re + z.im * z.im := h3
  nlinarith

theorem abs_log_le_sqrt {y : ℝ} (hy : 17 / 20 < y) : |Real.log y| ≤ 2 * √y := by
  have h0 : 0 < y := by linarith
  have h1 : 0 < √y := Real.sqrt_pos.2 h0
  rw [abs_le]
  constructor
  · have k := Real.one_sub_inv_le_log_of_pos h0
    have k2 : y⁻¹ ≤ 20 / 17 := by rw [inv_le_comm₀ h0 (by norm_num)]; norm_num; linarith
    have k3 : (1 : ℝ) / 2 ≤ √y := by rw [Real.le_sqrt (by norm_num) h0.le]; linarith
    linarith
  · have k := Real.log_le_sub_one_of_pos h1
    rw [Real.log_sqrt h0.le] at k
    linarith

/-- **An observable of slope `C` is within `3 C √y` of one number on the table.** -/
theorem slope_height {C : ℝ} {f : Obs} (h : Slope C f) : 0 ≤ C ∧ ∃ α : ℝ, ∀ z ∈ tile, |f.1 z - α| ≤ 3 * C * √z.im := by
  obtain ⟨a, h1, h2, h3⟩ := h
  have hC : 0 ≤ C := (abs_nonneg _).trans (h3 UpperHalfPlane.I).1
  have hd : ∀ w : ℂ, 0 < w.im → HasFDerivAt a (fderiv ℝ a w) w := fun w hw =>
    ((h1.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hw)).hasFDerivAt
  refine ⟨hC, a Complex.I, fun z hz => ?_⟩
  have hy := tile_height hz
  have hy0 : 0 < z.im := z.im_pos
  rw [← h2 z hz]
  -- up from the height `1`
  have k1 : |a z - a (z.re + Complex.I)| ≤ C * |Real.log z.im| := by
    have hv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t : ℝ => a (z.re + (Real.exp t : ℝ) * Complex.I))
        (Real.exp t * fderiv ℝ a (z.re + (Real.exp t : ℝ) * Complex.I) Complex.I) univ t := fun t _ => by
      have e1 : HasDerivAt (fun t : ℝ => (z.re : ℂ) + (Real.exp t : ℝ) * Complex.I) ((Real.exp t : ℝ) * Complex.I) t :=
        ((Real.hasDerivAt_exp t).ofReal_comp.mul_const Complex.I).const_add _
      have him : 0 < ((z.re : ℂ) + (Real.exp t : ℝ) * Complex.I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        have := Real.exp_pos t
        linarith
      have e2 := (hd _ him).comp_hasDerivAt t e1
      have e3 : fderiv ℝ a (z.re + (Real.exp t : ℝ) * Complex.I) ((Real.exp t : ℝ) * Complex.I) =
          Real.exp t * fderiv ℝ a (z.re + (Real.exp t : ℝ) * Complex.I) Complex.I := by
        rw [show ((Real.exp t : ℝ) : ℂ) * Complex.I = (Real.exp t) • Complex.I from (Complex.real_smul).symm, map_smul, smul_eq_mul]
      rw [← e3]
      exact e2.hasDerivWithinAt
    have hb : ∀ t ∈ (univ : Set ℝ), ‖Real.exp t * fderiv ℝ a (z.re + (Real.exp t : ℝ) * Complex.I) Complex.I‖ ≤ C := fun t _ => by
      have him : 0 < ((z.re : ℂ) + (Real.exp t : ℝ) * Complex.I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        have := Real.exp_pos t
        linarith
      have := (h3 ⟨_, him⟩).2
      have e : (⟨_, him⟩ : ℍ).im = Real.exp t := by
        show ((z.re : ℂ) + (Real.exp t : ℝ) * Complex.I).im = _
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]; ring
      rw [e] at this
      exact this
    have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hv hb (mem_univ 0) (mem_univ (Real.log z.im))
    simp only [Real.exp_log hy0, Real.exp_zero, Complex.ofReal_one, one_mul, sub_zero, Real.norm_eq_abs] at k
    rwa [show (z.re : ℂ) + (z.im : ℂ) * Complex.I = z from coe_xy z] at k
  -- along the height `1`
  have k2 : |a (z.re + Complex.I) - a Complex.I| ≤ C * |z.re| := by
    have hv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t : ℝ => a (t + Complex.I)) (fderiv ℝ a (t + Complex.I) 1) univ t := fun t _ => by
      have e1 : HasDerivAt (fun t : ℝ => (t : ℂ) + Complex.I) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
      exact ((hd _ (by simp)).comp_hasDerivAt t e1).hasDerivWithinAt
    have hb : ∀ t ∈ (univ : Set ℝ), ‖fderiv ℝ a (t + Complex.I) 1‖ ≤ C := fun t _ => by
      have him : 0 < ((t : ℂ) + Complex.I).im := by simp
      have := (h3 ⟨_, him⟩).1
      have e : (⟨_, him⟩ : ℍ).im = 1 := by
        show ((t : ℂ) + Complex.I).im = 1
        simp
      rw [e, one_mul] at this
      exact this
    have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hv hb (mem_univ 0) (mem_univ z.re)
    simpa using k
  have k3 := abs_log_le_sqrt hy
  have k4 : |z.re| ≤ √z.im := by
    have h1 : z.re < 1 / 2 := hz.2.1
    have h2 : 0 < z.re := hz.1
    rw [abs_of_pos h2]
    refine h1.le.trans ?_
    rw [Real.le_sqrt (by norm_num) hy0.le]; linarith
  calc |a z - a Complex.I| ≤ |a z - a (z.re + Complex.I)| + |a (z.re + Complex.I) - a Complex.I| := abs_sub_le _ _ _
    _ ≤ C * (2 * √z.im) + C * √z.im := add_le_add (k1.trans (mul_le_mul_of_nonneg_left k3 hC)) (k2.trans (mul_le_mul_of_nonneg_left k4 hC))
    _ = _ := by ring

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ)

/-! ## 2. The height at one point -/

/-- The bound of the mean square height at one point, at the coupling `ε`. -/
def hgtB (ε : ℝ) : ℝ := (1 + 1 / π ^ 2 * ε) * lamN T 1 0 0 / (4 * π ^ 2)

theorem lam_one_nonneg : 0 ≤ lamN T 1 0 0 := lam_nonneg (N := 1) T le_rfl

theorem hgtB_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ hgtB T ε := by
  have := lam_one_nonneg T
  unfold hgtB; positivity

theorem hgtB_mono {ε ε' : ℝ} (h : ε ≤ ε') : hgtB T ε ≤ hgtB T ε' := by
  have := lam_one_nonneg T
  unfold hgtB
  gcongr

/-- The height at the point `i` squared, against the vacuum. -/
def hgtI (n : ℕ) (i : Fin (n + 1)) : ℝ≥0∞ := ∫⁻ z, (ENNReal.ofReal (z i).im * ‖vac T (n + 1) (epsL_nonneg g n) z‖ₑ) ^ 2 ∂muN (n + 1)

theorem hgtI_step (n : ℕ) (i : Fin (n + 1)) : hgtI T g n (finRotate (n + 1) i) = hgtI T g n i := by
  set σ := finRotate (n + 1) with hσ
  set x := vac T (n + 1) (epsL_nonneg g n) with hx
  obtain ⟨c, hc, hv⟩ := RN_vac T (n + 1) (epsL_nonneg g n)
  have e : ∀ᵐ z ∂muN (n + 1), ‖x (z ∘ σ)‖ₑ = ‖x z‖ₑ := by
    have hv' : RN σ x = c • x := hv
    have k := RN_ae σ x
    rw [hv'] at k
    filter_upwards [k, Lp.coeFn_smul c x] with z a b
    rw [← a, b, Pi.smul_apply, enorm_smul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]
  have hm : Measurable fun z : Fin (n + 1) → ℍ => (ENNReal.ofReal (z i).im * ‖x z‖ₑ) ^ 2 :=
    ((ENNReal.measurable_ofReal.comp (continuous_im.measurable.comp (measurable_pi_apply i))).mul (Lp.stronglyMeasurable x).measurable.enorm).pow_const 2
  rw [hgtI, hgtI, ← (mp_perm σ).lintegral_comp hm]
  refine lintegral_congr_ae ?_
  filter_upwards [e] with z hz
  show (ENNReal.ofReal (z (σ i)).im * ‖x z‖ₑ) ^ 2 = (ENNReal.ofReal ((z ∘ σ) i).im * ‖x (z ∘ σ)‖ₑ) ^ 2
  rw [hz]; rfl

theorem hgtI_eq (n : ℕ) (i : Fin (n + 1)) : hgtI T g n i = hgtI T g n 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have k := hgtI_step T g n i.castSucc
    rw [finRotate_apply, Fin.coeSucc_eq_succ] at k
    rw [k, ih]

/-- **The mean square height at one point of the circle is bounded in the number of points.** -/
theorem height_moment (n : ℕ) (i : Fin (n + 1)) : hgtI T g n i ≤ ENNReal.ofReal (hgtB T (epsL g n)) := by
  obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) (epsL_nonneg g n)
  have hE := IsGround.energy h1 h2
  have hq : ‖embN (n + 1) q‖ ^ 2 = 1 := by rw [h1, norm_vac, one_pow]
  -- the energy of the vacuum
  have a1 : ‖q‖ ^ 2 ≤ 1 + lamN T (n + 1) 0 (epsL g n) := by
    have a := norm_sq_le_inner (one_le_formM (n + 1) (epsL_nonneg g n)) q
    rwa [hE, hq, mul_one] at a
  have a2 : lamN T (n + 1) 0 (epsL g n) ≤ (1 + 1 / π ^ 2 * epsL g n) * (((n : ℝ) + 1) * lamN T 1 0 0) := by
    obtain ⟨γ, -, hγ⟩ := gap_zero T
    have a := (lamN_bounds T (n + 1) le_rfl (epsL_nonneg g n) 0).2
    rwa [sub_zero, (hγ n).2] at a
  have a3 := sum_dx_le q
  rw [hq] at a3
  -- the sum over the points
  have b1 : ∑ i : Fin (n + 1), hgtI T g n i ≤ ENNReal.ofReal (1 / (4 * π ^ 2) * ((1 + 1 / π ^ 2 * epsL g n) * (((n : ℝ) + 1) * lamN T 1 0 0))) := by
    calc ∑ i : Fin (n + 1), hgtI T g n i ≤ ∑ i : Fin (n + 1), ENNReal.ofReal (1 / (4 * π ^ 2) * ‖(q : GS (n + 1)) (some (i, true))‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have k := height_QN q i
          rw [h1] at k
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          exact k
      _ = ENNReal.ofReal (1 / (4 * π ^ 2) * ∑ i : Fin (n + 1), ‖(q : GS (n + 1)) (some (i, true))‖ ^ 2) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  simp only [hgtI_eq T g n] at b1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b1
  rw [hgtI_eq]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : 1 / (4 * π ^ 2) * ((1 + 1 / π ^ 2 * epsL g n) * (((n : ℝ) + 1) * lamN T 1 0 0)) = ((n : ℝ) + 1) * hgtB T (epsL g n) := by rw [hgtB]; ring
  rw [e, ENNReal.ofReal_mul hn.le] at b1
  have e2 : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [e2] at b1
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hn) ENNReal.ofReal_ne_top).1 b1

/-- The mean square height, as a real integral. -/
theorem height_integral (n : ℕ) (i : Fin (n + 1)) :
    Integrable (fun z => (z i).im ^ 2 * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2) (muN (n + 1)) ∧
      ∫ z, (z i).im ^ 2 * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 ∂muN (n + 1) ≤ hgtB T (epsL g n) := by
  set x := vac T (n + 1) (epsL_nonneg g n) with hx
  have hm : AEStronglyMeasurable (fun z : Fin (n + 1) → ℍ => (z i).im ^ 2 * ‖x z‖ ^ 2) (muN (n + 1)) :=
    ((continuous_im.comp (continuous_apply i)).pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable x).norm.pow 2)
  have h0 : ∀ z : Fin (n + 1) → ℍ, 0 ≤ (z i).im ^ 2 * ‖x z‖ ^ 2 := fun z => by positivity
  have e : ∫⁻ z, ENNReal.ofReal ((z i).im ^ 2 * ‖x z‖ ^ 2) ∂muN (n + 1) = hgtI T g n i := by
    refine lintegral_congr fun z => ?_
    rw [← mul_pow, ENNReal.ofReal_pow (mul_nonneg (z i).im_pos.le (norm_nonneg _)), ENNReal.ofReal_mul (z i).im_pos.le, ofReal_norm]
  have h1 := height_moment T g n i
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), e]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm, e]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (ENNReal.toReal_ofReal (hgtB_nonneg T (epsL_nonneg g n))).le

/-! ## 3. The fourth moment of a centred observable -/

/-- The bound of the fourth moment at one point for slope `C` at couplings at least `c`. -/
def fourB (C c : ℝ) : ℝ := 8 * ((3 * C * (1 + hgtB T (c ^ 4)⁻¹)) ^ 4 + (3 * C) ^ 4 * hgtB T (c ^ 4)⁻¹)

theorem fourB_nonneg {C c : ℝ} (hc : 0 < c) : 0 ≤ fourB T C c := by
  have := hgtB_nonneg T (ε := (c ^ 4)⁻¹) (by positivity)
  unfold fourB; positivity

variable {g}

/-- **The fourth moment at one point of a centred observable of slope `C` is bounded in the number of points**, for couplings at least `c > 0`. -/
theorem fourth_moment {C c : ℝ} (hc : 0 < c) {n : ℕ} (hg : c ≤ g n) {f : Obs} (hf : Slope C f) (h0 : ∀ i, vacMean T g n f i = 0) (i : Fin (n + 1)) :
    ∫ z, f.1 (z i) ^ 4 * ‖vac T (n + 1) (epsL_nonneg g n) z‖ ^ 2 ∂muN (n + 1) ≤ fourB T C c := by
  obtain ⟨hC, α, hα⟩ := slope_height hf
  set x := vac T (n + 1) (epsL_nonneg g n) with hx
  set H := hgtB T (c ^ 4)⁻¹ with hH
  have hH0 : 0 ≤ H := hgtB_nonneg T (by positivity)
  have hε : epsL g n ≤ (c ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hg 4)
  obtain ⟨j1, j2⟩ := height_integral T g n i
  have j3 : ∫ z, (z i).im ^ 2 * ‖x z‖ ^ 2 ∂muN (n + 1) ≤ H := j2.trans (hgtB_mono T hε)
  have i1 := integrable_vac_sq T g n
  have i2 := integral_vac_sq T g n
  have i3 := integrable_mean T g n f i
  -- the number `α` is small because the mean is `0`
  have hα1 : |α| ≤ 3 * C * (1 + H) := by
    have e1 : ∫ z, (α - f.1 (z i)) * ‖x z‖ ^ 2 ∂muN (n + 1) = α := by
      have e2 : ∀ z : Fin (n + 1) → ℍ, (α - f.1 (z i)) * ‖x z‖ ^ 2 = α * ‖x z‖ ^ 2 - f.1 (z i) * ‖x z‖ ^ 2 := fun z => by ring
      simp only [e2]
      rw [integral_sub (i1.const_mul α) i3, integral_const_mul, i2, mul_one]
      have := h0 i
      rw [vacMean] at this
      rw [this, sub_zero]
    have hint : Integrable (fun z => 3 * C * (‖x z‖ ^ 2 + (z i).im ^ 2 * ‖x z‖ ^ 2)) (muN (n + 1)) := (i1.add j1).const_mul _
    calc |α| = ‖∫ z, (α - f.1 (z i)) * ‖x z‖ ^ 2 ∂muN (n + 1)‖ := by rw [e1, Real.norm_eq_abs]
      _ ≤ ∫ z, 3 * C * (‖x z‖ ^ 2 + (z i).im ^ 2 * ‖x z‖ ^ 2) ∂muN (n + 1) := by
          refine norm_integral_le_of_norm_le hint ?_
          filter_upwards [ae_mem_tile (n + 1)] with z hz
          have k := hα (z i) (hz i)
          have hy := tile_height (hz i)
          have k2 : √(z i).im ≤ 1 + (z i).im ^ 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [sq_nonneg ((z i).im)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x z‖), abs_sub_comm]
          calc |f.1 (z i) - α| * ‖x z‖ ^ 2 ≤ 3 * C * (1 + (z i).im ^ 2) * ‖x z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (k.trans (mul_le_mul_of_nonneg_left k2 (by positivity))) (sq_nonneg _)
            _ = _ := by ring
      _ = 3 * C * (1 + ∫ z, (z i).im ^ 2 * ‖x z‖ ^ 2 ∂muN (n + 1)) := by rw [integral_const_mul, integral_add i1 j1, i2]
      _ ≤ _ := by gcongr
  have hα4 : α ^ 4 ≤ (3 * C * (1 + H)) ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4) α]; exact pow_le_pow_left₀ (abs_nonneg _) hα1 4
  have hint : Integrable (fun z => 8 * (α ^ 4 * ‖x z‖ ^ 2 + (3 * C) ^ 4 * ((z i).im ^ 2 * ‖x z‖ ^ 2))) (muN (n + 1)) :=
    ((i1.const_mul _).add (j1.const_mul _)).const_mul 8
  calc ∫ z, f.1 (z i) ^ 4 * ‖x z‖ ^ 2 ∂muN (n + 1) ≤ ∫ z, 8 * (α ^ 4 * ‖x z‖ ^ 2 + (3 * C) ^ 4 * ((z i).im ^ 2 * ‖x z‖ ^ 2)) ∂muN (n + 1) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) hint ?_
        filter_upwards [ae_mem_tile (n + 1)] with z hz
        have k := hα (z i) (hz i)
        have hy := (z i).im_pos
        have k2 : (f.1 (z i) - α) ^ 4 ≤ (3 * C) ^ 4 * (z i).im ^ 2 := by
          rw [← Even.pow_abs (by decide : Even 4) (f.1 (z i) - α)]
          refine (pow_le_pow_left₀ (abs_nonneg _) k 4).trans (le_of_eq ?_)
          rw [mul_pow, show √(z i).im ^ 4 = (√(z i).im ^ 2) ^ 2 by ring, Real.sq_sqrt hy.le]
        have k3 : f.1 (z i) ^ 4 ≤ 8 * (α ^ 4 + (f.1 (z i) - α) ^ 4) := by
          nlinarith [sq_nonneg (f.1 (z i) - 2 * α), sq_nonneg (f.1 (z i)), sq_nonneg (f.1 (z i) * (f.1 (z i) - 2 * α)), sq_nonneg (α ^ 2 - (f.1 (z i) - α) ^ 2),
            sq_nonneg (α - (f.1 (z i) - α)), sq_nonneg (α ^ 2 - 2 * α * (f.1 (z i) - α) + (f.1 (z i) - α) ^ 2)]
        show f.1 (z i) ^ 4 * ‖x z‖ ^ 2 ≤ _
        calc f.1 (z i) ^ 4 * ‖x z‖ ^ 2 ≤ 8 * (α ^ 4 + (3 * C) ^ 4 * (z i).im ^ 2) * ‖x z‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          _ = _ := by ring
    _ = 8 * (α ^ 4 + (3 * C) ^ 4 * ∫ z, (z i).im ^ 2 * ‖x z‖ ^ 2 ∂muN (n + 1)) := by
        rw [integral_const_mul, integral_add (i1.const_mul _) (j1.const_mul _), integral_const_mul, integral_const_mul, i2, mul_one]
    _ ≤ _ := by rw [fourB, ← hH]; gcongr

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.slope_height
#print axioms RH.GravityLaw.CircleTime.height_moment
#print axioms RH.GravityLaw.CircleTime.fourth_moment
