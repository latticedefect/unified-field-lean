import Vendor.Whole.Dec30.EinsteinLimit.VacSquare
import Vendor.Whole.Dec30.EinsteinLimit.VacCurrent

/-!
# The squares in a state

For sections 1 and 2 of `VACUUM.md`. For a function `F` of the core: `int_point_le` turns a bound at every configuration into one for the mean; `im_siteF` writes the current of a field along the path by the operators `XF`; **`kin_ge`**: the kinetic energy is at least the current of a field minus half its square;
**`mom_close`**: the momentum of `F` and the current of the slope differ by at most the root of the mean of `bsq` times the root of the kinetic energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## Assembly 4: the squares in a state -/

section states

variable {χ : ℂ → ℝ} {U : Set ℂ} {L σ τ : ℝ} {w u v : ℝ × ℝ → ℂ} {n : ℕ}

/-- A bound at every configuration gives a bound of the mean. -/
theorem int_point_le {N : ℕ} (F : Core N) {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) {φ : (Fin N → ℍ) → ℝ} {a b c : ℝ} (hi : Integrable (fun z => φ z * ‖F.1 (cz z)‖ ^ 2) (muN N))
    (h : ∀ z, φ z ≤ a + b * coupling z + c * A.indicator (fun _ => 1) z) :
    ∫ z, φ z * ‖F.1 (cz z)‖ ^ 2 ∂muN N ≤ a * ‖cv none F‖ ^ 2 + b * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N + c * ‖indV hA (cv none F)‖ ^ 2 := by
  have i1 := (int_F F).const_mul a
  have i2 := (int_VF F).const_mul b
  have i3 := ((int_F F).indicator hA).const_mul c
  have hR : ∫ z, (a * ‖F.1 (cz z)‖ ^ 2 + b * (coupling z * ‖F.1 (cz z)‖ ^ 2) + c * A.indicator (fun z => ‖F.1 (cz z)‖ ^ 2) z) ∂muN N =
      a * ‖cv none F‖ ^ 2 + b * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N + c * ‖indV hA (cv none F)‖ ^ 2 := by
    rw [norm_F_sq, norm_ind_sq, ← integral_indicator hA, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine (integral_add (i1.add i2) i3).trans ?_
    congr 1
    exact integral_add i1 i2
  rw [← hR]
  refine integral_mono hi ((i1.add i2).add i3) fun z => ?_
  have h0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right (h z) h0).trans (le_of_eq ?_)
  by_cases hz : z ∈ A
  · simp only [Pi.add_apply, indicator_of_mem hz]; ring
  · simp only [Pi.add_apply, indicator_of_notMem hz]; ring

theorem continuous_siteF (hχ : CutF χ U) (t : ℝ) (j : Fin (n + 1)) : Continuous fun z => siteF L n χ w u t z j :=
  (continuous_vf hχ _ _).comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j))

theorem continuous_stepF {N : ℕ} {j : Fin N} (hj : finRotate N j ≠ j) : Continuous fun z => stepF z j := by
  have e : (fun z => stepF z j) = fun z => -((((z j).im : ℝ) : ℂ) / 2) * ((dB j j 1 z : ℂ) + (dB j j Complex.I z : ℂ) * Complex.I) := funext fun z => by
    have hy : ((z j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (z j).im_pos.ne'
    have h := Complex.re_add_im (stepF z j)
    rw [(dB_lf hj z).1, (dB_lf hj z).2, show lf (z j) ((z (finRotate N j) : ℂ) - z j) = stepF z j from rfl]
    push_cast
    conv_lhs => rw [← h]
    field_simp
    ring
  rw [e]
  exact ((Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (continuous_apply j))).div_const 2).neg.mul
    ((Complex.continuous_ofReal.comp (continuous_dB j j 1)).add ((Complex.continuous_ofReal.comp (continuous_dB j j Complex.I)).mul continuous_const))

theorem rot_ne (hn : 1 ≤ n) (j : Fin (n + 1)) : finRotate (n + 1) j ≠ j := by
  intro h
  have h1 := congrArg Fin.val h
  rcases eq_or_ne j (Fin.last n) with hl | hl
  · rw [hl, finRotate_last] at h1
    simp at h1; omega
  · rw [coe_finRotate_of_ne_last hl] at h1; omega

theorem continuous_imsq (j : Fin (n + 1)) : Continuous fun z : Fin (n + 1) → ℍ => (z j).im ^ 2 := (UpperHalfPlane.continuous_im.comp (continuous_apply j)).pow 2

theorem continuous_fsq (hχ : CutF χ U) (t : ℝ) : Continuous (fsq L n χ w u t) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (((continuous_siteF hχ t j).norm.pow 2).div (continuous_imsq j) fun z => pow_ne_zero 2 (z j).im_pos.ne')

theorem continuous_bsq (hn : 1 ≤ n) (hχ : CutF χ U) (t : ℝ) : Continuous (bsq L n χ w t) := by
  have h : ∀ j : Fin (n + 1), Continuous fun z => stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j := fun j => by
    have h1 := continuous_stepF (rot_ne hn j)
    have h2 := continuous_siteF (L := L) (w := w) (u := dθ w) hχ t j
    exact h1.sub (h2.const_smul (L / ((n : ℝ) + 1)))
  have h' : ∀ j : Fin (n + 1), Continuous fun z => ‖stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2 := fun j =>
    ((h j).norm.pow 2).div (continuous_imsq j) fun z => pow_ne_zero 2 (z j).im_pos.ne'
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => h' j)

theorem continuous_F {N : ℕ} (F : Core N) : Continuous fun z : Fin N → ℍ => F.1 (cz z) := (IsCore.c1 F.2).continuousOn.comp_continuous continuous_cz fun z => cz_mem z

theorem fsq_nonneg (hL : 0 < L) (t : ℝ) (z : Fin (n + 1) → ℍ) : 0 ≤ fsq L n χ w u t z := Finset.sum_nonneg fun _ _ => by positivity

theorem int_fsq (hL : 0 < L) (hχ : CutF χ U) (t : ℝ) {C : ℝ} (hC : ∀ z, fsq L n χ w u t z ≤ C) (F : Core (n + 1)) : Integrable (fun z => fsq L n χ w u t z * ‖F.1 (cz z)‖ ^ 2) (muN (n + 1)) :=
  (int_F F).bdd_mul (c := C) (continuous_fsq hχ t).aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (fsq_nonneg hL t z)]; exact hC z)

theorem int_bsq (hL : 0 < L) (hn : 1 ≤ n) (hχ : CutF χ U) (t : ℝ) {C : ℝ} (hC : ∀ z, fsq L n χ w (dθ w) t z ≤ C) (F : Core (n + 1)) : Integrable (fun z => bsq L n χ w t z * ‖F.1 (cz z)‖ ^ 2) (muN (n + 1)) := by
  refine Integrable.mono' (((int_VF F).const_mul (2 * dens₀ L n)).add ((int_F F).const_mul C)) (((continuous_bsq hn hχ t).mul ((continuous_F F).norm.pow 2)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  have h0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (bsq_nonneg hL n t z) h0), Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right ((bsq_le hL n t z).trans (add_le_add_right (hC z) _)) h0).trans (le_of_eq (by ring))

/-! ### The field of the path as an operator -/

theorem siteF_split (t : ℝ) (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)) : siteF L n χ w u t z j =
    fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1)))) • vf χ 1 0 (z j) + fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1)))) • vf χ 0 1 (z j) := by
  rw [siteF, vf, vf, vf, smul_comm, smul_comm (fB _ _), ← smul_add]
  congr 1
  simp only [Complex.real_smul]
  push_cast; ring

/-- The current of the field of `u` along the path, by the operators `XF`. -/
theorem im_siteF (hχ : CutF χ U) (t : ℝ) (F : Core (n + 1)) : Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w u t z j)) (muN (n + 1)) ∧
    (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w u t z j) ∂muN (n + 1)).im =
      (⟪cv none F, XF hχ 1 0 (fun j : Fin (n + 1) => fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) F⟫_ℂ).im +
        (⟪cv none F, XF hχ 0 1 (fun j : Fin (n + 1) => fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) F⟫_ℂ).im := by
  obtain ⟨K, hK, hKb⟩ := lsq_le hχ zero_le_one
  have i : ∀ (α β : ℝ), |α| ≤ 1 → |β| ≤ 1 → ∀ h : Fin (n + 1) → ℝ, Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • vf χ α β (z j))) (muN (n + 1)) := fun α β ha hb h => by
    refine int_field F (D := fun j z => h j • vf χ α β z) (K := (∑ j, |h j|) * √K) (fun j => (continuous_vf hχ α β).const_smul (h j)) (by positivity) fun j z => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖vf χ α β z‖ ≤ z.im * √K := by
      have := hKb α β ha hb z
      rw [UpperHalfPlane.coe_im, div_le_iff₀ (pow_pos z.im_pos 2)] at this
      refine le_of_sq_le_sq ?_ (mul_nonneg z.im_pos.le (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt hK]
      exact this.trans (le_of_eq (by ring))
    have h2 : |h j| ≤ ∑ j, |h j| := Finset.single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    calc _ ≤ (∑ j, |h j|) * (z.im * √K) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have i1 := i 1 0 (by simp) (by simp) fun j : Fin (n + 1) => fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))
  have i2 := i 0 1 (by simp) (by simp) fun j : Fin (n + 1) => fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))
  have e : ∀ z : Fin (n + 1) → ℍ, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w u t z j) =
      conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1)))) • vf χ 1 0 (z j)) +
        conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1)))) • vf χ 0 1 (z j)) := fun z => by
    rw [← mul_add, ← map_add]
    congr 2
    exact funext fun j => siteF_split t z j
  simp only [e]
  exact ⟨i1.add i2, by rw [integral_add i1 i2, Complex.add_im, im_XF hχ _ _ _ F i1, im_XF hχ _ _ _ F i2]⟩

/-! ### The kinetic energy and the momentum -/

theorem half_sq (a b s : ℝ) (hs : 0 < s) : a * b ≤ (a ^ 2 / s + s * b ^ 2) / 2 := by
  have : 0 ≤ (a - s * b) ^ 2 / s := by positivity
  have e : (a - s * b) ^ 2 / s = a ^ 2 / s + s * b ^ 2 - 2 * (a * b) := by field_simp; ring
  linarith

/-- **The kinetic energy is at least the current of a field minus half its square.** -/
theorem kin_ge (hL : 0 < L) (hχ : CutF χ U) (t : ℝ) {C : ℝ} (hC : ∀ z, fsq L n χ w u t z ≤ C) (F : Core (n + 1)) {ħ : ℝ} (hħ : 0 < ħ) :
    ħ * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w u t z j) ∂muN (n + 1)).im ≤
      ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) + (∫ z, fsq L n χ w u t z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) / 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := dens₀_pos hL n
  have i1 := (im_siteF (L := L) (w := w) (u := u) hχ t F).1
  have i2 : Integrable (fun z => ∑ j, grad2 F j z) (muN (n + 1)) := integrable_finsetSum _ fun j _ => int_grad2 F j
  have i3 := int_fsq hL hχ t hC F
  rw [im_integral i1, ← integral_finsetSum _ fun j _ => int_grad2 F j, ← integral_const_mul, ← integral_const_mul, ← integral_div, ← integral_add (i2.const_mul _) (i3.div_const 2)]
  refine integral_mono (i1.im.const_mul ħ) ((i2.const_mul _).add (i3.div_const 2)) fun z => ?_
  simp only [Pi.add_apply]
  have h1 : (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w u t z j)).im ≤ ‖F.1 (cz z)‖ * ∑ j, ‖siteF L n χ w u t z j‖ / (z j).im * √(grad2 F j z) := by
    refine (Complex.im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, Fac.fderiv_split]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
    have := Fac.point_le F j z (siteF L n χ w u t z j) (δ := ‖siteF L n χ w u t z j‖ / (z j).im) (by rw [mul_div_cancel₀ _ (z j).im_pos.ne'])
    rwa [abs_of_nonneg (div_nonneg (norm_nonneg _) (z j).im_pos.le)] at this
  refine (mul_le_mul_of_nonneg_left h1 hħ.le).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, fsq, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨f, hf⟩ : ∃ f, f = ‖F.1 (cz z)‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖siteF L n χ w u t z j‖ / (z j).im := ⟨_, rfl⟩
  obtain ⟨g, hG⟩ : ∃ g, g = √(grad2 F j z) := ⟨_, rfl⟩
  have hg : grad2 F j z = g ^ 2 := by rw [hG, Real.sq_sqrt (g2_nonneg F j z)]
  have h2 := half_sq (ħ * g) (f * s) (L / ((n : ℝ) + 1)) (by positivity)
  rw [← div_pow, ← hs, ← hf, ← hG, hg]
  calc _ = ħ * g * (f * s) := by ring
    _ ≤ _ := h2
    _ = _ := by rw [dens₀]; field_simp

/-- **The momentum of a function of the core against the current of the slope**: the difference is at most the root of `bsq` times the root of the kinetic energy. -/
theorem mom_close (hL : 0 < L) (hn : 1 ≤ n) (hχ : CutF χ U) (t : ℝ) {C : ℝ} (hC : ∀ z, fsq L n χ w (dθ w) t z ≤ C) (F : Core (n + 1)) {ħ : ℝ} (hħ : 0 < ħ) {s : ℝ} (hs : 0 < s) :
    |ħ * (((n : ℝ) + 1) / L) * momQ (toQ F) - ħ * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w (dθ w) t z j) ∂muN (n + 1)).im| ≤
      s * (ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1)) + (∫ z, bsq L n χ w t z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) / s := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := dens₀_pos hL n
  obtain ⟨i0, e0⟩ := momQ_toQ (rot_ne hn) F
  have i1 := (im_siteF (L := L) (w := w) (u := dθ w) hχ t F).1
  have i2 : Integrable (fun z => ∑ j, grad2 F j z) (muN (n + 1)) := integrable_finsetSum _ fun j _ => int_grad2 F j
  have i3 := int_bsq hL hn hχ t hC F
  have e1 : ħ * (((n : ℝ) + 1) / L) * momQ (toQ F) - ħ * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w (dθ w) t z j) ∂muN (n + 1)).im =
      ∫ z, ħ * (((n : ℝ) + 1) / L) * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j)).im ∂muN (n + 1) := by
    rw [e0, im_integral i0, im_integral i1, ← integral_const_mul, ← integral_const_mul]
    refine (integral_sub (i0.im.const_mul _) (i1.im.const_mul _)).symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show ħ * (((n : ℝ) + 1) / L) * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (stepF z)).im - ħ * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ w (dθ w) t z j)).im = _
    beta_reduce
    rw [show (fun j => stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j) = stepF z - (L / ((n : ℝ) + 1)) • fun j => siteF L n χ w (dθ w) t z j from rfl, map_sub, map_smul, mul_sub, Complex.sub_im,
      mul_smul_comm, Complex.smul_im, smul_eq_mul]
    field_simp
  rw [e1, ← integral_finsetSum _ fun j _ => int_grad2 F j, ← integral_const_mul, ← integral_const_mul, ← integral_div, ← integral_add ((i2.const_mul _).const_mul s) (i3.div_const s), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((i2.const_mul _).const_mul s).add (i3.div_const s)) (ae_of_all _ fun z => ?_)
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (n + 1) → ℂ, Y = fun j => stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j := ⟨_, rfl⟩
  have eB : bsq L n χ w t z = dens₀ L n * ∑ j, ‖Y j‖ ^ 2 / (z j).im ^ 2 := by rw [hY]; rfl
  rw [← hY, eB]
  have h1 : ‖(conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) Y).im‖ ≤ ‖F.1 (cz z)‖ * ∑ j, ‖Y j‖ / (z j).im * √(grad2 F j z) := by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, Fac.fderiv_split]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
    have := Fac.point_le F j z (Y j) (δ := ‖Y j‖ / (z j).im) (by rw [mul_div_cancel₀ _ (z j).im_pos.ne'])
    rwa [abs_of_nonneg (div_nonneg (norm_nonneg _) (z j).im_pos.le)] at this
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ħ * (((n : ℝ) + 1) / L) by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ ħ * (((n : ℝ) + 1) / L) by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨f, hf⟩ : ∃ f, f = ‖F.1 (cz z)‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖Y j‖ / (z j).im := ⟨_, rfl⟩
  obtain ⟨g, hG⟩ : ∃ g, g = √(grad2 F j z) := ⟨_, rfl⟩
  have hg : grad2 F j z = g ^ 2 := by rw [hG, Real.sq_sqrt (g2_nonneg F j z)]
  have h2 := half_sq (f * y) (ħ * g) s hs
  rw [← div_pow, ← hy, ← hf, ← hG, hg]
  calc _ = ((n : ℝ) + 1) / L * (f * y * (ħ * g)) := by ring
    _ ≤ ((n : ℝ) + 1) / L * (((f * y) ^ 2 / s + s * (ħ * g) ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [dens₀]; field_simp; ring

end states

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.int_point_le
#print axioms RH.GravityLaw.EinsteinLimit.im_siteF
#print axioms RH.GravityLaw.EinsteinLimit.kin_ge
#print axioms RH.GravityLaw.EinsteinLimit.mom_close
