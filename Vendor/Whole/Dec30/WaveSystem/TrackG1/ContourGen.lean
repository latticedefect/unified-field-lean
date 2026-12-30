import Vendor.Whole.Dec30.WaveSystem.TrackD2.Contour

/-!
# Wave system, layer L5, Track G1, module 7: D2's contour for a general integrand

**Tree hits used by name** (found-table in module 1).
* `Zeta23.Analytic.residueTheorem_finset` (`Vendor/P2M/Theorems/Thm_Zeta23_Analytic_residueTheorem_finset.lean`):
  the residue theorem on a rectangle with simple poles; `RectangleIntegral`, `HIntegral`, `VIntegral`.
* `TrackD2/Contour.lean`: `rect_identity`, `contour`, `re_line`, `im_line`: the same argument for the integrand
  `φ(s) ĥ_h(s) ĥ_{ḡ}(s)`; here the integrand is any `F` holomorphic on `Re s ≥ ½` off `1` with a simple pole at `1`.
* Mathlib: `intervalIntegral_tendsto_integral`, `intervalIntegral.norm_integral_le_of_norm_le_const`.

**Here.**
* **`rect_identity_gen`**: the residue theorem on `[½, σ] × [−T, T]` for `F` with `F − A/(s − 1) = O(1)` at `1`.
* **`contour_gen`**: if `F` is integrable on the lines `½` and `σ > 1` and its horizontal integrals tend to `0`, then
  `∫ F(σ + it) dt = 2πA + ∫ F(½ + it) dt`.
* `tendsto_horizontal`: horizontal integrals tend to `0` when `‖F(x + iy)‖ ≤ K/(1 + y²)` for `|y| ≥ T₀`.

**What is not here.** The integrand of the resonance vectors (module 9).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open Complex Filter Topology MeasureTheory
open scoped Real Interval

/-- **The residue theorem on `[½, σ] × [−T, T]`** for a general `F` with one simple pole, at `1`, residue `A`. -/
theorem rect_identity_gen (F : ℂ → ℂ) (A : ℂ) {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T)
    (hd : ∀ s : ℂ, 1 / 2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hpole : (F - fun s => A / (s - 1)) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ)) :
    (∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I)) +
      I * ((∫ y in (-T)..T, F ((σ : ℂ) + y * I)) - ∫ y in (-T)..T, F (((1 / 2 : ℝ) : ℂ) + y * I)) =
      2 * π * I * A := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I with hz
  set w : ℂ := (σ : ℂ) + (T : ℂ) * I with hw
  have hzre : z.re = 1 / 2 := TrackD2.re_line _ _
  have hzim : z.im = -T := TrackD2.im_line _ _
  have hwre : w.re = σ := TrackD2.re_line _ _
  have hwim : w.im = T := TrackD2.im_line _ _
  have hrect : ∀ s ∈ Rectangle z w, 1 / 2 ≤ s.re := by
    intro s hs
    rw [Rectangle, Complex.mem_reProdIm, hzre, hwre, Set.uIcc_of_le (by linarith)] at hs
    exact hs.1.1
  have hS : ∀ p ∈ ({1} : Finset ℂ), Rectangle z w ∈ 𝓝 p := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    have hopen : IsOpen (Set.Ioo (1 / 2 : ℝ) σ ×ℂ Set.Ioo (-T) T) := isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · rw [Complex.mem_reProdIm, one_re, one_im]
      exact ⟨⟨by norm_num, hσ⟩, ⟨by linarith, hT⟩⟩
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      rw [Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim, Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith)]
      exact ⟨Set.Ioo_subset_Icc_self hs.1, Set.Ioo_subset_Icc_self hs.2⟩
  have hHolo : HolomorphicOn F (Rectangle z w \ (({1} : Finset ℂ) : Set ℂ)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      apply hs.2
      simp [h1]
    exact (hd s (hrect s hs.1) hs1).differentiableWithinAt
  have hnear : ∀ p ∈ ({1} : Finset ℂ), (F - fun s => (fun _ => A) p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact hpole
  have hres := Zeta23.Analytic.residueTheorem_finset (by rw [hzre, hwre]; linarith)
    (by rw [hzim, hwim]; linarith) {1} (fun _ => A) hS hHolo hnear
  rw [Finset.sum_singleton] at hres
  have h2 : (2 * π * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hR : RectangleIntegral F z w = 2 * π * I * A := by
    rw [← hres]
    simp only [RectangleIntegral', smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel h2, one_mul]
  unfold RectangleIntegral HIntegral VIntegral at hR
  rw [hzre, hzim, hwre, hwim] at hR
  simp only [smul_eq_mul] at hR
  rw [← hR]
  ring

/-- **Moving the line past the pole, for a general integrand**: `∫ F(σ + it) dt = 2πA + ∫ F(½ + it) dt`. -/
theorem contour_gen (F : ℂ → ℂ) (A : ℂ) {σ : ℝ} (hσ : 1 < σ)
    (hd : ∀ s : ℂ, 1 / 2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hpole : (F - fun s => A / (s - 1)) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ))
    (hIσ : Integrable fun y : ℝ => F ((σ : ℂ) + y * I))
    (hIh : Integrable fun y : ℝ => F (((1 / 2 : ℝ) : ℂ) + y * I))
    (hH : Tendsto (fun T : ℝ => (∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)) -
      ∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I)) atTop (𝓝 0)) :
    (∫ y : ℝ, F ((σ : ℂ) + y * I)) = 2 * π * A + ∫ y : ℝ, F (((1 / 2 : ℝ) : ℂ) + y * I) := by
  set V : ℝ → ℂ := fun T => (∫ y in (-T)..T, F ((σ : ℂ) + y * I)) -
    ∫ y in (-T)..T, F (((1 / 2 : ℝ) : ℂ) + y * I) with hVdef
  set Hs : ℝ → ℂ := fun T => (∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)) -
    ∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I) with hHdef
  have hV : Tendsto V atTop
      (𝓝 ((∫ y : ℝ, F ((σ : ℂ) + y * I)) - ∫ y : ℝ, F (((1 / 2 : ℝ) : ℂ) + y * I))) :=
    (intervalIntegral_tendsto_integral hIσ tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hIh tendsto_neg_atTop_atBot tendsto_id)
  have hid : ∀ᶠ T in atTop, 2 * π * I * A - Hs T = I * V T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hr := rect_identity_gen F A hσ hT hd hpole
    simp only [hVdef, hHdef]
    linear_combination -hr
  have hlim1 := hV.const_mul I
  have hlim2 : Tendsto (fun T => I * V T) atTop (𝓝 (2 * π * I * A - 0)) :=
    (tendsto_const_nhds.sub hH).congr' hid
  have key := tendsto_nhds_unique hlim1 hlim2
  have hc := mul_left_cancel₀ I_ne_zero (key.trans (by ring : 2 * π * I * A - 0 = I * (2 * π * A)))
  linear_combination hc

/-- **Horizontal integrals tend to `0`** under a uniform `K/(1 + y²)` bound for large `|y|`. -/
theorem tendsto_horizontal (F : ℂ → ℂ) {σ K T₀ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hb : ∀ x ∈ Set.Icc (1 / 2 : ℝ) σ, ∀ y : ℝ, T₀ ≤ |y| → ‖F (x + (y : ℂ) * I)‖ ≤ K / (1 + y ^ 2)) :
    Tendsto (fun T : ℝ => (∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)) -
      ∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I)) atTop (𝓝 0) := by
  have hside : ∀ T : ℝ, max T₀ 1 ≤ T → ∀ y : ℝ, |y| = T →
      ‖∫ x in (1 / 2 : ℝ)..σ, F (x + (y : ℂ) * I)‖ ≤ K / (1 + T ^ 2) * |σ - 1 / 2| := by
    intro T hT y hy
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hσ] at hx
    have hy2 : y ^ 2 = T ^ 2 := by rw [← sq_abs, hy]
    have h := hb x ⟨hx.1.le, hx.2⟩ y (by rw [hy]; exact (le_max_left _ _).trans hT)
    rwa [hy2] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun T : ℝ => K / (1 + T ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
  have hK : Tendsto (fun T : ℝ => 2 * (K / (1 + T ^ 2) * |σ - 1 / 2|)) atTop (𝓝 0) := by
    simpa using (h1.mul_const |σ - 1 / 2|).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hK
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  calc ‖(∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)) - ∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I)‖
      ≤ ‖∫ x in (1 / 2 : ℝ)..σ, F (x + ((-T : ℝ) : ℂ) * I)‖ + ‖∫ x in (1 / 2 : ℝ)..σ, F (x + (T : ℂ) * I)‖ :=
        norm_sub_le _ _
    _ ≤ K / (1 + T ^ 2) * |σ - 1 / 2| + K / (1 + T ^ 2) * |σ - 1 / 2| :=
        add_le_add (hside T hT (-T) (by rw [abs_neg, abs_of_pos hT0])) (hside T hT T (abs_of_pos hT0))
    _ = 2 * (K / (1 + T ^ 2) * |σ - 1 / 2|) := by ring

end RH.WaveSystem.TrackG1
