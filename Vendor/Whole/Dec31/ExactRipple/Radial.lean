import Vendor.Whole.Dec30.EinsteinLimit.VacLater

/-!
# The field that points away from the path, on the lattice

For the virial law of the ripples (`Light.lean`). Every point `z_j` of the lattice is moved away from its place `q_j` on the path: the field `χ(z)(z − q_j)`. It is not the field of a motion of the half plane.

* `cutA`, `cutB`, `vtc_split`: on the table the vertical field `iχ` is a combination of two of the tree's fields, with the cut-offs `χ · ¾/y` and `χ · x/y`. So the operators `XF` cover it, and `Rd` is four of them.
* **`Rd_near`**, `Rd_far`: along the field the bonds grow at twice their size, less the slope of the path: the derivative of `dens₀ ∑ d²` is `2 dens₀ ∑ d² − ∮ ⟨w_θ, w_θ⟩` near the path, and bounded by the bonds everywhere.
* **`Rd_kinetic`**: and the energy of the motion changes at twice its size, near the path.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

open Current

variable {N : ℕ} {χ : ℂ → ℝ} {U : Set ℂ}

/-! ## 1. The vertical field -/

def chA (χ : ℂ → ℝ) (z : ℂ) : ℝ := χ z * (3 / 4 / z.im)
def chB (χ : ℂ → ℝ) (z : ℂ) : ℝ := χ z * (z.re / z.im)

/-- The vertical field, cut off. -/
def vtc (χ : ℂ → ℝ) (z : ℂ) : ℂ := χ z • Complex.I

theorem cut_of_factor (hχ : CutF χ U) {g : ℂ → ℝ} (hg : ContDiffOn ℝ ∞ g upper) (h0 : ∀ z ∈ tileC, 0 ≤ g z) (h1 : ∀ z ∈ tileC, g z ≤ 1) : CutF (fun z => χ z * g z) ∅ where
  smooth := contDiff_of_off hχ.compact hχ.inside (hχ.smooth.contDiffOn.mul hg) fun w hw => by rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  compact := hχ.compact.mul_right
  inside := (tsupport_mul_subset_left).trans hχ.inside
  nonneg z := by
    by_cases hz : z ∈ tsupport χ
    · exact mul_nonneg (hχ.nonneg z) (h0 z (hχ.inside hz))
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  le_one z := by
    by_cases hz : z ∈ tsupport χ
    · exact mul_le_one₀ (hχ.le_one z) (h0 z (hχ.inside hz)) (h1 z (hχ.inside hz))
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]; exact zero_le_one
  isOpen := isOpen_empty
  one z hz := absurd hz (notMem_empty z)

theorem contDiffOn_im_upper : ContDiffOn ℝ ∞ (fun z : ℂ => z.im) upper := Complex.imCLM.contDiff.contDiffOn

theorem cutA (hχ : CutF χ U) : CutF (chA χ) ∅ :=
  cut_of_factor hχ (contDiffOn_const.div contDiffOn_im_upper fun z hz => (show 0 < z.im from hz).ne') (fun z hz => by have := im_tileC hz; positivity) fun z hz => by
    have := im_tileC hz
    exact (div_le_one (by linarith)).2 this

theorem cutB (hχ : CutF χ U) : CutF (chB χ) ∅ :=
  cut_of_factor hχ (Complex.reCLM.contDiff.contDiffOn.div contDiffOn_im_upper fun z hz => (show 0 < z.im from hz).ne') (fun z hz => div_nonneg hz.1.le hz.2.2.2.le) fun z hz => by
    have := im_tileC hz
    exact (div_le_one (by linarith)).2 (by linarith [hz.2.1])

theorem vtc_split (hχ : CutF χ U) (z : ℂ) : vtc χ z = (4 / 3 : ℝ) • vf (chA χ) 0 1 z - vf (chB χ) 1 0 z := by
  by_cases hz : z ∈ tsupport χ
  · have hy : z.im ≠ 0 := (by linarith [im_tileC (hχ.inside hz)] : 0 < z.im).ne'
    apply Complex.ext
    · simp [vtc, vf, chA, chB]; field_simp; ring
    · simp [vtc, vf, chA, chB]; field_simp
  · simp [vtc, vf, chA, chB, image_eq_zero_of_notMem_tsupport hz]

theorem fld_vtc (hχ : CutF χ U) : Fld (vtc χ) (tsupport χ) where
  smooth := hχ.smooth.smul contDiff_const
  compact := hχ.compact
  inside := hχ.inside
  off w hw := by rw [vtc, image_eq_zero_of_notMem_tsupport hw, zero_smul]

theorem divX_vtc (hχ : CutF χ U) (z : ℂ) : divX (vtc χ) z = 4 / 3 * divX (vf (chA χ) 0 1) z - divX (vf (chB χ) 1 0) z := by
  have h1 : DifferentiableAt ℝ (vf (chA χ) 0 1) z := (fld_vf (cutA hχ) 0 1).smooth.differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (vf (chB χ) 1 0) z := (fld_vf (cutB hχ) 1 0).smooth.differentiable (by simp) z
  have e : vtc χ = (4 / 3 : ℝ) • vf (chA χ) 0 1 - vf (chB χ) 1 0 := funext (vtc_split hχ)
  have h3 : ∀ v, fderiv ℝ (vtc χ) z v = (4 / 3 : ℝ) • fderiv ℝ (vf (chA χ) 0 1) z v - fderiv ℝ (vf (chB χ) 1 0) z v := fun v => by
    rw [e, fderiv_sub (h1.const_smul _) h2, fderiv_const_smul h1]; rfl
  rw [divX, divX, divX, h3, h3, vtc_split hχ]
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-! ## 2. The operator -/

/-- The operator of the vertical field. -/
def XV (hχ : CutF χ U) (h : Fin N → ℝ) : Core N →ₗ[ℂ] HN N := ((4 / 3 : ℝ) : ℂ) • XF (cutA hχ) 0 1 h - XF (cutB hχ) 1 0 h

/-- **The operator of the field that points away from the points `q`.** -/
def Rd (hχ : CutF χ U) (q : Fin N → ℂ) : Core N →ₗ[ℂ] HN N := XF hχ 0 1 (fun _ => 1) - XF hχ 1 0 (fun j => (q j).re) - XV hχ fun j => (q j).im

/-- The operator of the constant field `u`. -/
def Cd (hχ : CutF χ U) (u : Fin N → ℂ) : Core N →ₗ[ℂ] HN N := XF hχ 1 0 (fun j => (u j).re) + XV hχ fun j => (u j).im

theorem XV_apply (hχ : CutF χ U) (h : Fin N → ℝ) (F : Core N) : XV hχ h F = ((4 / 3 : ℝ) : ℂ) • XF (cutA hχ) 0 1 h F - XF (cutB hχ) 1 0 h F := rfl

theorem Rd_apply (hχ : CutF χ U) (q : Fin N → ℂ) (F : Core N) : Rd hχ q F = XF hχ 0 1 (fun _ => 1) F - XF hχ 1 0 (fun j => (q j).re) F - XV hχ (fun j => (q j).im) F := rfl

theorem Cd_apply (hχ : CutF χ U) (u : Fin N → ℂ) (F : Core N) : Cd hχ u F = XF hχ 1 0 (fun j => (u j).re) F + XV hχ (fun j => (u j).im) F := rfl

theorem rad_split (hχ : CutF χ U) (q z : ℂ) : χ z • (z - q) = (1 : ℝ) • vf χ 0 1 z - q.re • vf χ 1 0 z - ((4 / 3 * q.im) • vf (chA χ) 0 1 z - q.im • vf (chB χ) 1 0 z) := by
  have h := vtc_split hχ z
  have e : (4 / 3 * q.im) • vf (chA χ) 0 1 z - q.im • vf (chB χ) 1 0 z = q.im • vtc χ z := by rw [h, smul_sub, smul_smul, mul_comm q.im]
  rw [e, vtc, vf, vf]
  apply Complex.ext <;> simp <;> ring

theorem con_split (hχ : CutF χ U) (u z : ℂ) : χ z • u = u.re • vf χ 1 0 z + ((4 / 3 * u.im) • vf (chA χ) 0 1 z - u.im • vf (chB χ) 1 0 z) := by
  have h := vtc_split hχ z
  have e : (4 / 3 * u.im) • vf (chA χ) 0 1 z - u.im • vf (chB χ) 1 0 z = u.im • vtc χ z := by rw [h, smul_sub, smul_smul, mul_comm u.im]
  rw [e, vtc, vf]
  apply Complex.ext <;> simp <;> ring

theorem XF_re_self (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : (⟪cv none F, XF hχ α β h F⟫_ℂ).re = 0 := by
  have a1 := congrArg Complex.re (XF_anti hχ α β h F F)
  rw [Complex.neg_re, ← inner_conj_symm (𝕜 := ℂ) (XF hχ α β h F), Complex.conj_re] at a1
  linarith

theorem Rd_re_self (hχ : CutF χ U) (q : Fin N → ℂ) (F : Core N) : (⟪cv none F, Rd hχ q F⟫_ℂ).re = 0 := by
  rw [Rd_apply, XV_apply, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, XF_re_self]
  ring

/-- The size of the operator. -/
theorem Rd_norm_le (hχ : CutF χ U) {H : ℝ} (hH : 1 ≤ H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (q : Fin N → ℂ), (∀ j, ‖q j‖ ≤ H) → ∀ F : Core N, ‖Rd hχ q F‖ ≤ C * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) := by
  obtain ⟨C₁, h1, H1⟩ := XF_norm_le hχ 0 1
  obtain ⟨C₂, h2, H2⟩ := XF_norm_le hχ 1 0
  obtain ⟨C₃, h3, H3⟩ := XF_norm_le (cutA hχ) 0 1
  obtain ⟨C₄, h4, H4⟩ := XF_norm_le (cutB hχ) 1 0
  refine ⟨(C₁ + C₂ + 4 / 3 * C₃ + C₄) * H, by positivity, fun N q hq F => ?_⟩
  have a1 := H1 N (fun _ => 1) H (fun _ => by rw [abs_one]; exact hH) F
  have a2 := H2 N (fun j => (q j).re) H (fun j => (Complex.abs_re_le_norm _).trans (hq j)) F
  have a3 := H3 N (fun j => (q j).im) H (fun j => (Complex.abs_im_le_norm _).trans (hq j)) F
  have a4 := H4 N (fun j => (q j).im) H (fun j => (Complex.abs_im_le_norm _).trans (hq j)) F
  rw [Rd_apply, XV_apply]
  have b1 := norm_sub_le (XF hχ 0 1 (fun _ => 1) F - XF hχ 1 0 (fun j => (q j).re) F) (((4 / 3 : ℝ) : ℂ) • XF (cutA hχ) 0 1 (fun j => (q j).im) F - XF (cutB hχ) 1 0 (fun j => (q j).im) F)
  have b2 := norm_sub_le (XF hχ 0 1 (fun _ => 1) F) (XF hχ 1 0 (fun j => (q j).re) F)
  have b3 := norm_sub_le (((4 / 3 : ℝ) : ℂ) • XF (cutA hχ) 0 1 (fun j => (q j).im) F) (XF (cutB hχ) 1 0 (fun j => (q j).im) F)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)] at b3
  have e : (C₁ + C₂ + 4 / 3 * C₃ + C₄) * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) = C₁ * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) + C₂ * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) +
      4 / 3 * (C₃ * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖)) + C₄ * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) := by ring
  rw [e]
  linarith

/-- A field that vanishes off the support of the cut-off is bounded in the metric of the half plane. -/
theorem vf_bound (hχ : CutF χ U) (α β : ℝ) {H : ℝ} (hH : 0 ≤ H) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ), |c| ≤ H → ∀ z : ℍ, ‖c • vf χ α β z‖ ≤ z.im * K := by
  obtain ⟨C, hC⟩ := (show HasCompactSupport (vf χ α β) from hχ.compact.smul_right).exists_bound_of_continuous (continuous_vf hχ α β)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨2 * (H * C), by positivity, fun c hc z => ?_⟩
  have hy := z.im_pos
  by_cases hz : (z : ℂ) ∈ tsupport χ
  · have : 3 / 4 ≤ z.im := im_tileC (hχ.inside hz)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ H * C := mul_le_mul hc (hC _) (norm_nonneg _) hH
      _ ≤ _ := by have : 0 ≤ H * C := by positivity
                  nlinarith
  · rw [vf, image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero, norm_zero]; positivity

/-- The current of one piece as an integral, with its integrability. -/
theorem im_piece (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • vf χ α β (z j))) (muN N) ∧
    (⟪cv none F, XF hχ α β h F⟫_ℂ).im = (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • vf χ α β (z j)) ∂muN N).im := by
  obtain ⟨K, hK, hb⟩ := vf_bound hχ α β (H := ∑ j, |h j|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have i := int_field F (D := fun j z => h j • vf χ α β z) (fun j => (continuous_vf hχ α β).const_smul (h j)) hK fun j z => hb (h j) (Finset.single_le_sum (f := fun j => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) z
  exact ⟨i, im_XF hχ α β h F i⟩

theorem Cd_im (hχ : CutF χ U) (u : Fin N → ℂ) (F : Core N) : Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => χ (z j) • u j)) (muN N) ∧
    (⟪cv none F, Cd hχ u F⟫_ℂ).im = (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => χ (z j) • u j) ∂muN N).im := by
  obtain ⟨i1, e1⟩ := im_piece hχ 1 0 (fun j => (u j).re) F
  obtain ⟨i2, e2⟩ := im_piece (cutA hχ) 0 1 (fun j => 4 / 3 * (u j).im) F
  obtain ⟨i3, e3⟩ := im_piece (cutB hχ) 1 0 (fun j => (u j).im) F
  obtain ⟨-, e2'⟩ := im_piece (cutA hχ) 0 1 (fun j => (u j).im) F
  have ep : ∀ z : Fin N → ℍ, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => χ (z j) • u j) = conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (u j).re • vf χ 1 0 (z j)) +
      (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (4 / 3 * (u j).im) • vf (chA χ) 0 1 (z j)) - conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (u j).im • vf (chB χ) 1 0 (z j))) := fun z => by
    rw [← mul_sub, ← mul_add, ← map_sub, ← map_add]
    congr 2
    funext j
    exact con_split hχ (u j) (z j)
  have h43 : (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (4 / 3 * (u j).im) • vf (chA χ) 0 1 (z j)) ∂muN N).im = 4 / 3 * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (u j).im • vf (chA χ) 0 1 (z j)) ∂muN N).im := by
    rw [← Complex.im_ofReal_mul, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [show (fun j => (4 / 3 * (u j).im) • vf (chA χ) 0 1 (z j)) = (4 / 3 : ℝ) • fun j => (u j).im • vf (chA χ) 0 1 (z j) from funext fun j => by rw [Pi.smul_apply, smul_smul], map_smul, Complex.real_smul]
    ring
  refine ⟨(i1.add (i2.sub i3)).congr (ae_of_all _ fun z => (ep z).symm), ?_⟩
  have e5 := integral_add i1 (i2.sub i3)
  simp only [Pi.sub_apply] at e5
  rw [integral_congr_ae (ae_of_all _ ep), e5, integral_sub i2 i3, Complex.add_im, Complex.sub_im, h43, ← e1, ← e2', ← e3, Cd_apply, XV_apply, inner_add_right, inner_sub_right, inner_smul_right]
  simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]

theorem Rd_im (hχ : CutF χ U) (q : Fin N → ℂ) (F : Core N) : (⟪cv none F, Rd hχ q F⟫_ℂ).im = (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) ∂muN N).im := by
  obtain ⟨i1, e1⟩ := im_piece hχ 0 1 (fun _ => 1) F
  obtain ⟨i2, e2⟩ := Cd_im hχ q F
  have e : Rd hχ q F = XF hχ 0 1 (fun _ => 1) F - Cd hχ q F := by rw [Rd_apply, Cd_apply]; abel
  rw [e, inner_sub_right, Complex.sub_im, e1, e2, ← Complex.sub_im, ← integral_sub i1 i2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← mul_sub, ← map_sub]
  congr 2
  funext j
  rw [Pi.sub_apply, vf, one_smul, ← smul_sub]
  simp

/-! ## 3. The bonds along the field -/

/-- One bond, along any two vectors at its ends. -/
theorem sqd_fst (z w : ℍ) (v : ℂ) : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (v, 0) = -2 * pair z v (lf z ((w : ℂ) - z)) := by
  have hy : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  have h := fderiv_sqd_fst (fA z v) (fB z v) z w
  rwa [motF_fld hy, cur_fld hy] at h

theorem abs_re_mul_le (a b : ℂ) : |(conj a * b).re| ≤ ‖a‖ * ‖b‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])

set_option maxHeartbeats 1000000 in
/-- **One bond near the path**: twice its square, less the product of the step of the path with the step. -/
theorem bond_rad {z w : ℍ} {p q : ℂ} {ρ R : ℝ} (hz : 1 / 2 ≤ z.im) (hw : 1 / 2 ≤ w.im) (h1 : ‖(z : ℂ) - p‖ ≤ ρ) (h2 : ‖(w : ℂ) - q‖ ≤ ρ) (hR : ‖(w : ℂ) - z‖ ≤ R) :
    |fderiv ℝ sqd ((z : ℂ), (w : ℂ)) ((z : ℂ) - p, (w : ℂ) - q) - 2 * dist z w ^ 2 + 2 * pair z (q - p) (lf z ((w : ℂ) - z))| ≤
      (48 * (1 + (2 * R + 1 + 2 * R ^ 2) * R) + 48 * (2 * R + 1 + 2 * R ^ 2) * (1 + (2 * R + 1 + 2 * R ^ 2) * R)) * (ρ + ‖q - p‖) * ‖(w : ℂ) - z‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * R + 1 + 2 * R ^ 2 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ, Δ = (w : ℂ) - z := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = lf z ((w : ℂ) - z) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = lf w ((z : ℂ) - w) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hQ0 : 1 ≤ Q := by rw [hQ]; nlinarith [sq_nonneg R]
  have b1 : ‖f - Δ‖ ≤ Q * ‖Δ‖ ^ 2 := by rw [hf, hΔ, hQ]; exact lf_sub_le hz hw hR
  have b2 : ‖g + Δ‖ ≤ Q * ‖Δ‖ ^ 2 := by
    have := lf_sub_le (R := R) hw hz (by rw [norm_sub_rev]; exact hR)
    rw [norm_sub_rev (z : ℂ) w, ← hg, ← hΔ] at this
    rw [hQ]
    refine le_trans (le_of_eq ?_) this
    congr 1; rw [hΔ]; ring
  have e1 : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) ((z : ℂ) - p, (w : ℂ) - q) = -2 * pair z ((z : ℂ) - p) f - 2 * pair w ((w : ℂ) - q) g := by
    have s : (((z : ℂ) - p, (w : ℂ) - q) : ℂ × ℂ) = ((z : ℂ) - p, 0) + (0, (w : ℂ) - q) := by ext <;> simp
    rw [s, map_add, sqd_fst, fderiv_sqd_snd (coe_mem_upp z w)]
    have := sqd_fst w z ((w : ℂ) - q)
    rw [show (((z : ℂ), (w : ℂ)) : ℂ × ℂ).swap = ((w : ℂ), (z : ℂ)) from rfl, this, ← hf, ← hg]; ring
  have hy := z.im_pos
  have hy' := w.im_pos
  have e2 : dist z w ^ 2 = (conj f * f).re / z.im ^ 2 := by
    have := lf_len z w
    rw [← hf] at this
    have h3 : (conj f * f).re = ‖f‖ ^ 2 := by rw [Complex.conj_mul']; norm_cast
    rw [h3, this]; field_simp
  rw [e1, ← hf, e2, pair, pair, pair, ← hΔ]
  rw [← hΔ] at hR
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Δ‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have nf : ‖f‖ ≤ (1 + Q * R) * a := by
    have := norm_add_le (f - Δ) Δ
    rw [sub_add_cancel] at this
    have h4 : ‖Δ‖ ^ 2 ≤ R * ‖Δ‖ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    rw [ha]; nlinarith
  have hyy : |(w.im ^ 2)⁻¹ - (z.im ^ 2)⁻¹| ≤ 16 * a := by
    have c1 : |z.im - w.im| ≤ a := by
      have := Complex.abs_im_le_norm Δ
      rw [hΔ, Complex.sub_im, ← hΔ, ← ha] at this
      rw [abs_sub_comm]; exact this
    have c2 : (w.im ^ 2)⁻¹ - (z.im ^ 2)⁻¹ = (z.im - w.im) * (z.im⁻¹ * (w.im⁻¹ * w.im⁻¹) + z.im⁻¹ * (z.im⁻¹ * w.im⁻¹)) := by field_simp; ring
    have c3 : z.im⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy (by norm_num)]; linarith
    have c4 : w.im⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy' (by norm_num)]; linarith
    have c5 : 0 < z.im⁻¹ := by positivity
    have c6 : 0 < w.im⁻¹ := by positivity
    have c7 : z.im⁻¹ * (w.im⁻¹ * w.im⁻¹) ≤ 2 * (2 * 2) := by gcongr
    have c8 : z.im⁻¹ * (z.im⁻¹ * w.im⁻¹) ≤ 2 * (2 * 2) := by gcongr
    rw [c2, abs_mul, abs_of_pos (show 0 < z.im⁻¹ * (w.im⁻¹ * w.im⁻¹) + z.im⁻¹ * (z.im⁻¹ * w.im⁻¹) by positivity)]
    calc _ ≤ a * (2 * (2 * 2) + 2 * (2 * 2)) := mul_le_mul c1 (by linarith) (by positivity) ha0
      _ = _ := by ring
  have i1 : (z.im ^ 2)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have i2 : (w.im ^ 2)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have i1' : 0 < (z.im ^ 2)⁻¹ := by positivity
  have i2' : 0 < (w.im ^ 2)⁻¹ := by positivity
  have key : -2 * ((conj ((z : ℂ) - p) * f).re / z.im ^ 2) - 2 * ((conj ((w : ℂ) - q) * g).re / w.im ^ 2) - 2 * ((conj f * f).re / z.im ^ 2) + 2 * ((conj (q - p) * f).re / z.im ^ 2) =
      -2 * ((conj (f - Δ) * f).re * (z.im ^ 2)⁻¹) + 2 * ((conj ((w : ℂ) - q) * f).re * ((w.im ^ 2)⁻¹ - (z.im ^ 2)⁻¹)) - 2 * ((conj ((w : ℂ) - q) * ((f - Δ) + (g + Δ))).re * (w.im ^ 2)⁻¹) := by
    rw [hΔ]
    simp only [div_eq_mul_inv, map_sub, sub_mul, mul_add, mul_sub, add_mul, Complex.sub_re, Complex.add_re]
    ring
  have hcoe : ((z : ℂ).im, (w : ℂ).im) = (z.im, w.im) := rfl
  simp only [coe_im]
  rw [key]
  have t1 : |(conj (f - Δ) * f).re * (z.im ^ 2)⁻¹| ≤ Q * a ^ 2 * ((1 + Q * R) * a) * 4 := by
    rw [abs_mul, abs_of_pos i1']
    refine mul_le_mul ((abs_re_mul_le _ _).trans (mul_le_mul (ha ▸ b1) nf (norm_nonneg _) (by positivity))) i1 i1'.le (by positivity)
  have t2 : |(conj ((w : ℂ) - q) * f).re * ((w.im ^ 2)⁻¹ - (z.im ^ 2)⁻¹)| ≤ ρ * ((1 + Q * R) * a) * (16 * a) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_re_mul_le _ _).trans (mul_le_mul h2 nf (norm_nonneg _) hρ0)) hyy (abs_nonneg _) (by positivity)
  have t3 : |(conj ((w : ℂ) - q) * ((f - Δ) + (g + Δ))).re * (w.im ^ 2)⁻¹| ≤ ρ * (2 * (Q * a ^ 2)) * 4 := by
    rw [abs_mul, abs_of_pos i2']
    refine mul_le_mul ((abs_re_mul_le _ _).trans (mul_le_mul h2 ((norm_add_le _ _).trans ?_) (norm_nonneg _) hρ0)) i2 i2'.le (by positivity)
    rw [ha]; linarith
  -- the step is at most the distances and the step of the path
  have hΔb : a ≤ 2 * ρ + ‖q - p‖ := by
    have e3 : Δ = ((w : ℂ) - q) - ((z : ℂ) - p) + (q - p) := by rw [hΔ]; ring
    rw [ha, e3]
    have n1 := norm_add_le (((w : ℂ) - q) - ((z : ℂ) - p)) (q - p)
    have n2 := norm_sub_le ((w : ℂ) - q) ((z : ℂ) - p)
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = ‖q - p‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  rw [← hd] at hΔb ⊢
  rw [← hQ]
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + Q * R := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; have : 0 ≤ Q * R := by positivity
                         linarith
  rw [← hS] at t1 t2 ⊢
  have u1 : Q * a ^ 2 * (S * a) * 4 ≤ 4 * (Q * S) * a ^ 2 * (2 * ρ + d) := by
    have : 0 ≤ 4 * (Q * S) * a ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hΔb this
    linarith
  have u2 := abs_le.1 t1
  have u3 := abs_le.1 t2
  have u4 := abs_le.1 t3
  have v1 : 0 ≤ S * a ^ 2 * ρ := by positivity
  have v2 : 0 ≤ S * a ^ 2 * d := by positivity
  have v3 : 0 ≤ Q * S * a ^ 2 * ρ := by positivity
  have v4 : 0 ≤ Q * S * a ^ 2 * d := by positivity
  have v5 : Q * a ^ 2 * ρ ≤ Q * S * a ^ 2 * ρ := by
    have := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ Q * a ^ 2 * ρ by positivity)
    linarith
  rw [← ha]
  rw [abs_le]
  constructor <;> linarith [u2.1, u2.2, u3.1, u3.2, u4.1, u4.2]

variable {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} {n : ℕ}

/-- The product of the slope of the path with the steps is its energy, near the path. -/
theorem path_slope_near (hL : 0 < L) (hστ : σ ≤ τ) (hw : Path L σ τ w) (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, ∀ (n : ℕ) (z : Fin (n + 1) → ℍ) (ρ : ℝ), 1 ≤ n → ρ ≤ ρ₀ →
    (∀ j, ‖(z j : ℂ) - smp' L n w t j‖ ≤ ρ) → |∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) - ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ))| ≤ C * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  obtain ⟨C₂, ρ₂, hC₂, hρ₂, H2⟩ := steps_near hL hστ hw 1 0
  obtain ⟨C₃, ρ₃, hC₃, hρ₃, H3⟩ := steps_near hL hστ hw 0 1
  obtain ⟨G, hG, hb⟩ := Along.bounds hL hw hw.along_dθ hw.along_dθ
  obtain ⟨R, M, ρ₄, hR0, -, hρ₄, hR⟩ := hw.exists_bounds hL hχ.isOpen hU
  refine ⟨C₂ * G + C₃ * G, min ρ₂ (min ρ₃ ρ₄), by positivity, by positivity, fun t ht n z ρ hn hρ hj => ?_⟩
  have p2 : ρ ≤ ρ₂ := hρ.trans (min_le_left _ _)
  have p3 : ρ ≤ ρ₃ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have p4 : ρ ≤ ρ₄ := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have pA : Function.Periodic (fun x => fA (w (t, x)) (dθ w (t, x))) L := fun x => by simp only [hw.periodic t ht x, hw.along_dθ.periodic t ht x]
  have pB : Function.Periodic (fun x => fB (w (t, x)) (dθ w (t, x))) L := fun x => by simp only [hw.periodic t ht x, hw.along_dθ.periodic t ht x]
  have a2 := H2 _ G (hb t ht).1.1 (hb t ht).1.2 pA t ht n z ρ hn p2 hj
  have a3 := H3 _ G (hb t ht).2.1.1 (hb t ht).2.1.2 pB t ht n z ρ hn p3 hj
  have hw0 : ∀ x, (w (t, x)).im ≠ 0 := fun x => (hw.im_pos ht x).ne'
  have cθ := (hw.slice ht).2
  have cw : Continuous fun x => w (t, x) := continuous_iff_continuousAt.2 fun x => ((hw.slice ht).1 x).continuousAt
  have cA : Continuous fun x => fA (w (t, x)) (dθ w (t, x)) := (Complex.continuous_re.comp cθ).sub (((Complex.continuous_im.comp cθ).div (Complex.continuous_im.comp cw) hw0).mul (Complex.continuous_re.comp cw))
  have cB : Continuous fun x => fB (w (t, x)) (dθ w (t, x)) := (Complex.continuous_im.comp cθ).div (Complex.continuous_im.comp cw) hw0
  have cc : ∀ α β : ℝ, Continuous fun x => cur α β (w (t, x)) (dθ w (t, x)) := fun α β => by
    unfold cur
    exact (Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_const.add (continuous_const.mul cw))).mul cθ)).div ((Complex.continuous_im.comp cw).pow 2) fun x => pow_ne_zero 2 (hw0 x)
  have eI : (∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ))) = (∫ θ in (0 : ℝ)..L, fA (w (t, θ)) (dθ w (t, θ)) * cur 1 0 (w (t, θ)) (dθ w (t, θ))) + ∫ θ in (0 : ℝ)..L, fB (w (t, θ)) (dθ w (t, θ)) * cur 0 1 (w (t, θ)) (dθ w (t, θ)) := by
    refine Eq.trans ?_ (intervalIntegral.integral_add ((cA.mul (cc 1 0)).intervalIntegrable 0 L) ((cB.mul (cc 0 1)).intervalIntegrable 0 L))
    refine intervalIntegral.integral_congr fun x _ => ?_
    show _ = fA (w (t, x)) (dθ w (t, x)) * cur 1 0 (w (t, x)) (dθ w (t, x)) + fB (w (t, x)) (dθ w (t, x)) * cur 0 1 (w (t, x)) (dθ w (t, x))
    rw [← cur_split, cur_fld (hw0 x)]
  have eS : ∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) =
      ∑ j : Fin (n + 1), fA (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 1 0 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) +
        ∑ j : Fin (n + 1), fB (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 0 1 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj' : ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ := hj j
    rw [← cur_split, siteF, vf, hχ.one _ ((hR t ht _).2.2 _ (hj'.trans p4)), one_smul]
    rfl
  rw [eI, eS]
  rw [abs_le] at a2 a3 ⊢
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]

/-- The slope of the path has one Lipschitz constant. -/
theorem slope_lip (hL : 0 < L) (hw : Path L σ τ w) : ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Icc σ τ, ∀ x a : ℝ, 0 ≤ a → ‖w (t, x + a) - w (t, x) - a • dθ w (t, x)‖ ≤ G * a * a := by
  have hu := hw.along_dθ
  obtain ⟨G₁, g1, H1⟩ := slab_lip hL (Φ := fun r => (dθ w r).re) (fun r hr => smooth_re hu.smooth hr) fun t ht x => by simp only [hu.periodic t ht x]
  obtain ⟨G₂, g2, H2⟩ := slab_lip hL (Φ := fun r => (dθ w r).im) (fun r hr => smooth_im hu.smooth hr) fun t ht x => by simp only [hu.periodic t ht x]
  refine ⟨G₁ + G₂, by positivity, fun t ht x a ha => ?_⟩
  have hd := (hw.slice ht).1
  have h1 : ∀ y ∈ Icc x (x + a), HasDerivWithinAt (fun y => w (t, y) - (y - x) • dθ w (t, x)) (dθ w (t, y) - dθ w (t, x)) (Icc x (x + a)) y := fun y _ => by
    have := (hd y).sub (((hasDerivAt_id y).sub_const x).smul_const (dθ w (t, x)))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have h2 : ∀ y ∈ Icc x (x + a), ‖dθ w (t, y) - dθ w (t, x)‖ ≤ (G₁ + G₂) * a := fun y hy => by
    have c1 := (H1 t ht).2 y x
    have c2 := (H2 t ht).2 y x
    have c3 : |y - x| ≤ a := by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have c4 := mul_le_mul_of_nonneg_left c3 g1
    have c5 := mul_le_mul_of_nonneg_left c3 g2
    linarith
  have h3 := (convex_Icc x (x + a)).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  simp only [sub_self, zero_smul, sub_zero, add_sub_cancel_left, Real.norm_of_nonneg ha] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1; abel

set_option maxHeartbeats 1000000 in
/-- **The bonds along the field, near the path.** -/
theorem Rd_near (hL : 0 < L) (hστ : σ ≤ τ) (hw : Path L σ τ w) (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, ∀ (n : ℕ) (z : Fin (n + 1) → ℍ) (ρ : ℝ), 1 ≤ n → 0 ≤ ρ → ρ ≤ ρ₀ →
    (∀ j, ‖(z j : ℂ) - smp' L n w t j‖ ≤ ρ) → |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - smp' L n w t j)) - 2 * (dens₀ L n * coupling z) + ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ))| ≤
      C * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, H1⟩ := path_slope_near hL hστ hw hχ hU
  obtain ⟨G, hG, HG⟩ := slope_lip hL hw
  obtain ⟨B, hB, hb⟩ := Along.bounds hL hw hw.along_dθ hw.along_dθ
  obtain ⟨R, M, ρ₄, hR0, hM0, hρ₄, hR⟩ := hw.exists_bounds hL hχ.isOpen hU
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (R + 1) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 48 * (1 + (2 * P + 1 + 2 * P ^ 2) * P) + 48 * (2 * P + 1 + 2 * P ^ 2) * (1 + (2 * P + 1 + 2 * P ^ 2) * P) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K * (1 + M * L) * (2 * (R + 1) ^ 2) + 2 * (G * L + 2 * B) * (L / 2 + 1) + C₁, min ρ₁ (min ρ₄ (1 / 4)), by positivity, by positivity, fun t ht n z ρ hn hρ0 hρ hj => ?_⟩
  have r1 : ρ ≤ ρ₁ := hρ.trans (min_le_left _ _)
  have r4 : ρ ≤ ρ₄ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r5 : ρ ≤ 1 / 4 := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hda : dens₀ L n * a = 1 / 2 := by rw [ha, dens₀]; field_simp
  have hd := dens₀_nonneg hL n
  have hzj : ∀ j : Fin (n + 1), ‖(z j : ℂ) - w (t, j * a)‖ ≤ ρ := fun j => by rw [ha]; exact hj j
  have hχ1 : ∀ j, χ (z j) = 1 := fun j => hχ.one _ ((hR t ht _).2.2 _ ((hj j).trans r4))
  have hi : ∀ x, 3 / 4 ≤ (w (t, x)).im := fun x => im_tileC (hw.inside t ht x)
  have hzi : ∀ j, 1 / 2 ≤ (z j).im := fun j => by
    have a1 := (Complex.abs_im_le_norm _).trans (hzj j)
    rw [Complex.sub_im] at a1
    have a2 := (abs_le.1 a1).1
    have a3 := hi (j * a)
    have a4 : (z j : ℂ).im = (z j).im := rfl
    linarith
  have hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R + 1 := fun j => by
    have := norm_add_le ((z j : ℂ) - w (t, j * a)) (w (t, j * a))
    rw [sub_add_cancel] at this
    linarith [hzj j, (hR t ht (j * a)).1]
  have hnx : ∀ l : Fin (n + 1), w (t, (finRotate (n + 1) l : ℕ) * a) = w (t, (l : ℕ) * a + a) := fun l => by rw [ha]; exact per_next (f := fun x => w (t, x)) (fun x => hw.periodic t ht x) l
  -- the step of the path
  have hδ1 : ∀ l : Fin (n + 1), ‖w (t, (l : ℕ) * a + a) - w (t, (l : ℕ) * a)‖ ≤ M * a := fun l => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => w (t, x)) (fun x _ => ((hw.slice ht).1 x).hasDerivWithinAt) (fun x _ => (hR t ht x).2.1) (mem_univ ((l : ℕ) * a)) (mem_univ ((l : ℕ) * a + a))
    simpa [abs_of_pos ha0] using this
  -- the bonds
  have hbond : ∀ l : Fin (n + 1), |fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) ((z l : ℂ) - w (t, l * a), (z (finRotate (n + 1) l) : ℂ) - w (t, (finRotate (n + 1) l : ℕ) * a)) - 2 * ManyPoints.gap l z ^ 2 +
      2 * pair (z l) (w (t, (l : ℕ) * a + a) - w (t, (l : ℕ) * a)) (stepF z l)| ≤ K * (ρ + M * a) * (2 * (R + 1) ^ 2 * ManyPoints.gap l z ^ 2) := fun l => by
    have h1 := bond_rad (R := P) (hzi l) (hzi (finRotate (n + 1) l)) (hzj l) (hzj (finRotate (n + 1) l)) ((norm_sub_le _ _).trans (by rw [hP]; linarith [hzR l, hzR (finRotate (n + 1) l)]))
    rw [← hK, hnx l] at h1
    have h2 := norm_sq_step_le (hzR l) (hzR (finRotate (n + 1) l))
    rw [hnx l]
    refine h1.trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hδ1 l]) hK0) h2 (by positivity) (by positivity)
  have e1 : fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - smp' L n w t j)) = ∑ l : Fin (n + 1), fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) ((z l : ℂ) - w (t, l * a), (z (finRotate (n + 1) l) : ℂ) - w (t, (finRotate (n + 1) l : ℕ) * a)) := by
    rw [fderiv_cpl_bonds]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hχ1, hχ1, one_smul, one_smul, smp', smp', ha]
  obtain ⟨S₁, hS₁⟩ : ∃ S, S = ∑ l : Fin (n + 1), pair (z l) (w (t, (l : ℕ) * a + a) - w (t, (l : ℕ) * a)) (stepF z l) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = dens₀ L n * coupling z := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact mul_nonneg hd (ManyPoints.coupling_nonneg _ z)
  have s1 : |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - smp' L n w t j)) - 2 * V + 2 * (dens₀ L n * S₁)| ≤ K * (ρ + M * a) * (2 * (R + 1) ^ 2) * V := by
    have e2 : dens₀ L n * fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - smp' L n w t j)) - 2 * V + 2 * (dens₀ L n * S₁) = dens₀ L n * ∑ l : Fin (n + 1), (fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) ((z l : ℂ) - w (t, l * a), (z (finRotate (n + 1) l) : ℂ) - w (t, (finRotate (n + 1) l : ℕ) * a)) - 2 * ManyPoints.gap l z ^ 2 +
        2 * pair (z l) (w (t, (l : ℕ) * a + a) - w (t, (l : ℕ) * a)) (stepF z l)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← e1, ← hS₁, hV, coupling]; ring
    rw [e2, abs_mul, abs_of_nonneg hd]
    calc _ ≤ dens₀ L n * ∑ l : Fin (n + 1), K * (ρ + M * a) * (2 * (R + 1) ^ 2 * ManyPoints.gap l z ^ 2) := mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hbond l)) hd
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hV, coupling]; ring
  -- the steps of the path by its slope
  have s2 : |2 * (dens₀ L n * S₁) - ∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j)| ≤ 2 * (G * a + 2 * B * ρ) * (L / 2 + V) := by
    have e3 : 2 * (dens₀ L n * S₁) - ∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) = ∑ j, pair (z j) ((2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - siteF L n χ w (dθ w) t z j) (stepF z j) := by
      rw [hS₁, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Along.pair_eq, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [e3]
    have b1 : ∀ j : Fin (n + 1), |pair (z j) ((2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - siteF L n χ w (dθ w) t z j) (stepF z j)| ≤ 2 * (G * a + 2 * B * ρ) * ManyPoints.gap j z := fun j => by
      have hy := (z j).im_pos
      have hyj := hzi j
      have c1 : ‖(2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - dθ w (t, (j : ℕ) * a)‖ ≤ G * a := by
        have c2 := HG t ht ((j : ℕ) * a) a ha0.le
        have c3 : (2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - dθ w (t, (j : ℕ) * a) = (2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a) - a • dθ w (t, (j : ℕ) * a)) := by
          rw [smul_sub (2 * dens₀ L n) _ (a • _), smul_smul, show 2 * dens₀ L n * a = 1 by linarith, one_smul]
        rw [c3, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ 2 * dens₀ L n * (G * a * a) := mul_le_mul_of_nonneg_left c2 (by positivity)
          _ = 2 * (dens₀ L n * a) * (G * a) := by ring
          _ = _ := by rw [hda]; ring
      have c4 : ‖dθ w (t, (j : ℕ) * a) - siteF L n χ w (dθ w) t z j‖ ≤ B * ρ := by
        have hwj : (w (t, (j : ℕ) * a)).im ≠ 0 := (hw.im_pos ht _).ne'
        have c5 : siteF L n χ w (dθ w) t z j = motF (fA (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a))) (fB (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a))) (z j) := by rw [siteF, vf, hχ1, one_smul, ha]; rfl
        have c6 : dθ w (t, (j : ℕ) * a) - siteF L n χ w (dθ w) t z j = -((fB (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a)) : ℝ) : ℂ) * ((z j : ℂ) - w (t, (j : ℕ) * a)) := by
          have c7 : ((fA (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a)) : ℝ) : ℂ) + ((fB (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a)) : ℝ) : ℂ) * w (t, (j : ℕ) * a) = dθ w (t, (j : ℕ) * a) := motF_fld hwj _
          have c8 : siteF L n χ w (dθ w) t z j = ((fA (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a)) : ℝ) : ℂ) + ((fB (w (t, (j : ℕ) * a)) (dθ w (t, (j : ℕ) * a)) : ℝ) : ℂ) * z j := c5
          rw [c8]
          linear_combination -c7
        rw [c6, norm_mul, norm_neg, Complex.norm_real]
        exact mul_le_mul ((hb t ht).2.1.1 _) (hzj j) (norm_nonneg _) hB
      have c7 : ‖(2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - siteF L n χ w (dθ w) t z j‖ ≤ G * a + B * ρ := by
        rw [← sub_add_sub_cancel _ (dθ w (t, (j : ℕ) * a))]
        exact (norm_add_le _ _).trans (add_le_add c1 c4)
      have c8 : ‖stepF z j‖ = (z j).im * ManyPoints.gap j z := lf_len (z j) (z (finRotate (n + 1) j))
      have hg0 := ManyPoints.gap_nonneg j z
      rw [pair, abs_div, abs_of_pos (show (0 : ℝ) < (z j : ℂ).im ^ 2 by exact pow_pos hy 2), div_le_iff₀ (by exact pow_pos hy 2)]
      have c9 := (abs_re_mul_le ((2 * dens₀ L n) • (w (t, (j : ℕ) * a + a) - w (t, (j : ℕ) * a)) - siteF L n χ w (dθ w) t z j) (stepF z j)).trans (mul_le_mul_of_nonneg_right c7 (norm_nonneg _))
      refine c9.trans ?_
      rw [c8, show (z j : ℂ).im = (z j).im from rfl]
      have d1 : 0 ≤ G * a + B * ρ := by positivity
      have d2 : 0 ≤ (G * a + B * ρ) * ((z j).im * ManyPoints.gap j z) := by positivity
      have d3 : (G * a + B * ρ) * ((z j).im * ManyPoints.gap j z) ≤ (G * a + B * ρ) * ((z j).im * ManyPoints.gap j z) * (2 * (z j).im) := le_mul_of_one_le_right d2 (by linarith)
      have d4 : 0 ≤ B * ρ * (ManyPoints.gap j z * (z j).im ^ 2) := by positivity
      nlinarith
    calc _ ≤ ∑ j : Fin (n + 1), 2 * (G * a + 2 * B * ρ) * ManyPoints.gap j z := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => b1 j)
      _ = 2 * (G * a + 2 * B * ρ) * ∑ j, ManyPoints.gap j z := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hV]; exact sum_le_dens hL n fun l => ManyPoints.gap l z) (by positivity)
  have s3 := H1 t ht n z ρ hn r1 hj
  rw [← hV] at s3 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have has : a = L * s := by rw [ha, hs]; ring
  rw [← hs] at s3 ⊢
  rw [has] at s1 s2
  have f1 : K * (ρ + M * (L * s)) * (2 * (R + 1) ^ 2) * V ≤ K * (1 + M * L) * (2 * (R + 1) ^ 2) * (ρ + s) * (1 + V) := by
    have : ρ + M * (L * s) ≤ (1 + M * L) * (ρ + s) := by
      have : 0 ≤ M * L * ρ := by positivity
      linarith
    calc _ ≤ K * ((1 + M * L) * (ρ + s)) * (2 * (R + 1) ^ 2) * (1 + V) := by gcongr; linarith
      _ = _ := by ring
  have f2 : 2 * (G * (L * s) + 2 * B * ρ) * (L / 2 + V) ≤ 2 * (G * L + 2 * B) * (L / 2 + 1) * (ρ + s) * (1 + V) := by
    have g1 : G * (L * s) + 2 * B * ρ ≤ (G * L + 2 * B) * (ρ + s) := by
      have : 0 ≤ G * L * ρ := by positivity
      have : 0 ≤ 2 * B * s := by positivity
      linarith
    have g2 : L / 2 + V ≤ (L / 2 + 1) * (1 + V) := by
      have : 0 ≤ L / 2 * V := by positivity
      linarith
    calc _ ≤ 2 * ((G * L + 2 * B) * (ρ + s)) * ((L / 2 + 1) * (1 + V)) := by gcongr
      _ = _ := by ring
  rw [abs_le] at s1 s2 s3 ⊢
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

/-- The bonds along one piece are bounded by the bonds, for weights with one Lipschitz constant. -/
theorem flux_gen (hL : 0 < L) (hχ : CutF χ U) (α β : ℝ) {K₀ K₁ : ℝ} (k0 : 0 ≤ K₀) (k1 : 0 ≤ K₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : Fin (n + 1) → ℝ), (∀ j, |h j| ≤ K₀) → (∀ j, |h (finRotate (n + 1) j) - h j| ≤ K₁ * (L / ((n : ℝ) + 1))) → ∀ z : Fin (n + 1) → ℍ,
    |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => h j • vf χ α β (z j))| ≤ C * (1 + dens₀ L n * coupling z) := by
  obtain ⟨Λ, B, hΛ0, hB0, hΛ, hB⟩ := hχ.exists_lip α β
  refine ⟨2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * Λ), by positivity, fun n h hK₀ hK₁ z => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := dens₀_nonneg hL n
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hda : dens₀ L n * a = 1 / 2 := by rw [ha, dens₀]; field_simp
  have b1 : ∀ l : Fin (n + 1), |(h l * χ (z l) - h (finRotate (n + 1) l) * χ (z (finRotate (n + 1) l))) * fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) (motF α β (z l), 0)| ≤
      2 * B * (K₁ * a * ManyPoints.gap l z + K₀ * Λ * ManyPoints.gap l z ^ 2) := fun l => by
    refine (bond_all hχ.nonneg hχ.le_one hB0 hΛ hB (hK₀ _) (e := K₁ * a) ?_ (z l) (z (finRotate (n + 1) l))).trans (le_of_eq (by rw [ManyPoints.gap]; ring))
    rw [abs_sub_comm, ha]; exact hK₁ l
  rw [fderiv_cpl_vf, abs_mul, abs_of_nonneg hd]
  have b2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => b1 l)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b2
  have s1 : ∑ l, ManyPoints.gap l z ≤ L / 2 + dens₀ L n * coupling z := sum_le_dens hL n fun l => ManyPoints.gap l z
  have hv0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd (ManyPoints.coupling_nonneg _ z)
  refine (mul_le_mul_of_nonneg_left b2 hd).trans ?_
  rw [show ∑ l, ManyPoints.gap l z ^ 2 = coupling z from rfl]
  obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
  rw [← hv] at s1 hv0 ⊢
  calc _ = 2 * B * (K₁ * (dens₀ L n * a) * ∑ l, ManyPoints.gap l z + K₀ * Λ * (dens₀ L n * coupling z)) := by ring
    _ = 2 * B * (K₁ / 2 * ∑ l, ManyPoints.gap l z + K₀ * Λ * v) := by rw [hda, ← hv]; ring
    _ ≤ 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * Λ * v) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ 2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * Λ) * (1 + v) - 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * Λ * v) := by ring_nf; positivity
      linarith

/-- The four pieces of the field, as vectors. -/
theorem rad_pieces (hχ : CutF χ U) (q : Fin N → ℂ) (z : Fin N → ℍ) : (fun j => χ (z j) • ((z j : ℂ) - q j)) = (fun j => (1 : ℝ) • vf χ 0 1 (z j)) - (fun j => (q j).re • vf χ 1 0 (z j)) -
    ((fun j => (4 / 3 * (q j).im) • vf (chA χ) 0 1 (z j)) - fun j => (q j).im • vf (chB χ) 1 0 (z j)) := funext fun j => rad_split hχ (q j) (z j)

/-- **The bonds along the field, for all positions.** -/
theorem Rd_far (hL : 0 < L) (hχ : CutF χ U) {K₀ K₁ : ℝ} (k0 : 1 ≤ K₀) (k1 : 0 ≤ K₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : Fin (n + 1) → ℂ), (∀ j, ‖q j‖ ≤ K₀) → (∀ j, ‖q (finRotate (n + 1) j) - q j‖ ≤ K₁ * (L / ((n : ℝ) + 1))) → ∀ z : Fin (n + 1) → ℍ,
    |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j))| ≤ C * (1 + dens₀ L n * coupling z) := by
  have k0' : 0 ≤ K₀ := by linarith
  obtain ⟨C₁, h1, H1⟩ := flux_gen hL hχ 0 1 k0' k1
  obtain ⟨C₂, h2, H2⟩ := flux_gen hL hχ 1 0 k0' k1
  obtain ⟨C₃, h3, H3⟩ := flux_gen hL (cutA hχ) 0 1 (K₀ := 4 / 3 * K₀) (K₁ := 4 / 3 * K₁) (by positivity) (by positivity)
  obtain ⟨C₄, h4, H4⟩ := flux_gen hL (cutB hχ) 1 0 k0' k1
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun n q hq hq' z => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have a1 := H1 n (fun _ => 1) (fun _ => by rw [abs_one]; exact k0) (fun _ => by rw [sub_self, abs_zero]; positivity) z
  have a2 := H2 n (fun j => (q j).re) (fun j => (Complex.abs_re_le_norm _).trans (hq j)) (fun j => by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hq' j)) z
  have a3 := H3 n (fun j => 4 / 3 * (q j).im) (fun j => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hq j)) (by norm_num))
    (fun j => by rw [← mul_sub, ← Complex.sub_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), mul_assoc]; exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hq' j)) (by norm_num)) z
  have a4 := H4 n (fun j => (q j).im) (fun j => (Complex.abs_im_le_norm _).trans (hq j)) (fun j => by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hq' j)) z
  rw [rad_pieces hχ q z, map_sub, map_sub, map_sub]
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The bonds along a field times the square of the state are integrable. -/
theorem int_dcpl (F : Core N) {v : Fin N → ℂ → ℂ} (hv : ∀ j, Continuous (v j)) {C : ℝ} (h : ∀ z : Fin N → ℍ, |fderiv ℝ cpl (cz z) (fun j => v j (z j))| ≤ C * (1 + coupling z)) : Integrable (fun z => fderiv ℝ cpl (cz z) (fun j => v j (z j)) * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  refine (((int_F F).add (int_VF F)).const_mul C).mono' ((continuous_fderiv_cpl hv).aestronglyMeasurable.mul (int_F F).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ‖F.1 (cz z)‖ ^ 2 by positivity), Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right (h z) (by positivity)).trans (le_of_eq (by ring))

theorem cont_int_piece (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : Integrable (fun z => fderiv ℝ cpl (cz z) (fun j => h j • vf χ α β (z j)) * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  obtain ⟨C, h0, h1, h2, -⟩ := (fld_vf hχ α β).bounds
  refine int_dcpl F (v := fun j z => h j • vf χ α β z) (fun j => (continuous_vf hχ α β).const_smul (h j)) (C := (∑ j, |h j|) * (4 * C) * (N + 1)) fun z => ?_
  have e : (fun j => h j • vf χ α β (z j)) = ∑ j, h j • (Pi.single j (vf χ α β (z j)) : Fin N → ℂ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
    simp
  have hc := ManyPoints.coupling_nonneg N z
  rw [e, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul, smul_eq_mul, abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((fderiv_cpl_le j z h0 (h1 (z j)) (h2 (z j))).trans ?_) (abs_nonneg _)
  have : (N : ℝ) + coupling z ≤ (N + 1) * (1 + coupling z) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc _ ≤ 4 * C * ((N + 1) * (1 + coupling z)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **The rate of the bonds along the field.** -/
theorem Rd_bonds (hχ : CutF χ U) (q : Fin N → ℂ) (F : Core N) : Integrable (fun z => fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) * ‖F.1 (cz z)‖ ^ 2) (muN N) ∧
    2 * (⟪∑ j, RootIILimit.bv F j, Rd hχ q F⟫_ℂ).re = -∫ z, fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  have i1 := cont_int_piece hχ 0 1 (fun _ => 1) F
  have i2 := cont_int_piece hχ 1 0 (fun j => (q j).re) F
  have i3 := cont_int_piece (cutA hχ) 0 1 (fun j => 4 / 3 * (q j).im) F
  have i4 := cont_int_piece (cutB hχ) 1 0 (fun j => (q j).im) F
  have b1 := XF_bonds hχ 0 1 (fun _ => 1) F
  have b2 := XF_bonds hχ 1 0 (fun j => (q j).re) F
  have b3 := XF_bonds (cutA hχ) 0 1 (fun j => (q j).im) F
  have b4 := XF_bonds (cutB hχ) 1 0 (fun j => (q j).im) F
  have e3 : ∫ z, fderiv ℝ cpl (cz z) (fun j => (4 / 3 * (q j).im) • vf (chA χ) 0 1 (z j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N = 4 / 3 * ∫ z, fderiv ℝ cpl (cz z) (fun j => (q j).im • vf (chA χ) 0 1 (z j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [show (fun j => (4 / 3 * (q j).im) • vf (chA χ) 0 1 (z j)) = (4 / 3 : ℝ) • fun j => (q j).im • vf (chA χ) 0 1 (z j) from funext fun j => by rw [Pi.smul_apply, smul_smul], map_smul, smul_eq_mul]
    ring
  have ep : ∀ z : Fin N → ℍ, fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) * ‖F.1 (cz z)‖ ^ 2 = fderiv ℝ cpl (cz z) (fun j => (1 : ℝ) • vf χ 0 1 (z j)) * ‖F.1 (cz z)‖ ^ 2 - fderiv ℝ cpl (cz z) (fun j => (q j).re • vf χ 1 0 (z j)) * ‖F.1 (cz z)‖ ^ 2 -
      (fderiv ℝ cpl (cz z) (fun j => (4 / 3 * (q j).im) • vf (chA χ) 0 1 (z j)) * ‖F.1 (cz z)‖ ^ 2 - fderiv ℝ cpl (cz z) (fun j => (q j).im • vf (chB χ) 1 0 (z j)) * ‖F.1 (cz z)‖ ^ 2) := fun z => by
    rw [rad_pieces hχ q z, map_sub, map_sub, map_sub]; ring
  refine ⟨((i1.sub i2).sub (i3.sub i4)).congr (ae_of_all _ fun z => (ep z).symm), ?_⟩
  have e5 := integral_sub (i1.sub i2) (i3.sub i4)
  have e6 := integral_sub i1 i2
  have e7 := integral_sub i3 i4
  simp only [Pi.sub_apply] at e5
  rw [integral_congr_ae (ae_of_all _ ep), e5, e6, e7, e3, Rd_apply, XV_apply, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right]
  simp only [Complex.sub_re, Complex.re_ofReal_mul]
  linarith

/-! ## 4. The motion along the field -/

/-- The operator of the vertical field at one point. -/
theorem XV_one_ae (hχ : CutF χ U) (j : Fin N) (F : Core N) : ((((4 / 3 : ℝ) : ℂ) • Xe (cutA hχ) 0 1 j F - Xe (cutB hχ) 1 0 j F : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] xj (vtc χ) j F.1 := by
  filter_upwards [Lp.coeFn_sub (((4 / 3 : ℝ) : ℂ) • Xe (cutA hχ) 0 1 j F) (Xe (cutB hχ) 1 0 j F), Lp.coeFn_smul ((4 / 3 : ℝ) : ℂ) (Xe (cutA hχ) 0 1 j F), Xe_ae (cutA hχ) 0 1 j F, Xe_ae (cutB hχ) 1 0 j F] with z a b c d
  rw [a, Pi.sub_apply, b, Pi.smul_apply, c, d, xj_eq _ (IsCore.c1 F.2), xj_eq _ (IsCore.c1 F.2), xj_eq _ (IsCore.c1 F.2), divX_vtc hχ, vtc_split hχ]
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  push_cast
  ring

/-- The density at a point near the path. -/
theorem kj_vtc (hχ : CutF χ U) (F : Core N) (j : Fin N) (z : Fin N → ℍ) (hz : (z j : ℂ) ∈ U) : kj (vtc χ) j F.1 z =
    ((-2 / (z j).im : ℝ) : ℂ) * ((grad2 F j z : ℝ) : ℂ) + ((1 / (z j).im : ℝ) : ℂ) * (F.1 (cz z) * conj (Dy j F.1 z) + conj (F.1 (cz z)) * Dy j F.1 z) := by
  have hy : (z j : ℂ).im ≠ 0 := (z j).im_pos.ne'
  have hv : vtc χ =ᶠ[𝓝 (z j : ℂ)] fun _ => Complex.I := by filter_upwards [hχ.isOpen.mem_nhds hz] with x hx; rw [vtc, hχ.one x hx, one_smul]
  have hd : ∀ x ∈ U, ∀ v, fderiv ℝ (vtc χ) x v = 0 := fun x hx v => by
    have h1 : vtc χ =ᶠ[𝓝 x] fun _ => Complex.I := by filter_upwards [hχ.isOpen.mem_nhds hx] with y hy; rw [vtc, hχ.one y hy, one_smul]
    rw [h1.fderiv_eq]; simp
  have hx0 : vtc χ (z j) = Complex.I := hv.self_of_nhds
  have hq : divX (vtc χ) =ᶠ[𝓝 (z j : ℂ)] fun x => -2 * (x.im)⁻¹ := by
    filter_upwards [hχ.isOpen.mem_nhds hz] with x hx
    rw [divX, hd x hx, hd x hx, vtc, hχ.one x hx, one_smul]; simp; ring
  have hq' : HasFDerivAt (fun x : ℂ => -2 * (x.im)⁻¹) ((-2 : ℝ) • ((-((z j : ℂ).im ^ 2)⁻¹) • Complex.imCLM)) (z j : ℂ) := by
    have h1 := (hasDerivAt_inv hy).comp_hasFDerivAt (z j : ℂ) Complex.imCLM.hasFDerivAt
    exact h1.const_mul (-2)
  have q1 : dq (vtc χ) 1 (z j) = 0 := by rw [dq, hq.fderiv_eq, hq'.fderiv]; simp
  have q2 : dq (vtc χ) Complex.I (z j) = 2 / (z j).im := by
    rw [dq, hq.fderiv_eq, hq'.fderiv]
    simp only [smul_apply, Complex.imCLM_apply, Complex.I_im, smul_eq_mul, coe_im] at hy ⊢
    field_simp
  have t1 : tXX (vtc χ) (z j) = -2 / (z j).im := by rw [tXX, hd _ hz, hx0]; simp; ring
  have t2 : tYY (vtc χ) (z j) = -2 / (z j).im := by rw [tYY, hd _ hz, hx0]; simp; ring
  have t3 : tXY (vtc χ) (z j) = 0 := by rw [tXY, hd _ hz, hd _ hz]; simp
  rw [kj_eq _ (IsCore.c1 F.2), t1, t2, t3, q1, q2, grad2, show comp F.1 (some (j, true)) z = Dx j F.1 z from rfl, show comp F.1 (some (j, false)) z = Dy j F.1 z from rfl, Complex.conj_mul', Complex.conj_mul']
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **The motion along the field.** On finite sums of waves the rate of the energy of the motion is twice that energy near the points `q`, up to `ρ`, the part of the energy far from them, and the norm. -/
theorem Rd_kinetic (hχ : CutF χ U) {H ρ₁ : ℝ} (hH : 1 ≤ H) (hρ₁ : 0 < ρ₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type*} (T : WaveSystem κ) (N : ℕ) (q : Fin N → ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 4 → ρ ≤ ρ₁ → (∀ j, ‖q j‖ ≤ H ∧ 3 / 4 ≤ (q j).im ∧ ∀ z : ℂ, ‖z - q j‖ ≤ ρ₁ → z ∈ U) →
    ∀ F ∈ Submodule.span ℂ (range (T.waveC (N := N))), |2 * (⟪∑ i, lv i F, Rd hχ q F⟫_ℂ).re - 2 * ∑ j, ∫ z, grad2 F j z ∂muN N| ≤
      C * (ρ * ∑ j, ∫ z, grad2 F j z ∂muN N + ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N + N / ρ * ‖cv none F‖ ^ 2) := by
  obtain ⟨C₁, h1, H1⟩ := XF_kinetic hχ 0 1
  obtain ⟨C₂, h2, H2⟩ := XF_kinetic hχ 1 0
  obtain ⟨C₃, h3, H3⟩ := (fld_vtc hχ).coef_bounds
  refine ⟨C₁ * H + C₂ * H + (4 + 4 * H) + 3 * C₃ * H + 2, by positivity, fun {κ} T N q ρ hρ hρ4 hρ1 hq F hF => ?_⟩
  have hFm := measurableSet_far ρ q
  have hH0 : 0 ≤ H := by linarith
  have hF0 : 0 ≤ ‖cv none F‖ ^ 2 := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hρi : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  -- the two pieces that are fields of motions
  have sub1 : ∑ j, ∫ z in {z : Fin N → ℍ | (z j : ℂ) ∉ U}, grad2 F j z ∂muN N ≤ ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N :=
    Finset.sum_le_sum fun j _ => setIntegral_mono_set (int_grad2 F j).integrableOn (ae_of_all _ fun z => g2_nonneg F j z) (LE.le.eventuallyLE fun z hz => ⟨j, by
      by_contra hcon
      exact hz ((hq j).2.2 _ ((not_le.1 hcon).le.trans hρ1))⟩)
  have a1 := H1 T N (fun _ => 1) H (fun _ => by rw [abs_one]; exact hH) F hF
  have a2 := H2 T N (fun j => (q j).re) H (fun j => (Complex.abs_re_le_norm _).trans (hq j).1) F hF
  -- the vertical piece
  obtain ⟨V, hV⟩ : ∃ V : Fin N → HN N, V = fun j => ((4 / 3 : ℝ) : ℂ) • Xe (cutA hχ) 0 1 j F - Xe (cutB hχ) 1 0 j F := ⟨_, rfl⟩
  have hVa : ∀ j, (V j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] xj (vtc χ) j F.1 := fun j => by rw [hV]; exact XV_one_ae hχ j F
  have eV : XV hχ (fun j => (q j).im) F = ∑ j, (((q j).im : ℝ) : ℂ) • V j := by
    rw [XV_apply, XF_sum, XF_sum, hV, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only
    rw [smul_sub, smul_comm]
  have hX := fld_vtc hχ
  have hc : IsCore F.1 := F.2
  have ik : ∀ j, Integrable (kj (vtc χ) j F.1) (muN N) ∧ ⟪lv j F, V j⟫_ℂ + ⟪V j, lv j F⟫_ℂ = ∫ z, kj (vtc χ) j F.1 z ∂muN N := fun j => by
    have mX := memLp_xj hX hc j
    have i1 := integrable_conj_mul (hc.meml j) mX
    have i2 := integrable_conj_mul mX (hc.meml j)
    have ig : Integrable (fun z => grad2 F j z + ‖F.1 (cz z)‖ ^ 2) (muN N) := (integrable_grad2 F j).add (integrable_sq_comp none F)
    have hb : ∀ z, ‖kj (vtc χ) j F.1 z‖ ≤ 3 * C₃ * (grad2 F j z + ‖F.1 (cz z)‖ ^ 2) := fun z => norm_kj_le hc.c1 j z h3 (H3 (z j))
    have ik : Integrable (kj (vtc χ) j F.1) (muN N) := (ig.const_mul (3 * C₃)).mono' (continuous_kj hX hc.c1 j).aestronglyMeasurable (ae_of_all _ hb)
    have key : ∫ z, (conj (lapAt j F.1 z) * xj (vtc χ) j F.1 z + conj (xj (vtc χ) j F.1 z) * lapAt j F.1 z - kj (vtc χ) j F.1 z) ∂muN N = 0 := by
      refine integral_eq_zero_slice ((i1.add i2).sub ik) j fun z => ?_
      simp only [xj_update, lapAt, kj, sl_update, Function.update_self]
      rw [← integral_kin_one hX (sl_contDiffOn hc.smooth (cz_mem z) j)]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      ring
    refine ⟨ik, ?_⟩
    rw [inner_ae (lv_ae j F) (hVa j), inner_ae (hVa j) (lv_ae j F)]
    refine (integral_add i1 i2).symm.trans (sub_eq_zero.1 ?_)
    exact (integral_sub (i1.add i2) ik).symm.trans key
  have off : ∀ i j, i ≠ j → ⟪lv i F, V j⟫_ℂ + ⟪V j, lv i F⟫_ℂ = 0 := fun i j hij => by
    have b1 := kin_off (cutA hχ) 0 1 T hij hF hF
    have b2 := kin_off (cutB hχ) 1 0 T hij hF hF
    rw [hV]
    simp only
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    linear_combination ((4 / 3 : ℝ) : ℂ) * b1 - b2
  have e3 : ((2 * (⟪∑ i, lv i F, XV hχ (fun j => (q j).im) F⟫_ℂ).re : ℝ) : ℂ) = ∑ j, (((q j).im : ℝ) : ℂ) * ∫ z, kj (vtc χ) j F.1 z ∂muN N := by
    rw [← Complex.add_conj, inner_conj_symm, eV, inner_sum, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, ← mul_add, sum_inner, inner_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single j (fun i _ hi => off i j hi) (by simp), (ik j).2]
  -- one point
  have pt : ∀ j z, ‖(((q j).im : ℝ) : ℂ) * kj (vtc χ) j F.1 z + ((2 * grad2 F j z : ℝ) : ℂ)‖ ≤ (4 + 4 * H) * ρ * grad2 F j z + (3 * C₃ * H + 2) * (far ρ q).indicator (grad2 F j) z + (4 * H + 3 * C₃ * H) / ρ * ‖F.1 (cz z)‖ ^ 2 := fun j z => by
    have g0 := g2_nonneg F j z
    have f0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
    have hqi := (hq j).2.1
    have hqH : (q j).im ≤ H := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hq j).1)
    by_cases hz : z ∈ far ρ q
    · rw [indicator_of_mem hz]
      have b1 := norm_kj_le (F := F.1) hc.c1 j z h3 (H3 (z j))
      have b2 : ‖kj (vtc χ) j F.1 z‖ ≤ 3 * C₃ * (grad2 F j z + ‖F.1 (cz z)‖ ^ 2) := b1
      have b3 : ‖(((q j).im : ℝ) : ℂ) * kj (vtc χ) j F.1 z + ((2 * grad2 F j z : ℝ) : ℂ)‖ ≤ H * (3 * C₃ * (grad2 F j z + ‖F.1 (cz z)‖ ^ 2)) + 2 * grad2 F j z := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul hqH b2 (norm_nonneg _) hH0
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have b4 : 3 * C₃ * H * ‖F.1 (cz z)‖ ^ 2 ≤ (4 * H + 3 * C₃ * H) / ρ * ‖F.1 (cz z)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ f0
        rw [div_eq_mul_one_div]
        have : 0 ≤ 3 * C₃ * H := by positivity
        nlinarith
      have b5 : 0 ≤ (4 + 4 * H) * ρ * grad2 F j z := by positivity
      linarith
    · rw [indicator_of_notMem hz, mul_zero, add_zero]
      have hzj : ‖(z j : ℂ) - q j‖ ≤ ρ := by
        by_contra hcon
        exact hz ⟨j, (not_le.1 hcon).le⟩
      have hzU := (hq j).2.2 _ (hzj.trans hρ1)
      have c1 := (Complex.abs_im_le_norm _).trans hzj
      rw [Complex.sub_im, coe_im] at c1
      have hy : 1 / 2 ≤ (z j).im := by linarith [(abs_le.1 c1).1]
      have hy0 := (z j).im_pos
      obtain ⟨r, hr⟩ : ∃ r, r = (q j).im / (z j).im := ⟨_, rfl⟩
      have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) hy0.le
      have hrH : r ≤ 2 * H := by rw [hr, div_le_iff₀ hy0]; nlinarith
      have hr1 : |1 - r| ≤ 2 * ρ := by
        have : 1 - r = ((z j).im - (q j).im) / (z j).im := by rw [hr]; field_simp
        rw [this, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
        nlinarith [c1]
      have e : (((q j).im : ℝ) : ℂ) * kj (vtc χ) j F.1 z + ((2 * grad2 F j z : ℝ) : ℂ) = ((2 * (1 - r) * grad2 F j z : ℝ) : ℂ) + (r : ℂ) * (F.1 (cz z) * conj (Dy j F.1 z) + conj (F.1 (cz z)) * Dy j F.1 z) := by
        rw [kj_vtc hχ F j z hzU, hr]
        have : ((z j).im : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
        push_cast
        field_simp
        ring
      have n1 : ‖F.1 (cz z) * conj (Dy j F.1 z) + conj (F.1 (cz z)) * Dy j F.1 z‖ ≤ 2 * (‖F.1 (cz z)‖ * ‖Dy j F.1 z‖) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]; ring
      have n2 : ‖Dy j F.1 z‖ ^ 2 ≤ grad2 F j z := by
        rw [grad2]; exact le_add_of_nonneg_left (by positivity)
      have n3 : 2 * (‖F.1 (cz z)‖ * ‖Dy j F.1 z‖) ≤ ρ * grad2 F j z + ‖F.1 (cz z)‖ ^ 2 / ρ := by
        have h5 : 0 ≤ (ρ * ‖Dy j F.1 z‖ - ‖F.1 (cz z)‖) ^ 2 / ρ := by positivity
        have h6 : (ρ * ‖Dy j F.1 z‖ - ‖F.1 (cz z)‖) ^ 2 / ρ = ρ * ‖Dy j F.1 z‖ ^ 2 - 2 * (‖F.1 (cz z)‖ * ‖Dy j F.1 z‖) + ‖F.1 (cz z)‖ ^ 2 / ρ := by field_simp; ring
        have h7 := mul_le_mul_of_nonneg_left n2 hρ.le
        linarith
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (r : ℂ), Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg g0, abs_of_pos (two_pos)]
      have m1 : 2 * |1 - r| * grad2 F j z ≤ 2 * (2 * ρ) * grad2 F j z := by gcongr
      have m2 : r * ‖F.1 (cz z) * conj (Dy j F.1 z) + conj (F.1 (cz z)) * Dy j F.1 z‖ ≤ 2 * H * (ρ * grad2 F j z + ‖F.1 (cz z)‖ ^ 2 / ρ) := mul_le_mul hrH (n1.trans n3) (norm_nonneg _) (by positivity)
      have m3 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 / ρ := by positivity
      have m4 : (4 * H + 3 * C₃ * H) / ρ * ‖F.1 (cz z)‖ ^ 2 = (4 * H + 3 * C₃ * H) * (‖F.1 (cz z)‖ ^ 2 / ρ) := by ring
      have m5 : 0 ≤ C₃ * H * (‖F.1 (cz z)‖ ^ 2 / ρ) := by positivity
      have m6 : 0 ≤ H * (‖F.1 (cz z)‖ ^ 2 / ρ) := by positivity
      have m7 : 0 ≤ H * (ρ * grad2 F j z) := by positivity
      rw [m4]
      linarith
  have a3 : |2 * (⟪∑ i, lv i F, XV hχ (fun j => (q j).im) F⟫_ℂ).re + 2 * ∑ j, ∫ z, grad2 F j z ∂muN N| ≤ (4 + 4 * H) * ρ * ∑ j, ∫ z, grad2 F j z ∂muN N + (3 * C₃ * H + 2) * ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N + (4 * H + 3 * C₃ * H) / ρ * (N * ‖cv none F‖ ^ 2) := by
    have e4 : ((2 * (⟪∑ i, lv i F, XV hχ (fun j => (q j).im) F⟫_ℂ).re + 2 * ∑ j, ∫ z, grad2 F j z ∂muN N : ℝ) : ℂ) = ∑ j, ∫ z, ((((q j).im : ℝ) : ℂ) * kj (vtc χ) j F.1 z + ((2 * grad2 F j z : ℝ) : ℂ)) ∂muN N := by
      rw [Complex.ofReal_add, e3, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have i5 : Integrable (fun z => ((2 * grad2 F j z : ℝ) : ℂ)) (muN N) := ((int_grad2 F j).const_mul 2).ofReal
      rw [integral_add ((ik j).1.const_mul _) i5, integral_const_mul, integral_complex_ofReal, integral_const_mul]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e4]
    refine (norm_sum_le _ _).trans ?_
    have i6 := fun j => (((int_grad2 F j).const_mul ((4 + 4 * H) * ρ)).add (((int_grad2 F j).indicator hFm).const_mul (3 * C₃ * H + 2))).add ((int_F F).const_mul ((4 * H + 3 * C₃ * H) / ρ))
    have s1 : ∀ j ∈ (Finset.univ : Finset (Fin N)), ‖∫ z, ((((q j).im : ℝ) : ℂ) * kj (vtc χ) j F.1 z + ((2 * grad2 F j z : ℝ) : ℂ)) ∂muN N‖ ≤ (4 + 4 * H) * ρ * ∫ z, grad2 F j z ∂muN N + (3 * C₃ * H + 2) * ∫ z in far ρ q, grad2 F j z ∂muN N + (4 * H + 3 * C₃ * H) / ρ * ‖cv none F‖ ^ 2 := fun j _ => by
      refine (norm_integral_le_of_norm_le (i6 j) (ae_of_all _ fun z => pt j z)).trans (le_of_eq ?_)
      have e5 := integral_add (((int_grad2 F j).const_mul ((4 + 4 * H) * ρ)).add (((int_grad2 F j).indicator hFm).const_mul (3 * C₃ * H + 2))) ((int_F F).const_mul ((4 * H + 3 * C₃ * H) / ρ))
      have e6 := integral_add ((int_grad2 F j).const_mul ((4 + 4 * H) * ρ)) (((int_grad2 F j).indicator hFm).const_mul (3 * C₃ * H + 2))
      simp only [Pi.add_apply] at e5 ⊢
      rw [e5, e6, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator hFm, norm_F_sq]
    refine (Finset.sum_le_sum s1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j, ∫ z, grad2 F j z ∂muN N := ⟨_, rfl⟩
  obtain ⟨Gf, hGf⟩ : ∃ G, G = ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N := ⟨_, rfl⟩
  obtain ⟨Gu, hGu⟩ : ∃ G, G = ∑ j, ∫ z in {z : Fin N → ℍ | (z j : ℂ) ∉ U}, grad2 F j z ∂muN N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N * ‖cv none F‖ ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ sum_grad2_nonneg F
  have hGf0 : 0 ≤ Gf := hGf ▸ Finset.sum_nonneg fun j _ => setIntegral_nonneg hFm fun z _ => g2_nonneg F j z
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmρ : m ≤ m / ρ := by rw [le_div_iff₀ hρ]; nlinarith
  rw [← hGu, ← hm] at a1 a2
  rw [← hGu, ← hGf] at sub1
  rw [← hG, ← hGf, ← hm] at a3
  rw [← hG, ← hGf, show (N : ℝ) / ρ * ‖cv none F‖ ^ 2 = m / ρ by rw [hm]; ring]
  have b1 : C₁ * H * (Gu + m) ≤ C₁ * H * (Gf + m / ρ) := by gcongr
  have b2 : C₂ * H * (Gu + m) ≤ C₂ * H * (Gf + m / ρ) := by gcongr
  have b3 : (4 * H + 3 * C₃ * H) / ρ * m = (4 * H + 3 * C₃ * H) * (m / ρ) := by ring
  rw [b3] at a3
  rw [Rd_apply, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re]
  have hmρ0 : 0 ≤ m / ρ := by positivity
  have p1 : 0 ≤ C₁ * H * (ρ * G) := by positivity
  have p2 : 0 ≤ C₂ * H * (ρ * G) := by positivity
  have p3 : 0 ≤ C₃ * H * (ρ * G) := by positivity
  have p4 : 0 ≤ H * Gf := by positivity
  have p5 : 0 ≤ ρ * G := by positivity
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Rd_near
#print axioms RH.GravityLaw.EinsteinLimit.Rd_far
#print axioms RH.GravityLaw.EinsteinLimit.Rd_bonds
#print axioms RH.GravityLaw.EinsteinLimit.Rd_kinetic
