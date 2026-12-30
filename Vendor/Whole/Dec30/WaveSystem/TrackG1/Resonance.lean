import Vendor.Whole.Dec30.WaveSystem.TrackG1.ExpRes
import Vendor.Whole.Dec30.WaveSystem.TrackG1.ContourGen

/-!
# Wave system, layer L5, Track G1, module 9: resonance vectors

**Tree hits used by name** (found-table in module 1).
* `TrackD2/PhiStrip.lean`: `phiT`, `phiT_of_ne`, `phiT_differentiableAt`, `norm_phiT_line`, `norm_phiT_le`,
  **`phiT_mul_sub_pole`** (`φ(s)G(s) − (3/π)G(1)/(s − 1) = O(1)` at `1`). `TrackD2/Transform.lean`: `differentiable_hhat`,
  `norm_hhat_le`.
* `Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean`: `completedRiemannZeta_eq_mul_Gammaℝ`.
* `TrackF2/TransRep.lean`: `scat`, `scat_apply`, `MSc`, `mSc`, `outRep`, `inRep`, **`outRep_eq_scat`**; `TrackB`: `transl`,
  `coeFn_transl`, `ae_eq_comp_sub`, `DmL2`, `mem_DmL2_orth_iff`.
* Modules 2, 3, 5, 6, 7, 8: `norm_phiT_le_far`, `Cfar`; `reflT`, `hhat_reflT`, `reflT_supp`, `norm_hhat_le_decay`;
  `coeFn_MSc`, `coeFn_Rf_symm_profL`, `sqc_mul_self`; **`inner_scat_eq_zero_of`**, `inner_expL_profL`; **`contour_gen`**,
  `tendsto_horizontal`; `resL`, `resE`, **`Rf_symm_resL`**, `conj_resA`.
* Mathlib: `dslope`, `dslope_of_ne`, `slope_def_field`, `differentiableAt_dslope_of_ne`, **`Complex.differentiableOn_dslope`**
  (the removable singularity of `φ(s)/(s₀ − s)` at a zero `s₀` of `φ`), `completedRiemannZeta_one_sub`.

**Here.** Let `s₀` be a zero of `φ` with `Re s₀ > ½`, `s₀ ≠ 1`, and `a = s̄₀ − ½`.
* `resPhi s₀ = −dslope phiT s₀`, i.e. `φ(s)/(s₀ − s)`: holomorphic on `Re s ≥ ½` off `1`, because `φ(s₀) = 0`.
* **`res_line_eq_zero`**: `∫ φ(½+it)/(s₀ − ½ − it) · ĥ_g(½+it) dt = 0` for `k_g` on `[0, ∞)` with `ĥ_g(1) = 0` (D2's
  contour generalised, module 7, and the line pushed to `+∞`, where `|φ| ≤ Cfar` and `1/(s₀ − s)` decays).
* **`inner_resL_scat`**: `⟪resL, scat k_Q⟫ = (2π)^{−1} ∫ (that integrand)` with `g = reflT Q`.
* **`res_orth_of`**: `⟪resL s₀, scat g⟫ = 0` for every `g ∈ DmL2` with `⟪expL, g⟫ = 0`.
* For a nontrivial zero `ρ` of `ζ` (`ζ(ρ) = 0`, `0 < Re ρ < 1`): **`phiT_one_sub_half`**: `φ(1 − ρ/2) = 0`
  (`Λ(1 − ρ) = Λ(ρ) = 0`); **`resA_one_sub_half`**: `a = ½ − ρ̄/2`, `Re a = ½ − Re ρ/2 ∈ (0, ½)`; **`res_orth`**:
  `e_ρ(u) = 1_{u<0} e^{(½ − ρ̄/2)u}` satisfies `⟪e_ρ, scat g⟫ = 0` for every constrained `g ∈ DmL2`, and `e_ρ ∈ DmL2`.
* **`res_mem_K`**: with `x = outRep⁻¹ e_ρ`: `outRep x ∈ DmL2` and `inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ`, the two conditions of
  Track G2's `mem_K_iff`: `x ∈ K`, and `x ≠ 0`.
* **`shift_resL`**: `transl τ e − e^{−aτ} e ∈ DmL2ᗮ` for `τ ≥ 0`: in the outgoing picture `P_{DmL2} transl τ e = e^{−aτ} e`,
  `−a = conj μ` with `μ = ρ/2 − ½`. Against Track B's `expL2 μ` (`1_{x≥0} e^{conj(μ)x}`): `e_ρ(−x) = expL2 μ (x)` with
  `μ = ρ/2 − ½`, `Re μ = Re ρ/2 − ½ < 0`.

**What is not here.** That `K` is spanned by the `e_ρ` (Blaschke completeness), and the eigenvalue statement for G2's `Z`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open MeasureTheory Set Filter Complex
open scoped Topology Real ContDiff ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2 mem_DmL2 mem_DmL2_orth_iff transl)
open RH.WaveSystem.TrackF2 (Rf scat MSc mSc sqc outRep inRep En)
open RH.WaveSystem (Profile hhat)
open RH.Paths.Scattering (phi)

/-! ## 1. `φ(s)/(s₀ − s)` -/

/-- `φ(s)/(s₀ − s)`, written as `−dslope phiT s₀` so that the zero of `φ` at `s₀` removes the pole. -/
def resPhi (s₀ : ℂ) : ℂ → ℂ := -dslope TrackD2.phiT s₀

theorem resPhi_eq {s₀ : ℂ} (h0 : TrackD2.phiT s₀ = 0) {s : ℂ} (hs : s ≠ s₀) :
    resPhi s₀ s = TrackD2.phiT s * (s₀ - s)⁻¹ := by
  have h1 : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  have h2 : s₀ - s ≠ 0 := sub_ne_zero.mpr hs.symm
  rw [resPhi, Pi.neg_apply, dslope_of_ne _ hs, slope_def_field, h0, sub_zero]
  field_simp
  ring

theorem resPhi_differentiableAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) {s : ℂ} (hs : 1 / 2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (resPhi s₀) s := by
  by_cases hss : s = s₀
  · subst hss
    set U : Set ℂ := {z : ℂ | 1 / 2 < z.re} ∩ {1}ᶜ with hU
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
    have hUn : U ∈ 𝓝 s := hUo.mem_nhds ⟨hs₀, h1⟩
    have hd : DifferentiableOn ℂ TrackD2.phiT U := fun z hz =>
      (TrackD2.phiT_differentiableAt (le_of_lt hz.1) hz.2).differentiableWithinAt
    have h := (Complex.differentiableOn_dslope hUn).mpr hd
    exact (h.differentiableAt hUn).neg
  · exact ((differentiableAt_dslope_of_ne hss).mpr (TrackD2.phiT_differentiableAt hs h1)).neg

theorem norm_inv_sub_le_re {s₀ s : ℂ} (h : s₀.re ≠ s.re) : ‖(s₀ - s)⁻¹‖ ≤ |s₀.re - s.re|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr h)) ?_
  have := Complex.abs_re_le_norm (s₀ - s)
  rwa [Complex.sub_re] at this

theorem norm_inv_sub_le_im {s₀ s : ℂ} (h : s₀.im ≠ s.im) : ‖(s₀ - s)⁻¹‖ ≤ |s₀.im - s.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr (sub_ne_zero.mpr h)) ?_
  have := Complex.abs_im_le_norm (s₀ - s)
  rwa [Complex.sub_im] at this

/-! ## 2. The contour -/

/-- The integrand `φ(s)/(s₀ − s) · ĥ_g(s)`. -/
def resF (s₀ : ℂ) (g : Profile) (s : ℂ) : ℂ := resPhi s₀ s * hhat g s

theorem resF_differentiableAt {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (g : Profile) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (h1 : s ≠ 1) : DifferentiableAt ℂ (resF s₀ g) s :=
  (resPhi_differentiableAt hs₀ hs h1).mul (TrackD2.differentiable_hhat g s)

theorem continuous_resF_line {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (g : Profile) {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≠ 1) :
    Continuous fun y : ℝ => resF s₀ g ((c : ℂ) + y * I) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hne : (c : ℂ) + y * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hc1 this
  have hg : Continuous fun y : ℝ => (c : ℂ) + y * I := by fun_prop
  exact ContinuousAt.comp_of_eq (resF_differentiableAt hs₀ g (by simpa using hc) hne).continuousAt
    hg.continuousAt rfl

/-- The bound on a far line: `‖resF(σ + iy)‖ ≤ Cfar (σ − Re s₀)⁻¹ L_g (1 + y²)⁻¹` for `σ ≥ 2`. -/
theorem norm_resF_far {s₀ : ℂ} (hs₀r : s₀.re < 1) (h0 : TrackD2.phiT s₀ = 0) {g : Profile}
    (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) {σ : ℝ} (hσ : 2 ≤ σ) (y : ℝ) :
    ‖resF s₀ g ((σ : ℂ) + y * I)‖ ≤ Cfar * (σ - s₀.re)⁻¹ * (∫ u, ‖g.lap.k u‖) * (1 + y ^ 2)⁻¹ := by
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have him : ((σ : ℂ) + y * I).im = y := by simp
  have hne : (σ : ℂ) + y * I ≠ s₀ := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    linarith
  have h1 := norm_phiT_le_far (s := (σ : ℂ) + y * I) (by rw [hre]; linarith)
  have h2 : ‖(s₀ - ((σ : ℂ) + y * I))⁻¹‖ ≤ (σ - s₀.re)⁻¹ := by
    have := norm_inv_sub_le_re (s₀ := s₀) (s := (σ : ℂ) + y * I) (by rw [hre]; linarith)
    rwa [hre, abs_of_neg (by linarith), neg_sub] at this
  have h3 := norm_hhat_le_decay hg (s := (σ : ℂ) + y * I) (by rw [hre]; exact hσ)
  rw [hre, him, zero_mul, neg_zero, Real.exp_zero, one_mul] at h3
  have hL : 0 ≤ ∫ u, ‖g.lap.k u‖ := integral_nonneg fun _ => norm_nonneg _
  have hs : 0 ≤ (σ - s₀.re)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [resF, resPhi_eq h0 hne, norm_mul, norm_mul]
  calc ‖TrackD2.phiT ((σ : ℂ) + y * I)‖ * ‖(s₀ - ((σ : ℂ) + y * I))⁻¹‖ * ‖hhat g ((σ : ℂ) + y * I)‖
      ≤ Cfar * (σ - s₀.re)⁻¹ * ((∫ u, ‖g.lap.k u‖) / (1 + y ^ 2)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) Cfar_nonneg) h3 (norm_nonneg _)
          (mul_nonneg Cfar_nonneg hs)
    _ = Cfar * (σ - s₀.re)⁻¹ * (∫ u, ‖g.lap.k u‖) * (1 + y ^ 2)⁻¹ := by ring

/-- **The line moves, with no residue**: for `σ ≥ 2`, `∫ resF(σ + it) = ∫ resF(½ + it)`. -/
theorem res_line_eq_line {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀r : s₀.re < 1) (hs₀1 : s₀ ≠ 1)
    (h0 : TrackD2.phiT s₀ = 0) {g : Profile} (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) (h1 : hhat g 1 = 0) {σ : ℝ}
    (hσ : 2 ≤ σ) :
    (∫ y : ℝ, resF s₀ g ((σ : ℂ) + y * I)) = ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) := by
  have hσ1 : (1 : ℝ) < σ := by linarith
  -- the pole at `1`
  set G : ℂ → ℂ := fun s => hhat g s * (s₀ - s)⁻¹ with hG
  have hGd : DifferentiableAt ℂ G 1 :=
    (TrackD2.differentiable_hhat g 1).mul (((differentiableAt_const _).sub differentiableAt_id).inv
      (sub_ne_zero.mpr hs₀1))
  have hG1 : G 1 = 0 := by simp [hG, h1]
  have hpole : (resF s₀ g - fun s => 0 / (s - 1)) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
    refine (TrackD2.phiT_mul_sub_pole hGd).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs₀1.symm)] with s hs
    have hs' : s ≠ s₀ := hs
    simp only [Pi.sub_apply, resF, resPhi_eq h0 hs', hG, h1, zero_mul, mul_zero, zero_div, sub_zero]
    ring
  -- the line `σ`
  set L : ℝ := ∫ u, ‖g.lap.k u‖
  have hIσ : Integrable fun y : ℝ => resF s₀ g ((σ : ℂ) + y * I) :=
    (integrable_inv_one_add_sq.const_mul (Cfar * (σ - s₀.re)⁻¹ * L)).mono'
      (continuous_resF_line hs₀ g (by linarith) hσ1.ne').aestronglyMeasurable
      (Eventually.of_forall fun y => norm_resF_far hs₀r h0 hg hσ y)
  -- the line `½`
  obtain ⟨Dh, hDh0, hDh⟩ := TrackD2.norm_hhat_le g (1 / 2) (1 / 2)
  have hIh : Integrable fun y : ℝ => resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) := by
    refine (integrable_inv_one_add_sq.const_mul ((s₀.re - 1 / 2)⁻¹ * Dh)).mono'
      (continuous_resF_line hs₀ g le_rfl (by norm_num)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hre : (((1 / 2 : ℝ) : ℂ) + y * I).re = 1 / 2 := by simp
    have hne : ((1 / 2 : ℝ) : ℂ) + y * I ≠ s₀ := by
      intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith
    have e1 : ‖TrackD2.phiT (((1 / 2 : ℝ) : ℂ) + y * I)‖ = 1 := by
      have := TrackD2.norm_phiT_line y
      rwa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring]
    have h2 : ‖(s₀ - (((1 / 2 : ℝ) : ℂ) + y * I))⁻¹‖ ≤ (s₀.re - 1 / 2)⁻¹ := by
      have := norm_inv_sub_le_re (s₀ := s₀) (s := ((1 / 2 : ℝ) : ℂ) + y * I) (by rw [hre]; linarith)
      rwa [hre, abs_of_pos (by linarith)] at this
    have h3 := hDh (1 / 2) ⟨le_rfl, le_rfl⟩ y
    rw [resF, resPhi_eq h0 hne, norm_mul, norm_mul, e1, one_mul]
    calc ‖(s₀ - (((1 / 2 : ℝ) : ℂ) + y * I))⁻¹‖ * ‖hhat g (((1 / 2 : ℝ) : ℂ) + y * I)‖
        ≤ (s₀.re - 1 / 2)⁻¹ * (Dh / (1 + y ^ 2)) :=
          mul_le_mul h2 h3 (norm_nonneg _) (inv_nonneg.mpr (by linarith))
      _ = (s₀.re - 1 / 2)⁻¹ * Dh * (1 + y ^ 2)⁻¹ := by ring
  -- the horizontal edges
  obtain ⟨D, hD0, hD⟩ := TrackD2.norm_hhat_le g (1 / 2) σ
  have hH := tendsto_horizontal (resF s₀ g) (σ := σ) (K := 2 * σ * D) (T₀ := |s₀.im| + 1) (by linarith)
    (fun x hx y hy => by
      have hre : ((x : ℂ) + y * I).re = x := by simp
      have him : ((x : ℂ) + y * I).im = y := by simp
      have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s₀.im]
      have hdist : 1 ≤ |s₀.im - y| := by
        have := abs_sub_abs_le_abs_sub y s₀.im
        rw [abs_sub_comm] at this
        linarith
      have hne : (x : ℂ) + y * I ≠ s₀ := by
        intro h
        have := congrArg Complex.im h
        rw [him] at this
        rw [this, sub_self, abs_zero] at hdist
        linarith
      have h1' := TrackD2.norm_phiT_le (s := (x : ℂ) + y * I) (σ₀ := σ) (by rw [hre]; exact hx.1)
        (by rw [hre]; exact hx.2) (by rw [him]; exact hy1)
      have h2 : ‖(s₀ - ((x : ℂ) + y * I))⁻¹‖ ≤ 1 := by
        have := norm_inv_sub_le_im (s₀ := s₀) (s := (x : ℂ) + y * I)
          (by rw [him]; intro h; rw [h, sub_self, abs_zero] at hdist; linarith)
        rw [him] at this
        exact this.trans (inv_le_one_of_one_le₀ hdist)
      have h3 := hD x hx y
      rw [resF, resPhi_eq h0 hne, norm_mul, norm_mul]
      calc ‖TrackD2.phiT ((x : ℂ) + y * I)‖ * ‖(s₀ - ((x : ℂ) + y * I))⁻¹‖ * ‖hhat g ((x : ℂ) + y * I)‖
          ≤ 2 * σ * 1 * (D / (1 + y ^ 2)) :=
            mul_le_mul (mul_le_mul h1' h2 (norm_nonneg _) (by linarith)) h3 (norm_nonneg _) (by linarith)
        _ = 2 * σ * D / (1 + y ^ 2) := by ring)
  have hc := contour_gen (resF s₀ g) 0 hσ1 (fun s hs h1' => resF_differentiableAt hs₀ g hs h1') hpole hIσ hIh hH
  rw [hc, mul_zero, zero_add]

/-- **The integral on the critical line vanishes**: `∫ φ(½+it)/(s₀ − ½ − it) · ĥ_g(½+it) dt = 0`. -/
theorem res_line_eq_zero {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀r : s₀.re < 1) (hs₀1 : s₀ ≠ 1)
    (h0 : TrackD2.phiT s₀ = 0) {g : Profile} (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) (h1 : hhat g 1 = 0) :
    ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) = 0 := by
  set J := ∫ y : ℝ, resF s₀ g (((1 / 2 : ℝ) : ℂ) + y * I) with hJ
  set L : ℝ := ∫ u, ‖g.lap.k u‖ with hL
  have hle : ∀ σ : ℝ, 2 ≤ σ → ‖J‖ ≤ Cfar * L * π * (σ - s₀.re)⁻¹ := by
    intro σ hσ
    rw [hJ, ← res_line_eq_line hs₀ hs₀r hs₀1 h0 hg h1 hσ]
    calc _ ≤ ∫ y : ℝ, Cfar * (σ - s₀.re)⁻¹ * L * (1 + y ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall fun y => norm_resF_far hs₀r h0 hg hσ y)
      _ = Cfar * L * π * (σ - s₀.re)⁻¹ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have htend : Tendsto (fun σ : ℝ => Cfar * L * π * (σ - s₀.re)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-s₀.re) tendsto_id)
    simpa [sub_eq_add_neg] using h.const_mul (Cfar * L * π)
  have h0' : ‖J‖ ≤ 0 := ge_of_tendsto htend (eventually_ge_atTop 2 |>.mono fun σ hσ => hle σ hσ)
  exact norm_le_zero_iff.mp h0'

/-! ## 3. The inner product and the orthogonality -/

theorem mSc_eq_phiT (x : ℝ) : mSc x = TrackD2.phiT (1 / 2 + x * I) := by
  unfold TrackF2.mSc TrackE1.uL
  congr 1
  push_cast
  ring

/-- **`⟪resL, scat k_Q⟫ = (2π)^{−1} ∫ φ(½+it)/(s₀ − ½ − it) · ĥ_{reflT Q}(½+it) dt`.** -/
theorem inner_resL_scat {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (h0 : TrackD2.phiT s₀ = 0) (Q : Profile) :
    ⟪resL s₀ hs₀, scat (profL Q)⟫_ℂ =
      ((2 * π)⁻¹ : ℂ) * ∫ y : ℝ, resF s₀ (reflT Q) (((1 / 2 : ℝ) : ℂ) + y * I) := by
  have e : ⟪resL s₀ hs₀, scat (profL Q)⟫_ℂ = ⟪Rf.symm (resL s₀ hs₀), MSc (Rf.symm (profL Q))⟫_ℂ := by
    rw [TrackF2.scat_apply]
    calc ⟪resL s₀ hs₀, Rf (MSc (Rf.symm (profL Q)))⟫_ℂ
        = ⟪Rf (Rf.symm (resL s₀ hs₀)), Rf (MSc (Rf.symm (profL Q)))⟫_ℂ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := LinearIsometryEquiv.inner_map_map Rf _ _
  rw [e, Rf_symm_resL, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_resE hs₀).coeFn_toLp, coeFn_MSc (Rf.symm (profL Q)), coeFn_Rf_symm_profL Q] with t h1 h2 h3
  have hre : (((1 / 2 : ℝ) : ℂ) + t * I).re = 1 / 2 := by simp
  have hne : ((1 / 2 : ℝ) : ℂ) + t * I ≠ s₀ := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    linarith
  rw [RCLike.inner_apply, h1, h2, h3, resF, resPhi_eq h0 hne, hhat_reflT, mSc_eq_phiT, resE, map_mul, sqc,
    Complex.conj_ofReal, map_inv₀, map_add, conj_resA, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcc := sqc_mul_self (inv_pos.2 Real.two_pi_pos).le
  rw [sqc] at hcc
  push_cast at hcc ⊢
  have e2 : (1 / 2 : ℂ) - (1 / 2 + t * I) = -(t * I) := by ring
  have e3 : s₀ - 1 / 2 + t * -I = s₀ - (1 / 2 + t * I) := by ring
  rw [e2, e3]
  linear_combination ((s₀ - (1 / 2 + t * I))⁻¹ * TrackD2.phiT (1 / 2 + t * I) * hhat Q (-(t * I))) * hcc

/-- **Resonance orthogonality, general form**: for a zero `s₀` of `φ` with `½ < Re s₀ < 1`, the exponential
`resL s₀ = 1_{u<0} e^{(s̄₀ − ½)u}` is orthogonal to `scat g` for every `g ∈ DmL2` with `⟪expL, g⟫ = 0`. -/
theorem res_orth_of {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀r : s₀.re < 1) (hs₀1 : s₀ ≠ 1) (h0 : TrackD2.phiT s₀ = 0)
    {g : L2R} (hg : g ∈ DmL2) (hc : ⟪expL, g⟫_ℂ = 0) : ⟪resL s₀ hs₀, scat g⟫_ℂ = 0 := by
  refine inner_scat_eq_zero_of _ (fun Q hQ hQ0 => ?_) hg hc
  have h1 : hhat (reflT Q) 1 = 0 := by
    rw [hhat_reflT, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, ← inner_expL_profL hQ]
    exact hQ0
  rw [inner_resL_scat hs₀ h0, res_line_eq_zero hs₀ hs₀r hs₀1 h0 (reflT_supp hQ) h1, mul_zero]

/-! ## 4. The zeros of `ζ` -/

/-- **`φ(1 − ρ/2) = 0`** at a nontrivial zero `ρ`: `Λ(1 − ρ) = Λ(ρ) = 0`. -/
theorem phiT_one_sub_half {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    TrackD2.phiT (1 - ρ / 2) = 0 := by
  have hne : (1 : ℂ) - ρ / 2 ≠ 1 / 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  rw [TrackD2.phiT_of_ne hne]
  unfold RH.Paths.Scattering.phi
  rw [show 2 * (1 - ρ / 2) - 1 = 1 - ρ by ring, completedRiemannZeta_one_sub,
    completedRiemannZeta_eq_mul_Gammaℝ hρ0 (Complex.Gammaℝ_ne_zero_of_re_pos h0), hz, zero_mul, zero_div]

theorem re_one_sub_half (ρ : ℂ) : (1 - ρ / 2).re = 1 - ρ.re / 2 := by simp

/-- The exponent of the resonance vector: `a = ½ − ρ̄/2`. -/
theorem resA_one_sub_half (ρ : ℂ) : resA (1 - ρ / 2) = 1 / 2 - conj ρ / 2 := by
  have h : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [resA, map_sub, map_one, map_div₀, h]
  ring

theorem half_lt_re {ρ : ℂ} (h1 : ρ.re < 1) : 1 / 2 < (1 - ρ / 2).re := by
  rw [re_one_sub_half]
  linarith

/-- **Resonance vectors**: for a nontrivial zero `ρ` of `ζ`, `e_ρ(u) = 1_{u<0} e^{(½ − ρ̄/2)u}` is orthogonal to `scat g`
for every `g ∈ DmL2` with `⟪expL, g⟫ = 0`. -/
theorem res_orth {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) {g : L2R} (hg : g ∈ DmL2)
    (hc : ⟪expL, g⟫_ℂ = 0) : ⟪resL (1 - ρ / 2) (half_lt_re h1), scat g⟫_ℂ = 0 := by
  have hs₀1 : (1 : ℂ) - ρ / 2 ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact res_orth_of (half_lt_re h1) (by rw [re_one_sub_half]; linarith) hs₀1 (phiT_one_sub_half hz h0 h1) hg hc

/-- `e_ρ ∈ DmL2` and `e_ρ ≠ 0`. -/
theorem res_mem_DmL2 {ρ : ℂ} (h1 : ρ.re < 1) :
    resL (1 - ρ / 2) (half_lt_re h1) ∈ DmL2 ∧ resL (1 - ρ / 2) (half_lt_re h1) ≠ 0 :=
  ⟨resL_mem_DmL2 _, resL_ne_zero _⟩

/-- **The resonance vector lies in `K`**: `x = outRep⁻¹ e_ρ` has `outRep x ∈ DmL2` and
`inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ` (Track G2's `mem_K_iff`), and `x ≠ 0`. -/
theorem res_mem_K {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    outRep (outRep.symm (resL (1 - ρ / 2) (half_lt_re h1))) ∈ DmL2 ∧
      inRep (outRep.symm (resL (1 - ρ / 2) (half_lt_re h1))) ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ ∧
      outRep.symm (resL (1 - ρ / 2) (half_lt_re h1)) ≠ 0 := by
  set e := resL (1 - ρ / 2) (half_lt_re h1) with he
  refine ⟨by rw [LinearIsometryEquiv.apply_symm_apply]; exact resL_mem_DmL2 _, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro g hg
    rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right] at hg
    have h := res_orth hz h0 h1 hg.1 hg.2
    rw [← inner_conj_symm, ← LinearIsometryEquiv.inner_map_map scat, ← TrackF2.outRep_eq_scat,
      LinearIsometryEquiv.apply_symm_apply]
    rw [← he] at h
    rw [h, map_zero]
  · intro h
    apply resL_ne_zero (half_lt_re h1)
    rw [← he, ← LinearIsometryEquiv.apply_symm_apply outRep e, h, map_zero]

/-- **The shift relation**: for `τ ≥ 0`, `transl τ e − e^{−aτ} e ∈ DmL2ᗮ` (on `u < 0` both are `e^{a(u − τ)}`): the
compression of `transl τ` to `DmL2` multiplies `e` by `e^{−aτ}`, and `−a = conj μ`, `μ = ½ − s₀` (`= ρ/2 − ½`). -/
theorem shift_resL {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) {τ : ℝ} (hτ : 0 ≤ τ) :
    transl τ (resL s₀ hs₀) - cexp (-(resA s₀ * τ)) • resL s₀ hs₀ ∈ DmL2ᗮ := by
  rw [mem_DmL2_orth_iff]
  filter_upwards [Lp.coeFn_sub (transl τ (resL s₀ hs₀)) (cexp (-(resA s₀ * τ)) • resL s₀ hs₀),
    TrackB.coeFn_transl τ (resL s₀ hs₀), TrackB.ae_eq_comp_sub τ (coeFn_resL hs₀),
    Lp.coeFn_smul (cexp (-(resA s₀ * τ))) (resL s₀ hs₀), coeFn_resL hs₀] with u hs h1 h2 hsm he hu
  rw [hs, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, he, resFun_of_neg s₀ (by linarith), resFun_of_neg s₀ hu,
    smul_eq_mul, ← Complex.exp_add, sub_eq_zero]
  congr 1
  push_cast
  ring

theorem neg_resA_one_sub_half (ρ : ℂ) : -resA (1 - ρ / 2) = conj (ρ / 2 - 1 / 2) := by
  have h : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  have h' : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [resA_one_sub_half, map_sub, map_div₀, h, h']
  ring

end RH.WaveSystem.TrackG1
