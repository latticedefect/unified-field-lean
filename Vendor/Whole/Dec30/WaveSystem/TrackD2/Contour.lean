import Vendor.Whole.Dec30.WaveSystem.TrackD2.PhiStrip
import Vendor.P2M.Theorems.Thm_Zeta23_Analytic_residueTheorem_finset

/-!
# Layer 2c, Track D2, stage 3: moving the line from `Re s = σ > 1` to `Re s = ½`

**Tree hits used by name.**
* `Zeta23.Analytic.residueTheorem_finset` (`Vendor/P2M/Theorems/Thm_Zeta23_Analytic_residueTheorem_finset.lean`,
  ported from PrimeNumberTheoremAnd): on a rectangle, `(1/2πi)∮ f = Σ A p` for `f` holomorphic off finitely many interior
  points `p` with `f − A p/(s − p) = O(1)` near each; `RectangleIntegral`, `HIntegral`, `VIntegral`
  (`Vendor/P2M/Definitions/Def_Zeta23_FromPNTPlus_ResidueCalcOnRectangles.lean`).
* `Zeta23.WeilEF.vertical_line_shift` (`Vendor/P2M/Sol/S_Zeta23_WeilEF_vertical_line_shift.lean`): the same limit
  argument for a pole-free strip (rectangles `[a, b] × [−R, R]`, horizontal sides to `0`, `intervalIntegral_tendsto_integral`);
  followed here with the pole at `1` added.
* `TrackD2/PhiStrip.lean`: `phiT`, `phiT_differentiableAt`, `norm_phiT_le`, `norm_phiT_line`, `phiT_mul_sub_pole`.
* `TrackD2/Transform.lean`: `differentiable_hhat`, `norm_hhat_le`.

**Here.**
* **`conjP`**, **`hhat_conjP`**: the conjugate profile, `hhat (conjP g) s = conj (hhat g (conj s))`; so the integrand
  `φ(s) ĥ_h(s) conj ĥ_g(σ − it)` of `ipLine` is the holomorphic `φ(s) ĥ_h(s) ĥ_{ḡ}(s)` on the line.
* **`contour`**: for `σ > 1`,
  `∫ φ(σ+it) ĥ_h(σ+it) conj ĥ_g(σ−it) dt = 2π (3/π) ĥ_h(1) conj ĥ_g(1) + ∫ φ(½+it) ĥ_h(½+it) conj ĥ_g(½−it) dt`.

**What is not here.** The symmetrisation on the line and `ipLine_eq` (`TrackD2/LineForm.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD2

open Complex Filter Topology MeasureTheory RH.Paths.Scattering
open scoped ComplexConjugate Real Interval

/-- **The conjugate profile** `u ↦ conj k(u)`. -/
def conjP (P : Profile) : Profile where
  k := fun u => conj (P.k u)
  smooth := Complex.conjCLE.contDiff.comp P.smooth
  compact := P.compact.comp_left (map_zero _)

/-- `hhat (conjP P) s = conj (hhat P (conj s))`. -/
theorem hhat_conjP (P : Profile) (s : ℂ) : hhat (conjP P) s = conj (hhat P (conj s)) := by
  unfold hhat
  rw [← integral_conj]
  congr 1
  ext u
  simp only [conjP, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_conj]

theorem conj_hhat_sub (P : Profile) (c t : ℝ) :
    conj (hhat P ((c : ℂ) - t * I)) = hhat (conjP P) ((c : ℂ) + t * I) := by
  rw [hhat_conjP]
  congr 2
  apply Complex.ext <;> simp

/-- The holomorphic factor `ĥ_h(s) ĥ_{ḡ}(s)`. -/
def Gf (g h : Profile) (s : ℂ) : ℂ := hhat h s * hhat (conjP g) s

/-- The integrand `phiT(s) ĥ_h(s) ĥ_{ḡ}(s)`. -/
def Ff (g h : Profile) (s : ℂ) : ℂ := phiT s * Gf g h s

theorem differentiable_Gf (g h : Profile) : Differentiable ℂ (Gf g h) :=
  (differentiable_hhat h).mul (differentiable_hhat (conjP g))

theorem Gf_one (g h : Profile) : Gf g h 1 = hhat h 1 * conj (hhat g 1) := by
  rw [Gf, hhat_conjP, map_one]

/-- `Ff` is holomorphic at every point of `Re s ≥ ½` other than `1`. -/
theorem Ff_differentiableAt (g h : Profile) {s : ℂ} (hs : 1 / 2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (Ff g h) s :=
  (phiT_differentiableAt hs h1).mul ((differentiable_Gf g h) s)

/-- The product bound for `Gf` in a strip. -/
theorem norm_Gf_le (g h : Profile) (a b : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ x ∈ Set.Icc a b, ∀ y : ℝ, ‖Gf g h ((x : ℂ) + y * I)‖ ≤ D / (1 + y ^ 2) := by
  obtain ⟨Ch, hCh0, hCh⟩ := norm_hhat_le h a b
  obtain ⟨Cg, hCg0, hCg⟩ := norm_hhat_le (conjP g) a b
  refine ⟨Ch * Cg, mul_nonneg hCh0 hCg0, fun x hx y => ?_⟩
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hy1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
  rw [Gf, norm_mul]
  calc ‖hhat h ((x : ℂ) + y * I)‖ * ‖hhat (conjP g) ((x : ℂ) + y * I)‖
      ≤ (Ch / (1 + y ^ 2)) * (Cg / (1 + y ^ 2)) :=
        mul_le_mul (hCh x hx y) (hCg x hx y) (norm_nonneg _) (div_nonneg hCh0 hy.le)
    _ ≤ (Ch / (1 + y ^ 2)) * Cg := by
        gcongr
        exact div_le_self hCg0 hy1
    _ = Ch * Cg / (1 + y ^ 2) := by ring

/-- **Integrable on a vertical line** where `phiT` is bounded. -/
theorem integrable_Ff_line (g h : Profile) {c B : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≠ 1)
    (hB : ∀ y : ℝ, ‖phiT ((c : ℂ) + y * I)‖ ≤ B) :
    Integrable fun y : ℝ => Ff g h ((c : ℂ) + y * I) := by
  obtain ⟨D, hD0, hD⟩ := norm_Gf_le g h c c
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hcont : Continuous fun y : ℝ => Ff g h ((c : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hne : (c : ℂ) + y * I ≠ 1 := by
      intro h1
      have := congrArg Complex.re h1
      simp at this
      exact hc1 this
    have hg : Continuous fun y : ℝ => (c : ℂ) + y * I := by fun_prop
    show ContinuousAt (Ff g h ∘ fun y : ℝ => (c : ℂ) + y * I) y
    exact ContinuousAt.comp_of_eq (Ff_differentiableAt g h (by simpa using hc) hne).continuousAt
      hg.continuousAt rfl
  refine ((integrable_inv_one_add_sq.const_mul (B * D)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_))
  rw [Ff, norm_mul]
  calc ‖phiT ((c : ℂ) + y * I)‖ * ‖Gf g h ((c : ℂ) + y * I)‖ ≤ B * (D / (1 + y ^ 2)) :=
        mul_le_mul (hB y) (hD c ⟨le_rfl, le_rfl⟩ y) (norm_nonneg _) hB0
    _ = B * D * (1 + y ^ 2)⁻¹ := by ring

/-- `phiT` is bounded on the line `Re s = σ > 1`. -/
theorem phiT_bdd_line {σ : ℝ} (hσ : 1 < σ) : ∃ B, ∀ y : ℝ, ‖phiT ((σ : ℂ) + y * I)‖ ≤ B := by
  have hcont : Continuous fun y : ℝ => phiT ((σ : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hne : (σ : ℂ) + y * I ≠ 1 := by
      intro h1
      have := congrArg Complex.re h1
      simp at this
      linarith
    have hg : Continuous fun y : ℝ => (σ : ℂ) + y * I := by fun_prop
    show ContinuousAt (phiT ∘ fun y : ℝ => (σ : ℂ) + y * I) y
    exact ContinuousAt.comp_of_eq (phiT_differentiableAt (by simp; linarith) hne).continuousAt
      hg.continuousAt rfl
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B1 (2 * σ), fun y => ?_⟩
  rcases le_or_gt |y| 1 with hy | hy
  · exact (hB1 y (abs_le.mp hy)).trans (le_max_left _ _)
  · refine (norm_phiT_le (σ₀ := σ) (by simp; linarith) (by simp) (by simpa using hy.le)).trans (le_max_right _ _)

theorem re_line (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp

theorem im_line (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp

/-- **The residue theorem on the rectangle `[½, σ] × [−T, T]`**: one simple pole, at `1`, residue `(3/π) Gf(1)`. -/
theorem rect_identity (g h : Profile) {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T) :
    (∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + (T : ℂ) * I)) +
      I * ((∫ y in (-T)..T, Ff g h ((σ : ℂ) + y * I)) -
        ∫ y in (-T)..T, Ff g h (((1 / 2 : ℝ) : ℂ) + y * I)) =
      2 * π * I * (3 / π * Gf g h 1) := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I with hz
  set w : ℂ := (σ : ℂ) + (T : ℂ) * I with hw
  have hzre : z.re = 1 / 2 := re_line _ _
  have hzim : z.im = -T := im_line _ _
  have hwre : w.re = σ := re_line _ _
  have hwim : w.im = T := im_line _ _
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
  have hHolo : HolomorphicOn (Ff g h) (Rectangle z w \ (({1} : Finset ℂ) : Set ℂ)) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      apply hs.2
      simp [h1]
    exact (Ff_differentiableAt g h (hrect s hs.1) hs1).differentiableWithinAt
  have hnear : ∀ p ∈ ({1} : Finset ℂ),
      (Ff g h - fun s => (fun _ => 3 / π * Gf g h 1) p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact phiT_mul_sub_pole ((differentiable_Gf g h) 1)
  have hres := Zeta23.Analytic.residueTheorem_finset (by rw [hzre, hwre]; linarith)
    (by rw [hzim, hwim]; linarith) {1} (fun _ => 3 / π * Gf g h 1) hS hHolo hnear
  rw [Finset.sum_singleton] at hres
  have h2 : (2 * π * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hR : RectangleIntegral (Ff g h) z w = 2 * π * I * (3 / π * Gf g h 1) := by
    rw [← hres]
    simp only [RectangleIntegral', smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel h2, one_mul]
  unfold RectangleIntegral HIntegral VIntegral at hR
  rw [hzre, hzim, hwre, hwim] at hR
  simp only [smul_eq_mul] at hR
  rw [← hR]
  ring

/-- **Moving the line past the pole**: for `σ > 1`,
`∫ φ(σ+it) ĥ_h(σ+it) conj ĥ_g(σ−it) dt = 2π (3/π) ĥ_h(1) conj ĥ_g(1) + ∫ φ(½+it) ĥ_h(½+it) conj ĥ_g(½−it) dt`. -/
theorem contour (g h : Profile) {σ : ℝ} (hσ : 1 < σ) :
    ∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * conj (hhat g ((σ : ℂ) - t * I)) =
      2 * π * (3 / π * hhat h 1 * conj (hhat g 1)) +
        ∫ t : ℝ, phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 - t * I)) := by
  have ehalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  -- the two vertical lines
  obtain ⟨B, hB⟩ := phiT_bdd_line hσ
  have hIσ := integrable_Ff_line g h (c := σ) (by linarith) (ne_of_gt hσ) hB
  have hIh := integrable_Ff_line g h (c := 1 / 2) le_rfl (by norm_num) (B := 1)
    (fun y => by rw [ehalf, norm_phiT_line])
  -- the horizontal sides
  obtain ⟨D, hD0, hD⟩ := norm_Gf_le g h (1 / 2) σ
  have hside : ∀ T : ℝ, 1 ≤ T → ∀ y : ℝ, |y| = T →
      ‖∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + (y : ℂ) * I)‖ ≤ 2 * σ * (D / (1 + T ^ 2)) * |σ - 1 / 2| := by
    intro T hT y hy
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Ff, norm_mul]
    have hy2 : y ^ 2 = T ^ 2 := by rw [← sq_abs, hy]
    have h1 := norm_phiT_le (σ₀ := σ) (s := (x : ℂ) + y * I) (by rw [re_line]; linarith [hx.1])
      (by rw [re_line]; exact hx.2) (by rw [im_line, hy]; exact hT)
    have h2 := hD x ⟨hx.1.le, hx.2⟩ y
    rw [hy2] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
  set V : ℝ → ℂ := fun T => (∫ y in (-T)..T, Ff g h ((σ : ℂ) + y * I)) -
    ∫ y in (-T)..T, Ff g h (((1 / 2 : ℝ) : ℂ) + y * I) with hVdef
  set Hs : ℝ → ℂ := fun T => (∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + ((-T : ℝ) : ℂ) * I)) -
    ∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + (T : ℂ) * I) with hHdef
  have hV : Tendsto V atTop
      (𝓝 ((∫ y : ℝ, Ff g h ((σ : ℂ) + y * I)) - ∫ y : ℝ, Ff g h (((1 / 2 : ℝ) : ℂ) + y * I))) :=
    (intervalIntegral_tendsto_integral hIσ tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hIh tendsto_neg_atTop_atBot tendsto_id)
  have hH : Tendsto Hs atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun T : ℝ => D / (1 + T ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    have hK : Tendsto (fun T : ℝ => 2 * (2 * σ * (D / (1 + T ^ 2)) * |σ - 1 / 2|)) atTop (𝓝 0) := by
      simpa using ((h1.const_mul (2 * σ)).mul_const |σ - 1 / 2|).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hK
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : 0 < T := by linarith
    calc ‖Hs T‖ ≤ ‖∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x in (1 / 2 : ℝ)..σ, Ff g h (x + (T : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ 2 * σ * (D / (1 + T ^ 2)) * |σ - 1 / 2| + 2 * σ * (D / (1 + T ^ 2)) * |σ - 1 / 2| :=
          add_le_add (hside T hT (-T) (by rw [abs_neg, abs_of_pos hT0]))
            (hside T hT T (abs_of_pos hT0))
      _ = 2 * (2 * σ * (D / (1 + T ^ 2)) * |σ - 1 / 2|) := by ring
  have hid : ∀ᶠ T in atTop, 2 * π * I * (3 / π * Gf g h 1) - Hs T = I * V T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hr := rect_identity g h hσ (by linarith : (0 : ℝ) < T)
    simp only [hVdef, hHdef]
    linear_combination -hr
  have hlim1 := hV.const_mul I
  have hlim2 : Tendsto (fun T => I * V T) atTop (𝓝 (2 * π * I * (3 / π * Gf g h 1) - 0)) :=
    (tendsto_const_nhds.sub hH).congr' hid
  have key := tendsto_nhds_unique hlim1 hlim2
  have key' : (∫ y : ℝ, Ff g h ((σ : ℂ) + y * I)) =
      2 * π * (3 / π * Gf g h 1) + ∫ y : ℝ, Ff g h (((1 / 2 : ℝ) : ℂ) + y * I) := by
    have hc := mul_left_cancel₀ I_ne_zero (key.trans (by ring :
      2 * π * I * (3 / π * Gf g h 1) - 0 = I * (2 * π * (3 / π * Gf g h 1))))
    linear_combination hc
  -- back to `φ` and `conj ĥ_g(σ − it)`
  have eσ : (∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * conj (hhat g ((σ : ℂ) - t * I))) =
      ∫ y : ℝ, Ff g h ((σ : ℂ) + y * I) := by
    congr 1
    ext t
    have hne : (σ : ℂ) + t * I ≠ 1 / 2 := by
      intro h0
      have := congrArg Complex.re h0
      rw [re_line] at this
      norm_num at this
      linarith
    rw [conj_hhat_sub, Ff, Gf, phiT_of_ne hne]
    ring
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have eh : (∫ t : ℝ, phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 - t * I))) =
      ∫ y : ℝ, Ff g h (((1 / 2 : ℝ) : ℂ) + y * I) := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    have hne : (1 / 2 : ℂ) + t * I ≠ 1 / 2 := by
      intro h0
      apply ht
      have := congrArg Complex.im h0
      simpa using this
    have hc := conj_hhat_sub g (1 / 2) t
    rw [ehalf] at hc
    rw [ehalf, hc, Ff, Gf, phiT_of_ne hne]
    ring
  rw [eσ, eh, key', Gf_one]
  ring

end RH.WaveSystem.TrackD2
