import Vendor.Whole.Dec31.UnfoldedOnly.Compare

/-!
# The function that tells whether the points of an arc are near the path

Fifteenth file of the second half of Root II on the unfolded lattice. `thF b J q ρ j₀` is `1 − ∏_{j ∈ J} b((z_j − q_j)/ρ)`, read with the point `j₀` of the arc in the table.

* `exists_bumpS`: a smooth bump on the plane.
* **`far_th`**: it is a function `Far`, with a gradient at most `D/ρ` at every point, `D` the same for all numbers of points.
* `th_near`: where it is not `1`, one common relabelling carries all the points of the arc to within `ρ` of the path. `th_zero`: where one carries them to within `ρ/2`, it is `0`.
* `gapC_ae`: the component `d(z_i, z_{i+1}) u` of a vector of the form domain is that product.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (coe_mem_tileC)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-- The data of a smooth bump on the plane. -/
structure BumpS (b : ℂ → ℝ) (D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  nonneg : ∀ u, 0 ≤ b u
  le_one : ∀ u, b u ≤ 1
  one : ∀ u, ‖u‖ ≤ 1 / 2 → b u = 1
  zero : ∀ u, 1 ≤ ‖u‖ → b u = 0
  pos : 0 ≤ D
  deriv : ∀ u v, ‖fderiv ℝ b u v‖ ≤ D * ‖v‖

theorem exists_bumpS : ∃ (b : ℂ → ℝ) (D : ℝ), BumpS b D := by
  let f : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hc : Continuous (fderiv ℝ f) := (f.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := (f.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hc
  refine ⟨f, D, f.contDiff, fun u => f.nonneg, fun u => f.le_one, fun u hu => f.one_of_mem_closedBall (by simpa [f] using hu), fun u hu => f.zero_of_le_dist (by simpa [f] using hu), (norm_nonneg _).trans (hD 0), fun u v => ?_⟩
  exact ((fderiv ℝ f u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD u) (norm_nonneg _))

/-! ## 1. Products over an arc -/

theorem prod_site {f : Fin (N + 1) → ℂ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (S : Finset (Fin (N + 1))) :
    C2N (fun z : Cf N => ((∏ j ∈ S, siteU (f j) j z : ℝ) : ℂ)) ∧ ∀ i ∉ S, ∀ v z, DD v i (fun z : Cf N => ((∏ j ∈ S, siteU (f j) j z : ℝ) : ℂ)) z = 0 := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨contDiffOn_const, fun i _ v z => DD_const _ _ _ _⟩
  | insert k S hk ih =>
    have e : (fun z : Cf N => ((∏ j ∈ insert k S, siteU (f j) j z : ℝ) : ℂ)) = fun z => (siteU (f k) k z : ℂ) * ((∏ j ∈ S, siteU (f j) j z : ℝ) : ℂ) := by
      funext z; rw [Finset.prod_insert hk]; push_cast; rfl
    rw [e]
    refine ⟨ContDiffOn.mul (c2_site (hf k) k) ih.1, fun i hi v z => ?_⟩
    rw [DD_mul (c2_site (hf k) k).c1 ih.1.c1, DD_site (hf k), if_neg fun h => hi (by rw [h]; exact Finset.mem_insert_self _ _), ih.2 i fun h => hi (Finset.mem_insert_of_mem h)]
    ring

/-- The bump at a point of the path. -/
def bq (b : ℂ → ℝ) (q : ℂ) (ρ : ℝ) (w : ℂ) : ℝ := b (ρ⁻¹ • (w - q))

theorem bq_smooth {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) (q : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (bq b q ρ) := by
  have h : ContDiff ℝ ∞ fun w : ℂ => ρ⁻¹ • (w - q) := by fun_prop
  exact hb.smooth.comp h

theorem bq_zero {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {q w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ‖w - q‖) : bq b q ρ w = 0 := hb.zero _ (by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul, le_div_iff₀ hρ, one_mul]; exact h)

theorem bq_one {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {q w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖w - q‖ ≤ ρ / 2) : bq b q ρ w = 1 := hb.one _ (by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul, div_le_iff₀ hρ]; linarith)

theorem bq_deriv {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {ρ : ℝ} (hρ : 0 < ρ) (q w v : ℂ) : ‖fderiv ℝ (bq b q ρ) w v‖ ≤ D * (ρ⁻¹ * ‖v‖) := by
  have h1 : HasFDerivAt (fun w : ℂ => ρ⁻¹ • (w - q)) (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const q).const_smul ρ⁻¹
  have h2 : HasFDerivAt (bq b q ρ) _ w := ((hb.smooth.differentiable (by simp)) _).hasFDerivAt.comp w h1
  rw [h2.fderiv]
  refine (hb.deriv _ _).trans (le_of_eq ?_)
  congr 1
  simp [norm_smul, abs_of_pos hρ]

/-- The product of the bumps over an arc. -/
def prF (b : ℂ → ℝ) (J : Finset (Fin (N + 1))) (q : Fin (N + 1) → ℂ) (ρ : ℝ) (z : Cf N) : ℝ := ∏ j ∈ J, siteU (bq b (q j) ρ) j z

/-- **The function that tells whether the points of an arc are near the path**: `0` near, `1` far. -/
def thF (b : ℂ → ℝ) (J : Finset (Fin (N + 1))) (q : Fin (N + 1) → ℂ) (ρ : ℝ) (j₀ : Fin (N + 1)) (z : Cf N) : ℝ := 1 - tg j₀ (prF b J q ρ) z

section th

variable {b : ℂ → ℝ} {D : ℝ} (hb : BumpS b D) {J : Finset (Fin (N + 1))} {q : Fin (N + 1) → ℂ} {ρ Y : ℝ} (hρ : 0 < ρ) (hin : ∀ j ∈ J, ∀ w : ℂ, ‖w - q j‖ ≤ ρ → w ∈ EinsteinLimit.tileC ∧ w.im ≤ Y) {j₀ : Fin (N + 1)} (hj : j₀ ∈ J)
include hb hρ

theorem prF_nonneg (z : Cf N) : 0 ≤ prF b J q ρ z := Finset.prod_nonneg fun _ _ => hb.nonneg _

theorem prF_le_one (z : Cf N) : prF b J q ρ z ≤ 1 := Finset.prod_le_one (fun _ _ => hb.nonneg _) fun _ _ => hb.le_one _

theorem prF_ne {z : Cf N} (h : prF b J q ρ z ≠ 0) : ∀ j ∈ J, ‖(z j : ℂ) - q j‖ ≤ ρ := fun j hj => by
  by_contra h1
  exact h (Finset.prod_eq_zero hj (bq_zero hb hρ (not_le.1 h1).le))

theorem prF_one {z : Cf N} (h : ∀ j ∈ J, ‖(z j : ℂ) - q j‖ ≤ ρ / 2) : prF b J q ρ z = 1 := Finset.prod_eq_one fun j hj => bq_one hb hρ (h j hj)

include hin in
/-- The gradient of the product. -/
theorem gden_prF (hY : 0 ≤ Y) (i : Fin (N + 1)) (z : Cf N) : gden i (fun z => (prF b J q ρ z : ℂ)) z ≤ (2 * (Y * D * ρ⁻¹)) ^ 2 := by
  have hs : ∀ j, ContDiff ℝ ∞ (bq b (q j) ρ) := fun j => bq_smooth hb _ _
  have hP := hb.pos
  have key : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖DD v i (fun z => (prF b J q ρ z : ℂ)) z‖ ≤ Y * D * ρ⁻¹ := fun v hv => by
    by_cases hi : i ∈ J
    · have e : (fun z : Cf N => (prF b J q ρ z : ℂ)) = fun z => (siteU (bq b (q i) ρ) i z : ℂ) * ((∏ j ∈ J.erase i, siteU (bq b (q j) ρ) j z : ℝ) : ℂ) := by
        funext z; rw [prF, ← Finset.mul_prod_erase _ _ hi]; push_cast; rfl
      have h1 := prod_site (N := N) hs (J.erase i)
      rw [e, DD_mul (c2_site (hs i) i).c1 h1.1.c1, h1.2 i (Finset.notMem_erase _ _), mul_zero, add_zero, DD_site (hs i), if_pos rfl, norm_mul, Complex.norm_real, Complex.norm_real]
      have p1 : ‖∏ j ∈ J.erase i, siteU (bq b (q j) ρ) j z‖ ≤ 1 := by
        have p0 : 0 ≤ ∏ j ∈ J.erase i, siteU (bq b (q j) ρ) j z := Finset.prod_nonneg fun _ _ => hb.nonneg _
        rw [Real.norm_of_nonneg p0]; exact Finset.prod_le_one (fun _ _ => hb.nonneg _) fun _ _ => hb.le_one _
      refine (mul_le_of_le_one_right (norm_nonneg _) p1).trans ?_
      by_cases hz : ‖(z i : ℂ) - q i‖ ≤ ρ
      · have a := (hin i hi _ hz).2
        have b' := bq_deriv hb hρ (q i) (z i) v
        have hy0 : 0 ≤ (z i : ℂ).im := (z i).im_pos.le
        rw [dS, norm_mul, Real.norm_of_nonneg hy0]
        calc _ ≤ Y * (D * (ρ⁻¹ * 1)) := mul_le_mul a (b'.trans (by gcongr)) (norm_nonneg _) hY
          _ = _ := by ring
      · have h2 : bq b (q i) ρ =ᶠ[𝓝 (z i : ℂ)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => ‖w - q i‖)).mem_nhds (not_le.1 hz)] with w hw using bq_zero hb hρ (le_of_lt hw)
        rw [dS, h2.fderiv_eq]; simp; positivity
    · have h1 := (prod_site (N := N) hs J).2 i hi v z
      rw [show (fun z : Cf N => (prF b J q ρ z : ℂ)) = fun z => ((∏ j ∈ J, siteU (bq b (q j) ρ) j z : ℝ) : ℂ) from rfl, h1, norm_zero]; positivity
  have k1 := pow_le_pow_left₀ (norm_nonneg _) (key 1 (by simp)) 2
  have k2 := pow_le_pow_left₀ (norm_nonneg _) (key Complex.I (by simp)) 2
  rw [gden]
  nlinarith

/-- The places of the point `j₀` near the path. -/
def kq (q : ℂ) (ρ : ℝ) : Set ℍ := {w : ℍ | ‖(w : ℂ) - q‖ ≤ ρ}

omit hb hρ in
include hin hj in
theorem kq_cpt : IsCompact (kq (q j₀) ρ) ∧ kq (q j₀) ρ ⊆ tile := by
  have h1 : UpperHalfPlane.coe '' kq (q j₀) ρ = Metric.closedBall (q j₀) ρ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
    · intro hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact ⟨⟨w, ((hin j₀ hj w hw).1).2.2.2⟩, hw, rfl⟩
  exact ⟨by rw [isEmbedding_coe.isInducing.isCompact_iff, h1]; exact isCompact_closedBall _ _, fun z hz => coe_mem_tileC.1 (hin j₀ hj z hz).1⟩

include hin hj in
/-- **It is a function `Far`**, with a gradient at most `2 Y D/ρ`. -/
theorem far_th (hY : 0 ≤ Y) : Far (thF b J q ρ j₀) (1 + 2 * (Y * D * ρ⁻¹)) ∧ ∀ i b' z, ‖DD (dir b') i (fun z => (thF b J q ρ j₀ z : ℂ)) z‖ ≤ 2 * (Y * D * ρ⁻¹) := by
  have hP := hb.pos
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (Y * D * ρ⁻¹) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hs : ∀ j, ContDiff ℝ ∞ (bq b (q j) ρ) := fun j => bq_smooth hb _ _
  have c2U : C2N fun z : Cf N => (prF b J q ρ z : ℂ) := (prod_site (N := N) hs J).1
  obtain ⟨k1, k2⟩ := kq_cpt hin hj
  have off : ∀ z : Cf N, z j₀ ∉ kq (q j₀) ρ → prF b J q ρ z = 0 := fun z hz => by
    by_contra h; exact hz (prF_ne hb hρ h j₀ hj)
  have t0 : ∀ z, 0 ≤ tg j₀ (prF b J q ρ) z ∧ tg j₀ (prF b J q ρ) z ≤ 1 := fun z => by
    by_cases h : ∃ g : W, g • z ∈ gset j₀
    · obtain ⟨g, hg⟩ := h; rw [tg_of_mem hg]; exact ⟨prF_nonneg hb hρ _, prF_le_one hb hρ _⟩
    · rw [tg_of_not h]; exact ⟨le_rfl, zero_le_one⟩
  have hct := c2_tg k1 k2 off c2U
  have sm : C2N fun z => (thF b J q ρ j₀ z : ℂ) := by
    have : (fun z => (thF b J q ρ j₀ z : ℂ)) = fun z => 1 + (-1) * (tg j₀ (prF b J q ρ) z : ℂ) := by funext z; rw [thF]; push_cast; ring
    rw [this]; exact C2N.add' contDiffOn_const (hct.const_mul _)
  have gr : ∀ i b' z, ‖DD (dir b') i (fun z => (thF b J q ρ j₀ z : ℂ)) z‖ ≤ X := fun i b' z => by
    have e : (fun z => (thF b J q ρ j₀ z : ℂ)) = fun z => 1 + (-1) * (tg j₀ (prF b J q ρ) z : ℂ) := by funext z; rw [thF]; push_cast; ring
    have c1 : C1N fun _ : Cf N => (1 : ℂ) := contDiffOn_const
    rw [e, DD_add c1 (hct.const_mul _).c1, DD_const, zero_add, DD_smul _ hct.c1, norm_mul, norm_neg, norm_one, one_mul]
    have h1 : gden i (fun z => (tg j₀ (prF b J q ρ) z : ℂ)) z ≤ X ^ 2 := by
      rcases tg_cases (j := j₀) k2 z with ⟨g, h⟩ | h
      · rw [gden_tg c2U h, hX]; exact gden_prF hb hρ hin hY _ _
      · rw [gden, DD_congr (tg_near_zeroC k1 off h), DD_congr (tg_near_zeroC k1 off h), DD_const, DD_const, norm_zero, zero_pow two_ne_zero, add_zero]; positivity
    refine le_of_sq_le_sq (le_trans ?_ h1) hX0
    rw [gden]
    cases b'
    · exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  rw [← hX]
  refine ⟨⟨⟨sm, fun g z => by rw [thF, thF, tg_inv], fun z => ?_, fun i b' z => (gr i b' z).trans (by linarith)⟩, fun z => by rw [thF]; linarith [(t0 z).2], fun z => by rw [thF]; linarith [(t0 z).1]⟩, gr⟩
  rw [thF, abs_le]; constructor <;> linarith [(t0 z).1, (t0 z).2]

/-- **Where it is not `1`, one relabelling carries the points of the arc near the path.** -/
theorem th_near {z : Cf N} (h : thF b J q ρ j₀ z ≠ 1) : ∃ g : W, ∀ j ∈ J, ‖((g • z j : ℍ) : ℂ) - q j‖ ≤ ρ := by
  have h1 : tg j₀ (prF b J q ρ) z ≠ 0 := fun h0 => h (by rw [thF, h0, sub_zero])
  by_cases h2 : ∃ g : W, g • z ∈ gset j₀
  · obtain ⟨g, hg⟩ := h2
    rw [tg_of_mem hg] at h1
    exact ⟨g, prF_ne hb hρ h1⟩
  · exact absurd (tg_of_not h2) h1

include hin hj in
/-- **Where one relabelling carries them to within `ρ/2`, it is `0`.** -/
theorem th_zero {z : Cf N} {g : W} (h : ∀ j ∈ J, ‖((g • z j : ℍ) : ℂ) - q j‖ ≤ ρ / 2) : thF b J q ρ j₀ z = 0 := by
  have hg : g • z ∈ gset j₀ := coe_mem_tileC.1 (hin j₀ hj _ ((h j₀ hj).trans (by linarith))).1
  have h1 := prF_one hb hρ (z := g • z) h
  rw [thF, tg_of_mem hg, h1, sub_self]

include hin in
/-- In the gauge of a point of the arc the relabelling is `1`. -/
theorem th_gauge {j : Fin (N + 1)} (hjJ : j ∈ J) {z : Cf N} (hz : z ∈ gset j) (h : thF b J q ρ j₀ z ≠ 1) : ‖(z j : ℂ) - q j‖ ≤ ρ := by
  obtain ⟨g, hg⟩ := th_near hb hρ h
  have h1 : g • z j ∈ tile := coe_mem_tileC.1 (hin j hjJ _ (hg j hjJ)).1
  have h2 := eq_one_of_mem_tile hz h1
  have h3 := hg j hjJ
  rwa [h2, one_smul] at h3

end th

/-! ## 2. The bonds of a vector of the form domain -/

/-- **The component `d(z_i, z_{i+1}) u` is that product.** -/
theorem gapC_ae (i : Fin (N + 1)) (u : QU N 1) : (gapC N i u : Cf N → ℂ) =ᵐ[muU N] fun z => (gap i z : ℂ) * embU N 1 u z := by
  have gn : ∀ z : Cf N, 0 ≤ gap i z := fun z => dist_nonneg
  let w₁ : C(Cf N, ℂ) := ⟨fun z => ((1 / (1 + gap i z) : ℝ) : ℂ), Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_gap i)) fun z => by have := gn z; positivity)⟩
  let w₂ : C(Cf N, ℂ) := ⟨fun z => ((gap i z / (1 + gap i z) : ℝ) : ℂ), Complex.continuous_ofReal.comp ((continuous_gap i).div (continuous_const.add (continuous_gap i)) fun z => by have := gn z; positivity)⟩
  have h₁ : ∀ z, ‖w₁ z‖ ≤ 1 := fun z => by
    have := gn z
    show ‖((_ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have h₂ : ∀ z, ‖w₂ z‖ ≤ 1 := fun z => by
    have := gn z
    show ‖((_ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have key : bmul w₁ 1 h₁ (gapC N i u) = bmul w₂ 1 h₂ (embU N 1 u) := ext_Q (f := fun u => bmul w₁ 1 h₁ (gapC N i u)) (g := fun u => bmul w₂ 1 h₂ (embU N 1 u)) (by fun_prop) (by fun_prop) (fun F => by
    refine Lp.ext ?_
    filter_upwards [bmul_ae w₁ h₁ (gapC N i (toQU 1 F)), bmul_ae w₂ h₂ (embU N 1 (toQU 1 F)), cvU_ae 1 (Sum.inr i) F, cvU_ae 1 (Sum.inl none) F] with z a b c d
    rw [a, b, show gapC N i (toQU 1 F) z = _ from c, show embU N 1 (toQU 1 F) z = _ from d]
    show ((1 / (1 + gap i z) : ℝ) : ℂ) * (((√1 * gap i z : ℝ) : ℂ) * F.1 z) = ((gap i z / (1 + gap i z) : ℝ) : ℂ) * F.1 z
    rw [Real.sqrt_one]; push_cast; ring) u
  filter_upwards [bmul_ae w₁ h₁ (gapC N i u), bmul_ae w₂ h₂ (embU N 1 u)] with z a b
  rw [key, b] at a
  have hne : (1 + (gap i z : ℂ)) ≠ 0 := by have := gn z; exact_mod_cast (by positivity : (1 + gap i z) ≠ 0)
  have a' : ((gap i z / (1 + gap i z) : ℝ) : ℂ) * embU N 1 u z = ((1 / (1 + gap i z) : ℝ) : ℂ) * gapC N i u z := a
  push_cast at a'
  field_simp at a'
  exact a'.symm

/-- The coupling against the square of a vector of the form domain. -/
theorem int_coupling (u : QU N 1) : Integrable (fun z => coupling z * ‖embU N 1 u z‖ ^ 2) (muU N) ∧ ∫ z, coupling z * ‖embU N 1 u z‖ ^ 2 ∂muU N = ∑ i, ‖gapC N i u‖ ^ 2 := by
  have e : ∀ i, (fun z => ‖gapC N i u z‖ ^ 2) =ᵐ[muU N] fun z => gap i z ^ 2 * ‖embU N 1 u z‖ ^ 2 := fun i => (gapC_ae i u).mono fun z hz => by
    simp only [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hi : ∀ i, Integrable (fun z => gap i z ^ 2 * ‖embU N 1 u z‖ ^ 2) (muU N) := fun i => (integrable_sq _).congr (e i)
  have h1 : (fun z => coupling z * ‖embU N 1 u z‖ ^ 2) = fun z => ∑ i, gap i z ^ 2 * ‖embU N 1 u z‖ ^ 2 := funext fun z => by rw [coupling, Finset.sum_mul]
  rw [h1, integral_finsetSum _ fun i _ => hi i]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [norm_sq_ae (EventuallyEq.refl _ _)]
  exact (integral_congr_ae (e i)).symm

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.far_th
#print axioms RH.GravityLaw.UnfoldedOnly.th_zero
#print axioms RH.GravityLaw.UnfoldedOnly.int_coupling
