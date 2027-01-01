import Vendor.Whole.Dec31.UnfoldedOnly.Shift
import Vendor.Whole.Dec30.EinsteinLimit.Dist

/-!
# The bonds of a moved function, for the form domain

Eighth file of the second half of Root II on the unfolded lattice. `Cut χ χ₂ …` is a cut-off `χ` in the table with a second one that is `1` where `χ` is not `0`, and room for the motion. `θ` is `χ` at the point `j`, carried to all the copies.

* `wS s`: the coupling of the configuration with the point `j` moved back, carried to all the copies, divided by `1 + V`. `wD`: the derivative of the coupling along the motion, divided by `1 + V`. `wS_sub`, **`wS_deriv`**: `wS` has at `s = 0` the derivative `−wD`, and `|wS s − wS 0| ≤ C |s|`.
* `shC_zero`, `core_norm`, `core_grad`: at `s = 0` the moved function is `θF`. **`core_pot`**: the bonds of the moved function are `∫ wS (1 + V)|θF|²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.UnfoldedLimit (gS)
open RH.GravityLaw.EinsteinLimit (cpl cpl_cz contDiffOn_cpl)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-- A function read with one point in the table is continuous. -/
theorem continuous_tg {j : Fin (N + 1)} {U : Cf N → ℝ} {K : Set ℍ} (hK : IsCompact K) (hKt : K ⊆ tile) (h0 : ∀ z, z j ∉ K → U z = 0) (hU : Continuous U) : Continuous (tg j U) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases tg_cases (j := j) hKt z with ⟨g, hg⟩ | h
  · exact ((hU.comp (continuous_const_smul g)).continuousAt).congr (tg_near hg).symm
  · exact continuousAt_const.congr (tg_near_zero hK h0 h).symm

/-! ## 1. Cut-offs with room -/

/-- A cut-off with a second one that is `1` on its support, and room for the motion. -/
structure Cut (χ χ₂ : ℂ → ℝ) (K K₂ : Set ℍ) (α β s₀ C : ℝ) : Prop where
  one : SiteF χ K
  two : SiteF χ₂ K₂
  sub : K ⊆ K₂
  eq_one : ∀ z ∈ K, χ₂ (z : ℍ) = 1
  nonneg : ∀ z, 0 ≤ χ₂ z
  le_one : ∀ z, χ₂ z ≤ 1
  room : Room K₂ α β s₀ C
  pos : 0 < s₀
  const : 0 ≤ C

section cut

variable {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C) (j : Fin (N + 1))

theorem Cut.roomK (hc : Cut χ χ₂ K K₂ α β s₀ C) : Room K α β s₀ C := fun s hs z hz => hc.room s hs z (hc.sub hz)

theorem Cut.zero_le (hc : Cut χ χ₂ K K₂ α β s₀ C) : |(0 : ℝ)| ≤ s₀ := by rw [abs_zero]; exact hc.pos.le

/-- The coupling of the configuration moved back, where the point `j` is near the cut-off. -/
def mpot (χ₂ : ℂ → ℝ) (α β : ℝ) (j : Fin (N + 1)) (s : ℝ) (z : Cf N) : ℝ := χ₂ (z j) * coupling (mij α β j s z)

include hc

theorem mpot_cont (s : ℝ) : Continuous (mpot χ₂ α β j s) :=
  (hc.two.smooth.continuous.comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j))).mul (continuous_couplingN.comp (continuous_mij.comp (by fun_prop : Continuous fun z : Cf N => (s, z))))

theorem mpot_off (s : ℝ) (z : Cf N) (hz : z j ∉ K₂) : mpot χ₂ α β j s z = 0 := by rw [mpot, hc.two.off _ hz, zero_mul]

/-- The weight of the bonds of the configuration moved back. -/
def Cut.wS (s : ℝ) : C(Cf N, ℂ) := ⟨fun z => ((tg j (mpot χ₂ α β j s) z / (1 + coupling z) : ℝ) : ℂ),
  Complex.continuous_ofReal.comp ((continuous_tg hc.two.cpt hc.two.sub (mpot_off hc j s) (mpot_cont hc j s)).div (continuous_const.add continuous_couplingN) fun z => by have := coupling_nn z; positivity)⟩

/-- The derivative of the coupling along the motion of the point `j`. -/
def dcp (χ₂ : ℂ → ℝ) (α β : ℝ) (j : Fin (N + 1)) (z : Cf N) : ℝ := χ₂ (z j) * fderiv ℝ cpl (cz z) (Pi.single j ((α : ℂ) + β * z j))

theorem dcp_cont : Continuous (dcp χ₂ α β j) := by
  have h1 : ContinuousOn (fderiv ℝ (cpl (N := N + 1))) (upN (N + 1)) := (contDiffOn_cpl (n := 1) one_ne_zero).continuousOn_fderiv_of_isOpen isOpen_upN le_rfl
  have hcz : Continuous fun z : Cf N => cz z := continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)
  have hj : Continuous fun z : Cf N => ((z j : ℍ) : ℂ) := UpperHalfPlane.continuous_coe.comp (continuous_apply j)
  refine (hc.two.smooth.continuous.comp hj).mul ((h1.comp_continuous hcz fun z => cz_mem z).clm_apply ?_)
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).continuous.comp (continuous_const.add (continuous_const.mul hj))

theorem dcp_off (z : Cf N) (hz : z j ∉ K₂) : dcp χ₂ α β j z = 0 := by rw [dcp, hc.two.off _ hz, zero_mul]

/-- The weight of the derivative of the bonds. -/
def Cut.wD : C(Cf N, ℂ) := ⟨fun z => ((tg j (dcp χ₂ α β j) z / (1 + coupling z) : ℝ) : ℂ),
  Complex.continuous_ofReal.comp ((continuous_tg hc.two.cpt hc.two.sub (dcp_off hc j) (dcp_cont hc j)).div (continuous_const.add continuous_couplingN) fun z => by have := coupling_nn z; positivity)⟩

omit hc in
/-- The constant of the change of the coupling. -/
def BN (N : ℕ) (C s₀ : ℝ) : ℝ := (N + 1 : ℕ) * (2 * C + 4 * C ^ 2 * s₀) + 2 * C

theorem BN_nonneg : 0 ≤ BN N C s₀ := by have := hc.const; have := hc.pos; unfold BN; positivity

theorem wS_sub {s : ℝ} (hs : |s| ≤ s₀) (z : Cf N) : ‖hc.wS j s z - hc.wS j 0 z‖ ≤ BN N C s₀ * |s| := by
  have hV := coupling_nn z
  have hB := BN_nonneg (N := N) hc
  have e : hc.wS j s z - hc.wS j 0 z = (((tg j (mpot χ₂ α β j s) z - tg j (mpot χ₂ α β j 0) z) / (1 + coupling z) : ℝ) : ℂ) := by
    show ((_ : ℝ) : ℂ) - ((_ : ℝ) : ℂ) = _
    rw [← Complex.ofReal_sub, sub_div]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + coupling z), div_le_iff₀ (by positivity)]
  by_cases h : ∃ g : W, g • z ∈ gset j
  · obtain ⟨g, hg⟩ := h
    rw [tg_of_mem hg, tg_of_mem hg, mpot, mpot, ← mul_sub, abs_mul, abs_of_nonneg (hc.nonneg _)]
    by_cases hz : (g • z) j ∈ K₂
    · have h1 := coupling_mij j hc.room hc.const hs hz
      have h2 : mij α β j 0 (g • z) = g • z := by have := mij_mvj (α := α) (β := β) (j := j) 0 (g • z); rwa [mvj_zero] at this
      rw [h2]
      rw [show coupling (g • z) = coupling z from coupling_smul g z] at h1 ⊢
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc.le_one _)).trans h1
    · rw [hc.two.off _ hz, zero_mul]; positivity
  · rw [tg_of_not h, tg_of_not h, sub_self, abs_zero]; positivity

theorem wS_zero (z : Cf N) : ‖hc.wS j 0 z‖ ≤ 1 := by
  have hV := coupling_nn z
  show ‖((_ : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + coupling z), div_le_iff₀ (by positivity), one_mul]
  by_cases h : ∃ g : W, g • z ∈ gset j
  · obtain ⟨g, hg⟩ := h
    have h2 : mij α β j 0 (g • z) = g • z := by have := mij_mvj (α := α) (β := β) (j := j) 0 (g • z); rwa [mvj_zero] at this
    rw [tg_of_mem hg, mpot, h2, show coupling (g • z) = coupling z from coupling_smul g z, abs_mul, abs_of_nonneg (hc.nonneg _), abs_of_nonneg hV]
    have := mul_le_of_le_one_left hV (hc.le_one ((g • z) j))
    linarith
  · rw [tg_of_not h, abs_zero]; positivity

theorem wS_le {s : ℝ} (hs : |s| ≤ s₀) (z : Cf N) : ‖hc.wS j s z‖ ≤ 1 + BN N C s₀ * s₀ := by
  have h1 := wS_sub hc j hs z
  have h2 := wS_zero hc j z
  have h3 := norm_add_le (hc.wS j s z - hc.wS j 0 z) (hc.wS j 0 z)
  rw [sub_add_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left hs (BN_nonneg (N := N) hc)
  linarith

/-- **The derivative of the weight.** -/
theorem wS_deriv (z : Cf N) : HasDerivAt (fun s => hc.wS j s z) (-hc.wD j z) 0 := by
  have hV := coupling_nn z
  have key : HasDerivAt (fun s => tg j (mpot χ₂ α β j s) z) (-tg j (dcp χ₂ α β j) z) 0 := by
    by_cases h : ∃ g : W, g • z ∈ gset j
    · obtain ⟨g, hg⟩ := h
      simp only [tg_of_mem hg]
      set w := g • z
      have hm0 : mij α β j 0 w = w := by have := mij_mvj (α := α) (β := β) (j := j) 0 w; rwa [mvj_zero] at this
      -- the curve of the configuration moved back
      have h1 : HasDerivAt (fun s => (mi α β s (w j) : ℂ)) (-((α : ℂ) + β * w j)) 0 := by
        have e : (fun s => (mi α β s (w j) : ℂ)) = fun s => ((Real.exp (-(β * s)) : ℝ) : ℂ) * ((w j : ℂ) - ((α * s : ℝ) : ℂ)) := funext fun s => mi_coe s _
        have d1 : HasDerivAt (fun s : ℝ => Real.exp (-(β * s))) (-β) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_mul β).neg).exp
          simpa using this
        have d2 : HasDerivAt (fun s : ℝ => α * s) α 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
        rw [e]
        refine ((d1.ofReal_comp).mul (d2.ofReal_comp.const_sub (w j : ℂ))).congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun s => cz (mij α β j s w)) (Pi.single j (-((α : ℂ) + β * w j))) 0 := by
        have e : (fun s => cz (mij α β j s w)) = fun s => cz w + ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j ((mi α β s (w j) : ℂ) - w j) := by
          funext s i
          by_cases hi : i = j
          · subst hi; simp [cz, mij_self]
          · simp [cz, mij, hi]
        rw [e]
        exact ((ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub_const _)).const_add _
      have h3 := (RootIILimit.differentiableAt_up (contDiffOn_cpl (n := 1) one_ne_zero) w)
      rw [← hm0] at h3
      have h4 := (h3.comp_hasDerivAt (0 : ℝ) h2).const_mul (χ₂ (w j))
      refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · show χ₂ (w j) * coupling (mij α β j s w) = χ₂ (w j) * cpl (cz (mij α β j s w)); rw [cpl_cz]
      · rw [hm0, dcp, Pi.single_neg, map_neg]; ring
    · simp only [tg_of_not h, neg_zero]; exact hasDerivAt_const _ _
  refine ((key.div_const (1 + coupling z)).ofReal_comp).congr_deriv ?_
  show ((_ : ℝ) : ℂ) = -((_ : ℝ) : ℂ)
  rw [← Complex.ofReal_neg, neg_div]

theorem wD_le (z : Cf N) : ‖hc.wD j z‖ ≤ BN N C s₀ := by
  rw [← norm_neg]
  refine (wS_deriv hc j z).le_of_lip' (BN_nonneg (N := N) hc) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [sub_zero, Real.norm_eq_abs]
  exact wS_sub hc j hs.le z

/-! ## 2. The moved vector on the form domain -/

variable {B : ℝ} (h : Inv (tg j (siteU (N := N) χ j)) B)

/-- At `s = 0` it is the product with the cut-off. -/
theorem shC_zero (F : CoreU (N + 1)) : shC hc.one j hc.roomK hc.zero_le F = h.mulC F := by
  refine Subtype.ext (funext fun z => ?_)
  show glue (gset j) (fun z => VF χ j F.1 (mvj α β j 0 z)) z = (tg j (siteU χ j) z : ℂ) * F.1 z
  simp only [mvj_zero]
  by_cases hz : ∃ g : W, g • z ∈ gset j
  · obtain ⟨g, hg⟩ := hz
    rw [glue_of_mem (gset_nr j) hg, tg_of_mem hg, VF, show F.1 (g • z) = (chi g : ℂ) * F.1 z from IsCoreU.odd F.2 g z]
    linear_combination ((siteU χ j (g • z) : ℂ) * F.1 z) * chi_sq' g
  · rw [glue_of_not hz, tg_of_not hz, Complex.ofReal_zero, zero_mul]

theorem core_norm (F : CoreU (N + 1)) : ‖embU N 1 (h.mulQ (toQU 1 F))‖ ^ 2 = ∫ z, ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  rw [h.mulQ_toQU, ← shC_zero hc j h]; exact shC_norm hc.one j hc.roomK F hc.zero_le

theorem core_grad (F : CoreU (N + 1)) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (h.mulQ (toQU 1 F))‖ ^ 2 = ∫ z, gden i (VF χ j F.1) z ∂volN (N + 1) := by
  rw [h.mulQ_toQU, ← shC_zero hc j h]; exact shC_grad hc.one j hc.roomK F hc.zero_le i

/-- **The bonds of the moved function.** -/
theorem core_pot (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ∑ i, ‖gapC N i (toQU 1 (shC hc.one j hc.roomK hs F))‖ ^ 2 = wq (hc.wS j s) _ (wS_le hc j hs) (h.mulQ (toQU 1 F)) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hc.one j hc.roomK F
  have hV := c2_VF hc.one j F
  have h00 : ∀ z, z ∉ Kf → VF χ j F.1 z = 0 := fun z hz => by have := (h0 0 hc.zero_le z hz).1; rwa [mvj_zero] at this
  have e0 : h.mulC F = lC hK hKj hV h00 := by
    rw [← shC_zero hc j h]
    refine Subtype.ext ?_
    show glue (gset j) (fun z => VF χ j F.1 (mvj α β j 0 z)) = glue Kf (VF χ j F.1)
    simp only [mvj_zero]
    exact (glue_gset hKj h00).symm
  have hC : IsCoreU (h.mulC F).1 := (h.mulC F).2
  have iv : ∀ {f : Cf N → ℝ}, Continuous f → (∀ z, z ∉ Kf → f z = 0) → Integrable f (volN (N + 1)) := fun hf hz => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)
  have cm : Continuous fun z : Cf N => mij α β j s z := continuous_mij.comp (by fun_prop : Continuous fun z : Cf N => (s, z))
  -- the left side
  have e1 : ∑ i, ‖gapC N i (toQU 1 (shC hc.one j hc.roomK hs F))‖ ^ 2 = ∫ z, mpot χ₂ α β j s z * ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
    simp only [shC_pot hc.one j hc.roomK F hs]
    rw [← integral_finsetSum _ fun i _ => iv (f := fun z => gap i (mij α β j s z) ^ 2 * ‖VF χ j F.1 z‖ ^ 2) ((((continuous_gap i).comp cm).pow 2).mul (hV.c1.continuous.norm.pow 2)) fun z hz => by rw [h00 z hz]; simp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ∑ i, gap i (mij α β j s z) ^ 2 * ‖VF χ j F.1 z‖ ^ 2 = _
    rw [← Finset.sum_mul]
    by_cases hz : z j ∈ K
    · have : mpot χ₂ α β j s z = ∑ i, gap i (mij α β j s z) ^ 2 := by rw [mpot, hc.eq_one _ hz, one_mul]; rfl
      simp only [this]
    · have v0 : VF χ j F.1 z = 0 := by rw [VF, siteU, hc.one.off _ hz]; simp
      simp only [v0]; simp
  -- the right side
  have hw : Continuous fun z => tg j (mpot χ₂ α β j s) z := continuous_tg hc.two.cpt hc.two.sub (mpot_off hc j s) (mpot_cont hc j s)
  have hi : ∀ c, Integrable (fun z => hc.wS j s z * ((‖compU 1 (h.mulC F).1 c z‖ ^ 2 : ℝ) : ℂ)) (muU N) := fun c => by
    refine (((hC.memc 1 0 c).integrable_norm_pow two_ne_zero).ofReal (𝕜 := ℂ)).bdd_mul (c := 1 + BN N C s₀ * s₀) (hc.wS j s).continuous.aestronglyMeasurable (ae_of_all _ (wS_le hc j hs))
  have e2 : ∀ (c : CompU (N + 1)) (x : HU N), (x : Cf N → ℂ) =ᵐ[muU N] compU 1 (h.mulC F).1 c → ⟪x, bmul (hc.wS j s) _ (wS_le hc j hs) x⟫_ℂ = ∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 c z‖ ^ 2 : ℝ) : ℂ) ∂muU N := fun c x hx => by
    rw [inner_bmul]
    refine integral_congr_ae ?_
    filter_upwards [hx] with z hz
    rw [hz]
  have e3 : ((wq (hc.wS j s) _ (wS_le hc j hs) (h.mulQ (toQU 1 F)) : ℝ) : ℂ) = ((∫ z, tg j (mpot χ₂ α β j s) z * ‖(h.mulC F).1 z‖ ^ 2 ∂muU N : ℝ) : ℂ) := by
    have f1 : ⟪embU N 1 (h.mulQ (toQU 1 F)), bmul (hc.wS j s) _ (wS_le hc j hs) (embU N 1 (h.mulQ (toQU 1 F)))⟫_ℂ = _ := e2 (Sum.inl none) _ (by rw [h.mulQ_toQU]; exact cvU_ae 1 (Sum.inl none) _)
    have f2 : ∀ i, ⟪gapC N i (h.mulQ (toQU 1 F)), bmul (hc.wS j s) _ (wS_le hc j hs) (gapC N i (h.mulQ (toQU 1 F)))⟫_ℂ = _ := fun i => e2 (Sum.inr i) _ (by rw [h.mulQ_toQU]; exact cvU_ae 1 (Sum.inr i) _)
    have f3 : ∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 (Sum.inl none) z‖ ^ 2 : ℝ) : ℂ) ∂muU N + ∑ i, ∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 (Sum.inr i) z‖ ^ 2 : ℝ) : ℂ) ∂muU N =
        ((∫ z, tg j (mpot χ₂ α β j s) z * ‖(h.mulC F).1 z‖ ^ 2 ∂muU N : ℝ) : ℂ) := by
      rw [← integral_finsetSum _ fun i _ => hi (Sum.inr i), ← integral_add (hi _) (integrable_finsetSum _ fun i _ => hi (Sum.inr i)), ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hV := coupling_nn z
      have g1 : ∀ i, ((‖compU 1 (h.mulC F).1 (Sum.inr i) z‖ ^ 2 : ℝ) : ℂ) = ((gap i z ^ 2 : ℝ) : ℂ) * ((‖(h.mulC F).1 z‖ ^ 2 : ℝ) : ℂ) := fun i => by
        rw [← Complex.ofReal_mul]; congr 1
        simp only [compU, norm_mul, Complex.norm_real, Real.sqrt_one, one_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      show hc.wS j s z * ((‖(h.mulC F).1 z‖ ^ 2 : ℝ) : ℂ) + ∑ i, hc.wS j s z * ((‖compU 1 (h.mulC F).1 (Sum.inr i) z‖ ^ 2 : ℝ) : ℂ) = ((_ : ℝ) : ℂ)
      simp only [g1]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
      show (((tg j (mpot χ₂ α β j s) z / (1 + coupling z) : ℝ)) : ℂ) * _ + ((tg j (mpot χ₂ α β j s) z / (1 + coupling z) : ℝ) : ℂ) * (((coupling z : ℝ) : ℂ) * _) = _
      have : (1 + (coupling z : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + coupling z) ≠ 0)
      push_cast
      field_simp
    rw [← f3, wq, f1]
    simp only [f2]
    have real : ∀ c, (((∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 c z‖ ^ 2 : ℝ) : ℂ) ∂muU N).re : ℝ) : ℂ) = ∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 c z‖ ^ 2 : ℝ) : ℂ) ∂muU N := fun c => by
      have : ∫ z, hc.wS j s z * ((‖compU 1 (h.mulC F).1 c z‖ ^ 2 : ℝ) : ℂ) ∂muU N = ((∫ z, tg j (mpot χ₂ α β j s) z / (1 + coupling z) * ‖compU 1 (h.mulC F).1 c z‖ ^ 2 ∂muU N : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ fun z => (Complex.ofReal_mul _ _).symm)
      rw [this, Complex.ofReal_re]
    rw [Complex.ofReal_add, real, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => real _
  rw [e1, Complex.ofReal_injective e3, e0]
  have hlc : Continuous (lC hK hKj hV h00).1 := (IsCoreU.smooth (lC hK hKj hV h00).2).c1.continuous
  have mn : ∀ z, 0 ≤ mpot χ₂ α β j s z := fun z => mul_nonneg (hc.nonneg _) (coupling_nn _)
  refine (loc_int hKj (f := fun z => mpot χ₂ α β j s z * ‖VF χ j F.1 z‖ ^ 2) (h := fun z => tg j (mpot χ₂ α β j s) z * ‖(lC hK hKj hV h00).1 z‖ ^ 2) ((mpot_cont hc j s).mul (hV.c1.continuous.norm.pow 2)) (hw.mul (hlc.norm.pow 2))
    (fun z => mul_nonneg (mn z) (by positivity)) (fun z => mul_nonneg ?_ (by positivity)) (fun z hz => by rw [h00 z hz]; simp) (fun z g hg => ?_) fun z hz => ?_).symm
  · by_cases hz : ∃ g : W, g • z ∈ gset j
    · obtain ⟨g, hg⟩ := hz; rw [tg_of_mem hg]; exact mn _
    · rw [tg_of_not hz]
  · rw [lC_val, glue_of_mem (nr_sub hKj) hg, norm_mul, norm_chi, one_mul, tg_of_mem (hKj hg)]
  · rw [lC_val, glue_of_not hz]; simp

end cut

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.wS_deriv
#print axioms RH.GravityLaw.UnfoldedOnly.wD_le
#print axioms RH.GravityLaw.UnfoldedOnly.core_pot
