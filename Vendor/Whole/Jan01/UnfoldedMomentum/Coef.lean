import Vendor.Whole.Jan01.UnfoldedMomentum.Step
import Vendor.Whole.Dec31.UnfoldedOnly.Field
import Vendor.Whole.Dec30.EinsteinLimit.VacClass
import Vendor.Whole.Dec30.EinsteinLimit.OnlyPde

/-!
# The test field of a universe that crosses walls

Fifth file, classical. Along a universe `u` a tangent vector `V = λ u_t + μ u_θ` is given. Three observables of one point, `χ² · (x, y, 1)` carried along by the relabellings, have a combination `∑ c_k(t, θ) g_k` that vanishes at the universe and has there the gradient `η V`; `η` is a cut-off that vanishes near the walls.
The coefficients are read in whatever copy the universe is in, and do not depend on the copy.

* `cq`, `cf`: the coefficients. `c1_cf`: they are of class `C¹` across all walls.
* `cf_rel`, **`cf_diff`**, **`cf_sq`**: the combination vanishes; its derivative along the universe is `−η ⟨V, ·⟩`; the square of its gradient is `η² ⟨V, V⟩`.
* **`exists_coef`**: the three together, with coefficients continuous at all times.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.EinsteinLimit (coe_mem_tileC im_tileC CutF pair pair_smul contDiffAt_smul)

open scoped Topology ContDiff ComplexConjugate

/-- The coefficients of the observables whose combination vanishes at `w` and has there the gradient `V`. -/
def cq (V w : ℂ) (k : Fin 3) : ℝ := ![V.re / w.im ^ 2, V.im / w.im ^ 2, -(V.re * w.re + V.im * w.im) / w.im ^ 2] k

theorem cq_rel (V w : ℂ) : ∑ k, cq V w k * gk k w = 0 := by
  simp only [Fin.sum_univ_three, cq, gk]
  simp; ring

theorem pair_eq (w u v : ℂ) : pair w u v = (u.re * v.re + u.im * v.im) / w.im ^ 2 := EinsteinLimit.Along.pair_eq w u v

theorem fderiv_gk (w v : ℂ) : fderiv ℝ (gk 0) w v = v.re ∧ fderiv ℝ (gk 1) w v = v.im ∧ fderiv ℝ (gk 2) w v = 0 := by
  have h0 : gk 0 = Complex.reCLM := by funext z; rfl
  have h1 : gk 1 = Complex.imCLM := by funext z; rfl
  have h2 : gk 2 = fun _ => 1 := by funext z; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, ContinuousLinearMap.fderiv]; rfl
  · rw [h1, ContinuousLinearMap.fderiv]; rfl
  · rw [h2]; simp

theorem cq_grad (V w v : ℂ) : ∑ k, cq V w k * fderiv ℝ (gk k) w v = pair w V v := by
  obtain ⟨a, b, c⟩ := fderiv_gk w v
  rw [Fin.sum_univ_three, a, b, c, pair_eq]
  simp [cq]; ring

/-- The product of the gradients of two observables. -/
def gsq (χ : ℂ → ℝ) (k l : Fin 3) (z : ℂ) : ℝ := ∑ b, dS (fk χ k) (dir b) z * dS (fk χ l) (dir b) z

theorem siteF_cutF {χ : ℂ → ℝ} {U : Set ℂ} (h : CutF χ U) : SiteF χ {z : ℍ | (z : ℂ) ∈ tsupport χ} where
  smooth := h.smooth
  cpt := (UpperHalfPlane.isOpenEmbedding_coe.toIsInducing.isCompact_preimage_iff fun z hz => ⟨⟨z, (h.inside hz).2.2.2⟩, rfl⟩).2 h.compact.isCompact
  sub := fun _ hz => coe_mem_tileC.1 (h.inside hz)
  off := fun _ hz => image_eq_zero_of_notMem_tsupport hz

theorem siteF_gsq {χ : ℂ → ℝ} {K : Set ℍ} (h : SiteF χ K) (k l : Fin 3) : SiteF (gsq χ k l) K where
  smooth := ContDiff.sum fun b _ => (dS_smooth (siteF_fk h k).smooth _).mul (dS_smooth (siteF_fk h l).smooth _)
  cpt := h.cpt
  sub := h.sub
  off := fun z hz => Finset.sum_eq_zero fun b _ => by rw [dS_off (siteF_fk h k) hz, zero_mul]

section coef

variable {τ₀ τ₁ L : ℝ} {u : ℝ × ℝ → ℍ} {ν : ℝ → ℝ × ℝ} {η χ : ℂ → ℝ} {U U' : Set ℂ}

/-- The tangent vector in the copy `g`. -/
def tv (u : ℝ × ℝ → ℍ) (ν : ℝ → ℝ × ℝ) (g : W) (r : ℝ × ℝ) : ℂ := fderiv ℝ (fun s => ((g • u s : ℍ) : ℂ)) r (ν r.1)

open Classical in
/-- **The coefficients along the universe**, read in the copy of the table in which it is. -/
def cf (η : ℂ → ℝ) (u : ℝ × ℝ → ℍ) (ν : ℝ → ℝ × ℝ) (k : Fin 3) (r : ℝ × ℝ) : ℝ :=
  if h : ∃ g : W, g • u r ∈ tile then η (Classical.choose h • u r : ℍ) * cq (tv u ν (Classical.choose h) r) (Classical.choose h • u r : ℍ) k else 0

theorem cf_of {k : Fin 3} {g : W} {r : ℝ × ℝ} (hg : g • u r ∈ tile) : cf η u ν k r = η (g • u r : ℍ) * cq (tv u ν g r) (g • u r : ℍ) k := by
  have h : ∃ g : W, g • u r ∈ tile := ⟨g, hg⟩
  have e := copy_eq hg (Classical.choose_spec h)
  rw [cf, dif_pos h, e]

theorem cf_not {k : Fin 3} {r : ℝ × ℝ} (h : ¬∃ g : W, g • u r ∈ tile) : cf η u ν k r = 0 := by rw [cf, dif_neg h]

variable (hη : CutF η U') (su : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r)
include su

theorem cont_u {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) : ContinuousAt u r := UpperHalfPlane.isOpenEmbedding_coe.toIsInducing.continuousAt_iff.2 (su r hr).continuousAt

theorem near_copy {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) {g : W} (hg : g • u r ∈ tile) : ∀ᶠ s in 𝓝 r, g • u s ∈ tile :=
  ((continuous_const_smul g).continuousAt.comp (cont_u su hr)).eventually (isOpen_tile.mem_nhds hg)

include hη

/-- Near an event the coefficients are those of one copy, or zero. -/
theorem cf_cases {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) : (∃ g : W, g • u r ∈ tile) ∨ (∀ k, cf η u ν k =ᶠ[𝓝 r] fun _ => 0) ∧ ¬∃ g : W, g • u r ∈ tile := by
  by_cases h : ∃ g : W, g • u r ∈ tile
  · exact Or.inl h
  refine Or.inr ⟨fun k => ?_, h⟩
  have hs := siteF_cutF hη
  have h1 := site_near (N := 0) hs.cpt 0 (fun _ => u r) fun g hg => h ⟨g, hs.sub hg⟩
  have h2 : Tendsto (fun s => (fun _ : Fin (0 + 1) => u s)) (𝓝 r) (𝓝 fun _ => u r) := tendsto_pi_nhds.2 fun _ => cont_u su hr
  filter_upwards [h2.eventually h1] with s hs'
  by_cases h3 : ∃ g : W, g • u s ∈ tile
  · obtain ⟨g, hg⟩ := h3
    rw [cf_of hg, hs.off _ (hs' g), zero_mul]
  · exact cf_not h3

/-- The coefficients in one copy are of class `C¹`. -/
theorem c1_copy (hν : ContDiff ℝ 1 ν) {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) (g : W) (k : Fin 3) : ContDiffAt ℝ 1 (fun s => η (g • u s : ℍ) * cq (tv u ν g s) (g • u s : ℍ) k) r := by
  have hw := contDiffAt_smul g (su r hr)
  have hw1 := hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hV : ContDiffAt ℝ 1 (tv u ν g) r := (hw.fderiv_right (m := 1) (by norm_num)).clm_apply ((hν.comp contDiff_fst).contDiffAt)
  have re : ∀ {f : ℝ × ℝ → ℂ}, ContDiffAt ℝ 1 f r → ContDiffAt ℝ 1 (fun s => (f s).re) r := fun h => Complex.reCLM.contDiff.contDiffAt.comp r h
  have im : ∀ {f : ℝ × ℝ → ℂ}, ContDiffAt ℝ 1 f r → ContDiffAt ℝ 1 (fun s => (f s).im) r := fun h => Complex.imCLM.contDiff.contDiffAt.comp r h
  have h0 : (((g • u r : ℍ) : ℂ).im) ^ 2 ≠ 0 := pow_ne_zero 2 (g • u r).im_pos.ne'
  refine ((hη.smooth.of_le (by exact_mod_cast le_top)).contDiffAt.comp r hw1).mul ?_
  fin_cases k
  · exact (re hV).div ((im hw1).pow 2) h0
  · exact (im hV).div ((im hw1).pow 2) h0
  · exact ((((re hV).mul (re hw1)).add ((im hV).mul (im hw1))).neg).div ((im hw1).pow 2) h0

theorem cf_near {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) {g : W} (hg : g • u r ∈ tile) (k : Fin 3) : cf η u ν k =ᶠ[𝓝 r] fun s => η (g • u s : ℍ) * cq (tv u ν g s) (g • u s : ℍ) k :=
  (near_copy su hr hg).mono fun _ hs => cf_of hs

/-- **The coefficients are of class `C¹` across all walls.** -/
theorem c1_cf (hν : ContDiff ℝ 1 ν) {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) (k : Fin 3) : ContDiffAt ℝ 1 (cf η u ν k) r := by
  rcases cf_cases (ν := ν) hη su hr with ⟨g, hg⟩ | ⟨h, -⟩
  · exact (c1_copy hη su hν hr g k).congr_of_eventuallyEq (cf_near hη su hr hg k)
  · exact contDiffAt_const.congr_of_eventuallyEq (h k)

omit hη su in
/-- The combination vanishes at the universe. -/
theorem cf_rel (r : ℝ × ℝ) : ∑ k, cf η u ν k r * tq (fk χ k) (u r) = 0 := by
  by_cases h : ∃ g : W, g • u r ∈ tile
  · obtain ⟨g, hg⟩ := h
    have e : ∀ k, cf η u ν k r * tq (fk χ k) (u r) = η (g • u r : ℍ) * χ (g • u r : ℍ) ^ 2 * (cq (tv u ν g r) (g • u r : ℍ) k * gk k (g • u r : ℍ)) := fun k => by rw [cf_of hg, tq_of hg, fk]; ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, cq_rel, mul_zero]
  · exact Finset.sum_eq_zero fun k _ => by rw [cf_not h, zero_mul]

variable (hχ : CutF χ U) (hηU : ∀ z, η z ≠ 0 → z ∈ U)
include hχ hηU

/-- **The derivative of the combination along the universe.** -/
theorem cf_diff (hν : ContDiff ℝ 1 ν) {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) (v : ℝ × ℝ) :
    ∑ k, fderiv ℝ (cf η u ν k) r v * tq (fk χ k) (u r) = -(tq η (u r) * pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) (fderiv ℝ (fun r => (u r : ℂ)) r v)) := by
  rcases cf_cases (ν := ν) hη su hr with ⟨g, hg⟩ | ⟨h, hno⟩
  swap
  · rw [tq_not hno, zero_mul, neg_zero]
    exact Finset.sum_eq_zero fun k _ => by rw [(h k).fderiv_eq]; simp
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun s => ((g • u s : ℍ) : ℂ) := ⟨_, rfl⟩
  have sw : DifferentiableAt ℝ w r := by rw [hw]; exact (contDiffAt_smul g (su r hr)).differentiableAt two_ne_zero
  have sf : ∀ k, DifferentiableAt ℝ (fk χ k) (w r) := fun k => ((siteF_fk (siteF_cutF hχ) k).smooth.differentiable (by simp)) _
  have sc : ∀ k, DifferentiableAt ℝ (cf η u ν k) r := fun k => (c1_cf hη su hν hr k).differentiableAt one_ne_zero
  have e1 : ∀ k, tq (fk χ k) (u r) = fk χ k (w r) := fun k => by rw [tq_of hg, hw]
  -- the combination is zero near the event
  have h0 : (fun s => ∑ k, cf η u ν k s * fk χ k (w s)) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [near_copy su hr hg] with s hs
    have := cf_rel (η := η) (χ := χ) (u := u) (ν := ν) s
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [tq_of hs, hw]
  have h1 : HasFDerivAt (fun s => ∑ k, cf η u ν k s * fk χ k (w s)) (∑ k, (cf η u ν k r • (fderiv ℝ (fk χ k) (w r)).comp (fderiv ℝ w r) + fk χ k (w r) • fderiv ℝ (cf η u ν k) r)) r :=
    HasFDerivAt.fun_sum fun k _ => (sc k).hasFDerivAt.mul ((sf k).hasFDerivAt.comp r sw.hasFDerivAt)
  have h2 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) (h1.fderiv.symm.trans (h0.fderiv_eq.trans (by simp : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) r = 0)))
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.zero_apply, Finset.sum_add_distrib] at h2
  have h3 : ∑ k, cf η u ν k r * fderiv ℝ (fk χ k) (w r) (fderiv ℝ w r v) = η (w r) * pair (w r) (tv u ν g r) (fderiv ℝ w r v) := by
    have e2 : ∀ k, cf η u ν k r = η (w r) * cq (tv u ν g r) (w r) k := fun k => by rw [cf_of hg, hw]
    simp only [e2]
    by_cases hz : η (w r) = 0
    · simp [hz]
    have e3 : ∀ k, fderiv ℝ (fk χ k) (w r) = fderiv ℝ (gk k) (w r) := fun k => by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hχ.isOpen.mem_nhds (hηU _ hz)] with z hz'
      rw [fk, hχ.one z hz', one_pow, one_mul]
    simp only [e3, mul_assoc]
    rw [← Finset.mul_sum, cq_grad]
  have h4 : pair (w r) (tv u ν g r) (fderiv ℝ w r v) = pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) (fderiv ℝ (fun r => (u r : ℂ)) r v) := by
    rw [hw]; exact pair_smul g ((su r hr).differentiableAt two_ne_zero) (ν r.1) v
  rw [h3, h4] at h2
  simp only [e1]
  rw [tq_of hg, show η ((g • u r : ℍ) : ℂ) = η (w r) by rw [hw]]
  have h5 : ∑ k, fk χ k (w r) * fderiv ℝ (cf η u ν k) r v = ∑ k, fderiv ℝ (cf η u ν k) r v * fk χ k (w r) := Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h5] at h2
  linarith

/-- **The square of the gradient of the combination, at the universe.** -/
theorem cf_sq {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) :
    ∑ k, ∑ l, cf η u ν k r * cf η u ν l r * tq (gsq χ k l) (u r) = tq η (u r) ^ 2 * pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) := by
  by_cases h : ∃ g : W, g • u r ∈ tile
  swap
  · rw [tq_not h, zero_pow two_ne_zero, zero_mul]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [cf_not h]; ring
  obtain ⟨g, hg⟩ := h
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((g • u r : ℍ) : ℂ) := ⟨_, rfl⟩
  have hy : z.im ≠ 0 := by rw [hz]; exact (g • u r).im_pos.ne'
  have h4 : pair z (tv u ν g r) (tv u ν g r) = pair (u r) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) (fderiv ℝ (fun r => (u r : ℂ)) r (ν r.1)) := by
    rw [hz]; exact pair_smul g ((su r hr).differentiableAt two_ne_zero) (ν r.1) (ν r.1)
  rw [← h4, tq_of hg, ← hz]
  have e2 : ∀ k, cf η u ν k r = η z * cq (tv u ν g r) z k := fun k => by rw [cf_of hg, hz]
  have e1 : ∀ k l, tq (gsq χ k l) (u r) = ∑ b, dS (fk χ k) (dir b) z * dS (fk χ l) (dir b) z := fun k l => by rw [tq_of hg, gsq, hz]
  simp only [e2, e1]
  by_cases h0 : η z = 0
  · simp [h0]
  have e3 : ∀ k v, dS (fk χ k) v z = z.im * fderiv ℝ (gk k) z v := fun k v => by
    have : fderiv ℝ (fk χ k) z = fderiv ℝ (gk k) z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hχ.isOpen.mem_nhds (hηU _ h0)] with z hz'
      rw [fk, hχ.one z hz', one_pow, one_mul]
    rw [dS, this]
  have e4 : ∑ k, ∑ l, η z * cq (tv u ν g r) z k * (η z * cq (tv u ν g r) z l) * ∑ b, dS (fk χ k) (dir b) z * dS (fk χ l) (dir b) z =
      η z ^ 2 * (z.im ^ 2 * ((∑ k, cq (tv u ν g r) z k * fderiv ℝ (gk k) z 1) ^ 2 + (∑ k, cq (tv u ν g r) z k * fderiv ℝ (gk k) z Complex.I) ^ 2)) := by
    simp only [e3, Fintype.sum_bool, Fin.sum_univ_three, dir, if_true, Bool.false_eq_true, if_false]
    ring
  rw [e4, cq_grad, cq_grad, pair_eq, pair_eq, pair_eq]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp; ring

/-- **The test field of a universe**: coefficients that are continuous at all times, with their derivatives on `[s, t]` and the three identities. -/
theorem exists_coef (hν : ContDiff ℝ 1 ν) (pu : ∀ t θ, u (t, θ + L) = u (t, θ)) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) : ∃ c ct cx : Fin 3 → ℝ × ℝ → ℝ,
    (∀ k, Continuous (c k) ∧ Continuous (ct k) ∧ Continuous (cx k)) ∧ (∀ k r θ, c k (r, θ + L) = c k (r, θ)) ∧
    (∀ k r, r ∈ Icc s t → ∀ θ, HasDerivAt (fun x => c k (x, θ)) (ct k (r, θ)) r ∧ HasDerivAt (fun y => c k (r, y)) (cx k (r, θ)) θ) ∧
    ∀ r ∈ Icc s t, ∀ θ, ∑ k, c k (r, θ) * tq (fk χ k) (u (r, θ)) = 0 ∧
      -((ν r).1 * ∑ k, ct k (r, θ) * tq (fk χ k) (u (r, θ)) + (ν r).2 * ∑ k, cx k (r, θ) * tq (fk χ k) (u (r, θ))) - 1 / 2 * ∑ k, ∑ l, c k (r, θ) * c l (r, θ) * tq (gsq χ k l) (u (r, θ)) =
        (tq η (u (r, θ)) - 1 / 2 * tq η (u (r, θ)) ^ 2) * pair (u (r, θ)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (ν r)) (fderiv ℝ (fun r => (u r : ℂ)) (r, θ) (ν r)) := by
  obtain ⟨s', hs1, hs2⟩ := exists_between hs
  obtain ⟨t', ht1, ht2⟩ := exists_between ht
  have hst' : s' ≤ t' := by linarith
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun x => max s' (min t' x) := ⟨_, rfl⟩
  have ccl : Continuous cl := by rw [hcl]; fun_prop
  have mcl : ∀ x, cl x ∈ Ioo τ₀ τ₁ := fun x => by
    rw [hcl]; exact ⟨hs1.trans_le (le_max_left _ _), (max_le hst' (min_le_left _ _)).trans_lt ht2⟩
  have ecl : ∀ x ∈ Icc s' t', cl x = x := fun x hx => by rw [hcl]; simp only [min_eq_right hx.2, max_eq_right hx.1]
  have hI : ∀ r ∈ Icc s t, cl r = r ∧ cl =ᶠ[𝓝 r] id := fun r hr => ⟨ecl r ⟨hs2.le.trans hr.1, hr.2.trans ht1.le⟩, by
    filter_upwards [Ioo_mem_nhds (hs2.trans_le hr.1) (hr.2.trans_lt ht1)] with x hx using ecl x ⟨hx.1.le, hx.2.le⟩⟩
  have comp : ∀ {F : ℝ × ℝ → ℝ}, (∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContinuousAt F r) → Continuous fun r : ℝ × ℝ => F (cl r.1, r.2) := fun {F} hF =>
    continuous_iff_continuousAt.2 fun r => ContinuousAt.comp (f := fun r : ℝ × ℝ => (cl r.1, r.2)) (hF _ (mcl r.1)) ((ccl.comp continuous_fst).prodMk continuous_snd).continuousAt
  have cd : ∀ k v, ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContinuousAt (fun r => fderiv ℝ (cf η u ν k) r v) r := fun k v r hr =>
    (((c1_cf hη su hν hr k).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have per : ∀ k r θ, r ∈ Ioo τ₀ τ₁ → cf η u ν k (r, θ + L) = cf η u ν k (r, θ) := fun k r θ hr => by
    have tvp : ∀ g, tv u ν g (r, θ + L) = tv u ν g (r, θ) := fun g => by
      have e : (fun s : ℝ × ℝ => ((g • u (s + (0, L)) : ℍ) : ℂ)) = fun s => ((g • u s : ℍ) : ℂ) := funext fun s => by rw [show s + (0, L) = (s.1, s.2 + L) by ext <;> simp, pu]
      have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun s => ((g • u s : ℍ) : ℂ)) (x := (r, θ)) (0, L)
      rw [e] at h1
      rw [tv, tv, h1]; simp
    by_cases h : ∃ g : W, g • u (r, θ) ∈ tile
    · obtain ⟨g, hg⟩ := h
      rw [cf_of hg, cf_of (g := g) (by rwa [pu]), pu, tvp]
    · rw [cf_not h, cf_not (by rwa [pu])]
  refine ⟨fun k r => cf η u ν k (cl r.1, r.2), fun k r => fderiv ℝ (cf η u ν k) (cl r.1, r.2) (1, 0), fun k r => fderiv ℝ (cf η u ν k) (cl r.1, r.2) (0, 1),
    fun k => ⟨comp fun r hr => (c1_cf hη su hν hr k).continuousAt, comp (cd k _), comp (cd k _)⟩, fun k r θ => per k _ _ (mcl r), fun k r hr θ => ?_, fun r hr θ => ?_⟩
  · have hr' : ((r, θ) : ℝ × ℝ).1 ∈ Ioo τ₀ τ₁ := ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
    have hd := ((c1_cf hη su hν hr' k).differentiableAt one_ne_zero).hasFDerivAt
    simp only [(hI r hr).1]
    constructor
    · have a : HasDerivAt (fun x : ℝ => (x, θ)) ((1 : ℝ), (0 : ℝ)) r := (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
      have b := hd.comp_hasDerivAt r a
      refine b.congr_of_eventuallyEq ?_
      filter_upwards [(hI r hr).2] with x hx
      rw [hx]; rfl
    · have a : HasDerivAt (fun y : ℝ => (r, y)) ((0 : ℝ), (1 : ℝ)) θ := (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
      exact hd.comp_hasDerivAt θ a
  · have hr' : ((r, θ) : ℝ × ℝ).1 ∈ Ioo τ₀ τ₁ := ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
    simp only [(hI r hr).1]
    refine ⟨cf_rel _, ?_⟩
    have d1 := cf_diff hη su hχ hηU hν hr' (1, 0)
    have d2 := cf_diff hη su hχ hηU hν hr' (0, 1)
    have d3 := cf_sq (ν := ν) hη su hχ hηU hr'
    simp only at d1 d2 d3
    rw [d1, d2, d3]
    obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℝ (fun r => (u r : ℂ)) (r, θ) := ⟨_, rfl⟩
    rw [← hT]
    have e : T (ν r) = (ν r).1 • T (1, 0) + (ν r).2 • T (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    have e2 : pair (u (r, θ)) (T (ν r)) (T (ν r)) = (ν r).1 * pair (u (r, θ)) (T (ν r)) (T (1, 0)) + (ν r).2 * pair (u (r, θ)) (T (ν r)) (T (0, 1)) := by
      nth_rw 2 [e]
      simp only [pair_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
    rw [e2]; ring

end coef

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.exists_coef
