import Vendor.Whole.Jan01.UnfoldedMomentum.Mom
import Vendor.Whole.Dec30.EinsteinLimit.VacState

/-!
# An observable of one point, and its change along the step to the next point

Second file. A smooth function `f` with support in a compact part of the open table, carried along by the relabellings, is a function `tq f` of one point of the half plane that no relabelling changes. Two neighbours may lie in different copies of the table.

* `tq`, `tg_eq_tq`: the function `tg j (siteU f j)` of the configuration depends on the point `j` only, and is `tq f` there.
* **`step_exp`**: `tq f (z_{i+1}) − tq f (z_i)` is the gradient of the function along the step, up to a constant times the square of the distance. The constant does not depend on the number of points, nor on the copies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.RootIILimit (dB sB sqd sqd_coe contDiffOn_sB fderiv_sB)
open RH.GravityLaw.EinsteinLimit (dens₀ dB_lf lf lf_len lf_sub_le coe_mem_tileC im_tileC)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

variable {N : ℕ}

/-- **The observable of one point** that is `f` in the table, and that no relabelling changes. -/
def tq (f : ℂ → ℝ) (ζ : ℍ) : ℝ := tg (N := 0) 0 (siteU f 0) fun _ => ζ

theorem tq_of {f : ℂ → ℝ} {g : W} {ζ : ℍ} (h : g • ζ ∈ tile) : tq f ζ = f (g • ζ : ℍ) := tg_of_mem (N := 0) (j := 0) (U := siteU f 0) (z := fun _ => ζ) (g := g) h

theorem tq_not {f : ℂ → ℝ} {ζ : ℍ} (h : ¬∃ g : W, g • ζ ∈ tile) : tq f ζ = 0 := tg_of_not (N := 0) (j := 0) (U := siteU f 0) (z := fun _ => ζ) h

theorem tq_tile {f : ℂ → ℝ} {ζ : ℍ} (h : ζ ∈ tile) : tq f ζ = f ζ := by rw [tq_of (g := 1) (by rwa [one_smul]), one_smul]

theorem tq_inv (f : ℂ → ℝ) (g : W) (ζ : ℍ) : tq f (g • ζ) = tq f ζ := tg_inv (N := 0) (j := 0) (U := siteU f 0) g fun _ => ζ

theorem tg_eq_tq (f : ℂ → ℝ) (j : Fin (N + 1)) (z : Cf N) : tg j (siteU f j) z = tq f (z j) := by
  by_cases h : ∃ g : W, g • z j ∈ tile
  · obtain ⟨g, hg⟩ := h
    rw [tq_of hg, tg_of_mem (j := j) (g := g) hg]; rfl
  · rw [tq_not h, tg_of_not h]

theorem tq_zero {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {ζ : ℍ} (h : ∀ g : W, g • ζ ∉ K) : tq f ζ = 0 := by
  by_cases h1 : ∃ g : W, g • ζ ∈ tile
  · obtain ⟨g, hg⟩ := h1
    rw [tq_of hg, hf.off _ (h g)]
  · exact tq_not h1

theorem tq_bound {f : ℂ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ z : ℍ, |f z| ≤ B) (ζ : ℍ) : |tq f ζ| ≤ B := by
  by_cases h1 : ∃ g : W, g • ζ ∈ tile
  · obtain ⟨g, hg⟩ := h1
    rw [tq_of hg]; exact hf _
  · rw [tq_not h1, abs_zero]; exact hB

theorem continuous_tq {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : Continuous (tq f) := by
  have h1 : Continuous (tg (N := 0) 0 (siteU f 0)) := continuous_tg (N := 0) (j := 0) hf.cpt hf.sub (fun z hz => hf.off _ hz) (hf.smooth.continuous.comp (UpperHalfPlane.continuous_coe.comp (continuous_apply 0)))
  exact h1.comp (continuous_pi fun _ => continuous_id)

/-- **A function of class `C²` and its tangent plane**, on a compact convex set. -/
theorem taylor_cpt {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {S : Set ℂ} (hS : IsCompact S) (hc : Convex ℝ S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, ∀ q ∈ S, |f q - f p - fderiv ℝ f p (q - p)| ≤ M * ‖q - p‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).of_le (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) (h1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp q hq => ?_⟩
  have h2 : ∀ x ∈ S, ‖fderiv ℝ f x - fderiv ℝ f p‖ ≤ max M 0 * ‖x - p‖ := fun x hx =>
    hc.norm_image_sub_le_of_norm_fderiv_le (fun y _ => h1.differentiable one_ne_zero y) (fun y hy => (hM y hy).trans (le_max_left _ _)) hp hx
  have h3 := (hc.inter (convex_closedBall p ‖q - p‖)).norm_image_sub_le_of_norm_fderiv_le' (f := f) (φ := fderiv ℝ f p) (C := max M 0 * ‖q - p‖) (x := p) (y := q)
    (fun x _ => hf.differentiable (by simp) x) (fun x hx => (h2 x hx.1).trans (mul_le_mul_of_nonneg_left (by have := hx.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this) (le_max_right _ _)))
    ⟨hp, by rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _⟩ ⟨hq, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  rw [Real.norm_eq_abs] at h3
  linarith [h3, show max M 0 * ‖q - p‖ * ‖q - p‖ = max M 0 * ‖q - p‖ ^ 2 by ring]

/-- **The change of an observable from a point of the table to any other point.** -/
theorem pair_exp {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : ∃ C : ℝ, 0 ≤ C ∧ (∀ p ∈ tile, ∀ q : ℍ, |tq f q - f p - fderiv ℝ f p (lf p ((q : ℂ) - p))| ≤ C * dist p q ^ 2) ∧
    ∀ p ∉ tile, ∀ q ∈ K, |tq f q| ≤ C * dist p q ^ 2 := by
  obtain ⟨B, hB, hb⟩ := hf.exists_bound
  obtain ⟨δ, hδ, hδK⟩ := hf.cpt.exists_cthickening_subset_open isOpen_tile hf.sub
  have hδt : ∀ x ∈ K, ∀ y : ℍ, dist y x ≤ δ → y ∈ tile := fun x hx y hy => hδK (Metric.mem_cthickening_of_dist_le y x δ _ hx hy)
  have hK' : IsCompact ((fun z : ℍ => (z : ℂ)) '' K) := hf.cpt.image UpperHalfPlane.continuous_coe
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  have hR' : ∀ x ∈ K, ‖(x : ℂ)‖ ≤ max R 0 := fun x hx => (hR _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = max R 0 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R₀ := hR₀ ▸ le_max_right _ _
  rw [← hR₀] at hR'
  -- a convex compact set for the two points
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = Metric.closedBall 0 (3 * R₀) ∩ {z | 1 / 2 ≤ z.im} := ⟨_, rfl⟩
  have cS : IsCompact S := by rw [hS]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have vS : Convex ℝ S := by rw [hS]; exact (convex_closedBall _ _).inter (convex_halfSpace_im_ge _)
  obtain ⟨M, hM, hT⟩ := taylor_cpt hf.smooth cS vS
  obtain ⟨D, hD⟩ := cS.exists_bound_of_continuousOn (f := fderiv ℝ f) (hf.smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = max D 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D₀ := hD₀ ▸ le_max_right _ _
  have hD' : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ D₀ := fun x hx => (hD x hx).trans (hD₀ ▸ le_max_left _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (2 * R₀) + 1 + 2 * (2 * R₀) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧ e ≤ 1 := ⟨min δ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  -- off `K` the function vanishes with its derivative
  have off : ∀ p : ℍ, p ∉ K → fderiv ℝ f p = 0 := fun p hp => by
    have h1 : f =ᶠ[𝓝 (p : ℂ)] fun _ => 0 := by
      have h2 : ((fun z : ℍ => (z : ℂ)) '' K)ᶜ ∩ {z : ℂ | 0 < z.im} ∈ 𝓝 (p : ℂ) := (hK'.isClosed.isOpen_compl.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
        ⟨by rintro ⟨x, hx, e⟩; exact hp (UpperHalfPlane.ext e ▸ hx), p.im_pos⟩
      filter_upwards [h2] with x hx
      have := hf.off ⟨x, hx.2⟩ fun h => hx.1 ⟨_, h, rfl⟩
      exact this
    rw [h1.fderiv_eq]; simp
  have inK : ∀ p ∈ K, (p : ℂ) ∈ S := fun p hp => by
    have h1 := im_tileC (coe_mem_tileC.2 (hf.sub hp))
    rw [hS]
    refine ⟨?_, show (1 : ℝ) / 2 ≤ (p : ℂ).im by linarith⟩
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hR' p hp]
  have grad : ∀ p q : ℍ, |fderiv ℝ f p (lf p ((q : ℂ) - p))| ≤ D₀ * R₀ * dist p q := fun p q => by
    by_cases hp : p ∈ K
    · rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [lf_len, ← mul_assoc]
      have h1 : p.im ≤ R₀ := (le_abs_self _).trans ((Complex.abs_im_le_norm (p : ℂ)).trans (hR' p hp))
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hD' _ (inK p hp)) h1 p.im_pos.le hD0) dist_nonneg
    · rw [off p hp]; simp; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * B / e ^ 2 + D₀ * R₀ / e + (M + D₀ * Q) * (2 * R₀) ^ 2 := ⟨_, rfl⟩
  refine ⟨C, by rw [hC]; positivity, fun p hp q => ?_, fun p hp q hq => ?_⟩
  swap
  · have hd : e ≤ dist p q := not_lt.1 fun h => hp (hδt q hq p (h.le.trans he1))
    refine (tq_bound hB hb q).trans ?_
    have h2 : 1 ≤ dist p q / e := (one_le_div he).2 hd
    have h3 : 2 * B ≤ 2 * B / e ^ 2 * dist p q ^ 2 := by
      rw [show 2 * B / e ^ 2 * dist p q ^ 2 = 2 * B * (dist p q / e) ^ 2 by field_simp]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
    have h5 : 0 ≤ (D₀ * R₀ / e + (M + D₀ * Q) * (2 * R₀) ^ 2) * dist p q ^ 2 := by positivity
    rw [hC, add_assoc, add_mul]; linarith
  have d0 : 0 ≤ dist p q := dist_nonneg
  rcases le_or_gt e (dist p q) with hd | hd
  · -- far apart
    have a1 := tq_bound hB hb q
    have a2 := hb p
    have a3 := grad p q
    have h1 : |tq f q - f p - fderiv ℝ f p (lf p ((q : ℂ) - p))| ≤ 2 * B + D₀ * R₀ * dist p q := by
      rw [abs_le] at a1 a2 a3 ⊢
      constructor <;> linarith
    refine h1.trans ?_
    have h2 : 1 ≤ dist p q / e := (one_le_div he).2 hd
    have h3 : 2 * B ≤ 2 * B / e ^ 2 * dist p q ^ 2 := by
      rw [show 2 * B / e ^ 2 * dist p q ^ 2 = 2 * B * (dist p q / e) ^ 2 by field_simp]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
    have h4 : D₀ * R₀ * dist p q ≤ D₀ * R₀ / e * dist p q ^ 2 := by
      rw [show D₀ * R₀ / e * dist p q ^ 2 = D₀ * R₀ * dist p q * (dist p q / e) by field_simp]
      exact le_mul_of_one_le_right (by positivity) h2
    have h5 : 0 ≤ (M + D₀ * Q) * (2 * R₀) ^ 2 * dist p q ^ 2 := by positivity
    rw [hC, add_mul, add_mul]; linarith
  · by_cases hpq : p ∈ K ∨ q ∈ K
    · -- near, in the table
      have hqt : q ∈ tile := by
        rcases hpq with h | h
        · exact hδt p h q (by rw [dist_comm]; exact hd.le.trans he1)
        · exact hf.sub h
      have h1 := im_tileC (coe_mem_tileC.2 hp)
      have h2 := im_tileC (coe_mem_tileC.2 hqt)
      have ex : Real.exp (dist p q) - 1 ≤ 2 * dist p q := by
        have := Real.abs_exp_sub_one_le (x := dist p q) (by rw [abs_of_nonneg d0]; exact hd.le.trans he2)
        rw [abs_of_nonneg d0] at this
        exact (le_abs_self _).trans this
      have near : ‖(q : ℂ) - p‖ ≤ 2 * R₀ * dist p q := by
        rcases hpq with h | h
        · have k := UpperHalfPlane.dist_coe_le q p
          have h3 : p.im ≤ R₀ := (le_abs_self _).trans ((Complex.abs_im_le_norm (p : ℂ)).trans (hR' p h))
          rw [dist_eq_norm, dist_comm q p] at k
          refine k.trans ((mul_le_mul h3 ex (sub_nonneg.2 (Real.one_le_exp d0)) hR0).trans (le_of_eq (by ring)))
        · have k := UpperHalfPlane.dist_coe_le p q
          have h3 : q.im ≤ R₀ := (le_abs_self _).trans ((Complex.abs_im_le_norm (q : ℂ)).trans (hR' q h))
          rw [dist_comm, dist_eq_norm] at k
          refine k.trans ((mul_le_mul h3 ex (sub_nonneg.2 (Real.one_le_exp d0)) hR0).trans (le_of_eq (by ring)))
      have near' : ‖(q : ℂ) - p‖ ≤ 2 * R₀ := near.trans (by nlinarith)
      have pS : (p : ℂ) ∈ S ∧ (q : ℂ) ∈ S := by
        have n3 : ‖(p : ℂ)‖ ≤ 3 * R₀ ∧ ‖(q : ℂ)‖ ≤ 3 * R₀ := by
          rcases hpq with h | h
          · refine ⟨by linarith [hR' p h], ?_⟩
            have := norm_add_le ((q : ℂ) - p) p
            rw [sub_add_cancel] at this; linarith [hR' p h]
          · refine ⟨?_, by linarith [hR' q h]⟩
            have := norm_sub_le (q : ℂ) ((q : ℂ) - p)
            rw [sub_sub_cancel] at this; linarith [hR' q h]
        rw [hS]
        exact ⟨⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact n3.1, show (1 : ℝ) / 2 ≤ (p : ℂ).im by linarith⟩, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact n3.2, show (1 : ℝ) / 2 ≤ (q : ℂ).im by linarith⟩⟩
      have t1 := hT p pS.1 q pS.2
      have t2 := lf_sub_le (R := 2 * R₀) (show 1 / 2 ≤ (p : ℂ).im by linarith) (show 1 / 2 ≤ (q : ℂ).im by linarith) near'
      rw [← hQ] at t2
      have t3 : |fderiv ℝ f p (lf p ((q : ℂ) - p) - ((q : ℂ) - p))| ≤ D₀ * (Q * ‖(q : ℂ) - p‖ ^ 2) := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD' _ pS.1) t2 (norm_nonneg _) hD0)
      have t4 : |tq f q - f p - fderiv ℝ f p (lf p ((q : ℂ) - p))| ≤ (M + D₀ * Q) * ‖(q : ℂ) - p‖ ^ 2 := by
        rw [tq_tile hqt]
        rw [map_sub] at t3
        rw [abs_le] at t1 t3 ⊢
        constructor <;> linarith
      refine t4.trans ?_
      have t5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) near 2) (show 0 ≤ M + D₀ * Q by positivity)
      refine t5.trans ?_
      have t6 : 0 ≤ (2 * B / e ^ 2 + D₀ * R₀ / e) * dist p q ^ 2 := by positivity
      rw [hC, add_mul _ _ (dist p q ^ 2), show (M + D₀ * Q) * (2 * R₀) ^ 2 * dist p q ^ 2 = (M + D₀ * Q) * (2 * R₀ * dist p q) ^ 2 by ring]
      linarith
    · -- both outside
      push Not at hpq
      have z1 : tq f q = 0 := tq_zero hf fun g hg => by
        have h1 : g • p ∈ tile := hδt _ hg _ (by rw [dist_smul]; exact hd.le.trans he1)
        have h2 : g = 1 := by
          have h3 := copy_eq (g := 1) (h := g) (z := p) (by rwa [one_smul]) h1
          exact h3
        rw [h2, one_smul] at hg
        exact hpq.2 hg
      rw [z1, hf.off p hpq.1, off p hpq.1]
      simp; rw [hC]; positivity

/-- The square of a bond as a function of class `C²`. -/
theorem c2_bond (i : Fin (N + 1)) : C2N fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ) := by
  have h1 : ContDiffOn ℝ 2 (fun ζ : Fin (N + 1) → ℂ => ((sB i ζ : ℝ) : ℂ)) (upN (N + 1)) := 
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((EinsteinLimit.contDiffOn_sqd_all two_ne_zero).comp (contDiff_apply ℝ ℂ i |>.prodMk (contDiff_apply ℝ ℂ (finRotate (N + 1) i))).contDiffOn fun ζ hζ => ⟨hζ i, hζ _⟩)
  refine h1.congr fun ζ hζ => ?_
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [exN_cz]

theorem DD_bond (i : Fin (N + 1)) (b : Bool) (z : Cf N) : DD (dir b) i (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) z = ((-2 * stp i b z : ℝ) : ℂ) := by
  have h1 : exN (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) =ᶠ[𝓝 (cz z)] fun ζ => ((sB i ζ : ℝ) : ℂ) := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
    obtain ⟨w, rfl⟩ := upN_cases hζ
    rw [exN_cz]
  have h2 : DifferentiableAt ℝ (sB i) (cz z) := ((contDiffOn_sB i).contDiffAt (isOpen_upN.mem_nhds (cz_mem z))).differentiableAt (by norm_num)
  have h3 : HasFDerivAt (fun ζ => ((sB i ζ : ℝ) : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ (sB i) (cz z)) (cz z) := Complex.ofRealCLM.hasFDerivAt.comp _ h2.hasFDerivAt
  rw [DD, h1.fderiv_eq, h3.fderiv, stp, dB, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  push_cast; ring

theorem bond_smul (i : Fin (N + 1)) (g : W) (z : Cf N) : sB i (cz (g • z)) = sB i (cz z) := by
  have h : ∀ z : Cf N, sB i (cz z) = gap i z ^ 2 := fun z => sqd_coe (z i) (z (finRotate (N + 1) i))
  rw [h, h]; exact congrArg (· ^ 2) (gap_smul g i z)

/-- **An observable changes along a bond by its gradient along the step**, up to the square of the distance, whatever copies the two points are in. -/
theorem step_exp {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (i : Fin (N + 1)) {B : ℝ} (h : Inv (tg i (siteU (N := N) f i)) B) (z : Cf N),
    |tq f (z (finRotate (N + 1) i)) - tq f (z i) - ∑ b, stp i b z * (h.gr i b z).re| ≤ C * gap i z ^ 2 := by
  obtain ⟨C, hC, key, key'⟩ := pair_exp hf
  refine ⟨C, hC, fun N hN i B h z => ?_⟩
  have hi : finRotate (N + 1) i ≠ i := EinsteinLimit.rot_ne hN i
  have real : ∀ b z, h.gr i b z = (((h.gr i b z).re : ℝ) : ℂ) := fun b z => (Complex.conj_eq_iff_re.1 (h.gr_real i b z)).symm
  rcases tg_cases (j := i) hf.sub z with ⟨g, hg⟩ | h0
  · have hg' : g • z i ∈ tile := hg
    -- the product of the gradients, read in the table
    have e0 : pol i (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) (fun z => (tg i (siteU f i) z : ℂ)) z = pol i (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) (fun z => (siteU f i z : ℂ)) (g • z) := by
      rw [← pol_smul i (c2_bond i) (c2_site hf.smooth i) g z, pol, pol]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [DD_congr (tg_nearC (U := siteU f i) hg)]
      simp only [bond_smul]
    have e1 : pol i (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) (fun z => (tg i (siteU f i) z : ℂ)) z = ((-2 * ∑ b, stp i b z * (h.gr i b z).re : ℝ) : ℂ) := by
      rw [pol, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [DD_bond, Complex.conj_ofReal, show DD (dir b) i (fun z => (tg i (siteU f i) z : ℂ)) z = h.gr i b z from rfl, real]
      push_cast; simp only [Complex.ofReal_re]; ring
    obtain ⟨p, hp⟩ : ∃ p, p = g • z i := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = g • z (finRotate (N + 1) i) := ⟨_, rfl⟩
    have hy : p.im ≠ 0 := p.im_pos.ne'
    have e2 : pol i (fun z : Cf N => ((sB i (cz z) : ℝ) : ℂ)) (fun z => (siteU f i z : ℂ)) (g • z) = ((-2 * fderiv ℝ f p (lf p ((q : ℂ) - p)) : ℝ) : ℂ) := by
      have a1 := dB_lf hi (g • z)
      have a2 : (g • z) i = p := hp.symm
      have a3 : (g • z) (finRotate (N + 1) i) = q := hq.symm
      rw [a2, a3] at a1
      have a4 : stp i true (g • z) = (lf p ((q : ℂ) - p)).re / p.im := by
        rw [show stp i true (g • z) = -(1 / 2) * dB i i 1 (g • z) from rfl, a1.1]; ring
      have a5 : stp i false (g • z) = (lf p ((q : ℂ) - p)).im / p.im := by
        rw [show stp i false (g • z) = -(1 / 2) * dB i i Complex.I (g • z) from rfl, a1.2]; ring
      have a6 : ∀ v : ℂ, fderiv ℝ f p v = v.re * fderiv ℝ f p 1 + v.im * fderiv ℝ f p Complex.I := fun v => by
        have : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
        nth_rw 1 [this]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [pol, Fintype.sum_bool, DD_bond, DD_bond, DD_site hf.smooth, DD_site hf.smooth, if_pos rfl, if_pos rfl, a4, a5, a2, Complex.conj_ofReal, Complex.conj_ofReal, a6 (lf p ((q : ℂ) - p))]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      simp only [dS, dir, if_true, Bool.false_eq_true, if_false, UpperHalfPlane.coe_im]
      field_simp; ring
    have e3 : ∑ b, stp i b z * (h.gr i b z).re = fderiv ℝ f p (lf p ((q : ℂ) - p)) := by
      have := Complex.ofReal_injective (e1.symm.trans (e0.trans e2))
      linarith
    have k := key p (hp ▸ hg') q
    rw [e3, tq_of hg', ← hp, ← tq_inv f g (z (finRotate (N + 1) i)), ← hq]
    refine k.trans (le_of_eq ?_)
    rw [hp, hq, dist_smul]; rfl
  · -- the point is not in the support
    have e1 : ∀ b, h.gr i b z = 0 := fun b => by
      by_contra hne
      obtain ⟨-, g, hg, h2⟩ := gr_ne i hf h hne
      exact h2 fun v => dS_off hf (h0 g) v
    have e2 : tq f (z i) = 0 := tq_zero hf h0
    simp only [e1, Complex.zero_re, mul_zero, Finset.sum_const_zero, sub_zero, e2]
    by_cases h3 : ∃ g : W, g • z (finRotate (N + 1) i) ∈ K
    · -- the next one is: read from the next point's copy, where this one is near or far
      obtain ⟨g, hg⟩ := h3
      by_cases h4 : g • z i ∈ tile
      · have k := key _ h4 (g • z (finRotate (N + 1) i))
        have z2 : fderiv ℝ f ((g • z i : ℍ) : ℂ) = 0 := by
          have hd := fun v => dS_off hf (h0 g) v
          refine ContinuousLinearMap.ext fun v => ?_
          have := hd v
          rw [dS] at this
          exact (mul_eq_zero.1 this).resolve_left (g • z i).im_pos.ne'
        rw [hf.off _ (h0 g), z2, tq_inv] at k
        simp only [sub_zero, ContinuousLinearMap.zero_apply, dist_smul] at k
        exact k
      · have k := key' _ h4 _ hg
        rwa [tq_inv, dist_smul] at k
    · push Not at h3
      rw [tq_zero hf h3, abs_zero]; positivity

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.step_exp
