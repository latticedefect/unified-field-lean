import Vendor.Whole.Dec31.UnfoldedOnly.Near
import Vendor.Whole.Dec30.EinsteinLimit.OnlyFluxBond

/-!
# The position of a point near the path, as three site functions

Seventeenth file of the second half of Root II on the unfolded lattice. `Re(k(w)‾ (z − w))/(Im w)²`, cut off, is the combination `∑ ck k w · fk χ k z` of three site functions, with coefficients that depend on the path only.

* `ck_rel`: it vanishes at `z = w`. `ck_grad`: its gradient is the field `k`, up to the distance from `w` (`cov_near`), and it is bounded everywhere (`cov_all`).
* `ck_time`: its derivative along the path, at `z` near `w`, is `−⟨k(w), w_t⟩` up to the distance from `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit (cur CutF im_tileC coe_mem_tileC)

open scoped Topology ComplexConjugate Real ContDiff

/-- The three functions `Re z`, `Im z`, `1`. -/
def gk (k : Fin 3) (z : ℂ) : ℝ := ![z.re, z.im, 1] k

/-- They, times the square of the cut-off. -/
def fk (χ : ℂ → ℝ) (k : Fin 3) (z : ℂ) : ℝ := χ z ^ 2 * gk k z

/-- The coefficients, functions of the point of the path. -/
def ck (α β : ℝ) (k : Fin 3) (w : ℂ) : ℝ := ![(α + β * w.re) / w.im ^ 2, β * w.im / w.im ^ 2, -((α + β * w.re) * w.re + β * w.im * w.im) / w.im ^ 2] k

theorem gk_smooth (k : Fin 3) : ContDiff ℝ ∞ (gk k) := by
  fin_cases k
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff
  · exact contDiff_const

theorem siteF_fk {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) (k : Fin 3) : SiteF (fk χ k) K :=
  ⟨(hχ.smooth.pow 2).mul (gk_smooth k), hχ.cpt, hχ.sub, fun z hz => by rw [fk, hχ.off z hz]; ring⟩

/-- **It vanishes on the path.** -/
theorem ck_rel (α β : ℝ) {w : ℂ} (hw : w.im ≠ 0) : ∑ k, ck α β k w * gk k w = 0 := by
  simp only [Fin.sum_univ_three, ck, gk]
  simp
  field_simp
  ring

/-- It is linear in the other point. -/
theorem ck_lin (c : Fin 3 → ℝ) (z w : ℂ) : ∑ k, c k * gk k z = ∑ k, c k * gk k w + (c 0 * (z - w).re + c 1 * (z - w).im) := by
  simp only [Fin.sum_univ_three, gk]
  simp
  ring

theorem cur_ck (α β : ℝ) {w : ℂ} (hw : w.im ≠ 0) (v : ℂ) : cur α β w v = ck α β 0 w * v.re + ck α β 1 w * v.im := by
  rw [cur, ck, ck]
  simp
  field_simp

theorem ck_smoothOn (α β : ℝ) (k : Fin 3) : ContDiffOn ℝ 1 (ck α β k) {w : ℂ | w.im ≠ 0} := by
  have hre : ContDiff ℝ 1 fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 fun w : ℂ => w.im := Complex.imCLM.contDiff
  have h2 : ∀ w ∈ {w : ℂ | w.im ≠ 0}, w.im ^ 2 ≠ 0 := fun w hw => pow_ne_zero 2 hw
  fin_cases k
  · exact (contDiff_const.add (contDiff_const.mul hre)).contDiffOn.div (him.pow 2).contDiffOn h2
  · exact (contDiff_const.mul him).contDiffOn.div (him.pow 2).contDiffOn h2
  · exact ((((contDiff_const.add (contDiff_const.mul hre)).mul hre).add ((contDiff_const.mul him).mul him)).neg).contDiffOn.div (him.pow 2).contDiffOn h2

/-- **The coefficients along the path**: their derivative in the time, and the derivative of the position. -/
theorem ck_time (α β : ℝ) {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) (hi : (u t).im ≠ 0) :
    (∀ k, HasDerivAt (fun s => ck α β k (u s)) (fderiv ℝ (ck α β k) (u t) u') t) ∧ ∑ k, fderiv ℝ (ck α β k) (u t) u' * gk k (u t) = -cur α β (u t) u' := by
  have ho : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have h1 : ∀ k, HasDerivAt (fun s => ck α β k (u s)) (fderiv ℝ (ck α β k) (u t) u') t := fun k =>
    (((ck_smoothOn α β k).contDiffAt (ho.mem_nhds hi)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hu
  refine ⟨h1, ?_⟩
  have h2 : ∀ k, HasDerivAt (fun s => gk k (u s)) (![u'.re, u'.im, 0] k) t := fun k => by
    fin_cases k
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
    · exact hasDerivAt_const t (1 : ℝ)
  have h3 : HasDerivAt (fun s => ∑ k, ck α β k (u s) * gk k (u s)) (∑ k, (fderiv ℝ (ck α β k) (u t) u' * gk k (u t) + ck α β k (u t) * ![u'.re, u'.im, 0] k)) t := HasDerivAt.fun_sum fun k _ => (h1 k).mul (h2 k)
  have h4 : (fun s => ∑ k, ck α β k (u s) * gk k (u s)) =ᶠ[𝓝 t] fun _ => 0 := (hu.continuousAt.eventually_mem (ho.mem_nhds hi)).mono fun s hs => ck_rel α β hs
  have h5 := h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h4)
  rw [Finset.sum_add_distrib] at h5
  rw [cur_ck α β hi, eq_neg_iff_add_eq_zero, ← h5]
  congr 1
  simp [Fin.sum_univ_three]

/-- The derivative of the three functions. -/
theorem dS_gk {χ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (h1 : ∀ z ∈ U, χ z = 1) {z : ℂ} (hz : z ∈ U) (k : Fin 3) (v : ℂ) : dS (fk χ k) v z = z.im * ![v.re, v.im, 0] k := by
  have e : fk χ k =ᶠ[𝓝 z] gk k := by
    filter_upwards [hU.mem_nhds hz] with x hx
    rw [fk, h1 x hx]; ring
  rw [dS, e.fderiv_eq]
  congr 1
  fin_cases k
  · show fderiv ℝ (fun z : ℂ => Complex.reCLM z) z v = v.re; rw [ContinuousLinearMap.fderiv]; rfl
  · show fderiv ℝ (fun z : ℂ => Complex.imCLM z) z v = v.im; rw [ContinuousLinearMap.fderiv]; rfl
  · show fderiv ℝ (fun _ : ℂ => (1 : ℝ)) z v = 0; simp

/-- **Near the path the gradient of the position is the field.** -/
theorem cov_near {χ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (h1 : ∀ z ∈ U, χ z = 1) {α β R ρ : ℝ} (hR : 1 ≤ R) {z w : ℂ} (hz : z ∈ U) (hzi : 1 / 2 ≤ z.im) (hwi : 1 / 2 ≤ w.im) (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) (hzw : ‖z - w‖ ≤ ρ) (b : Bool) :
    |∑ k, ck α β k w * dS (fk χ k) (dir b) z - kv χ α β (dir b) z| ≤ 8 * (|β| * R ^ 2 + 2 * (|α| + |β| * R) * R) * ρ := by
  have hzR' : z.im ≤ R := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hzR
  have hwR' : w.im ≤ R := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans hwR
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hzw
  have hR0 : 0 ≤ R := by linarith
  -- the two numbers
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (conj ((α : ℂ) + β * w) * dir b).re := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (conj ((α : ℂ) + β * z) * dir b).re := ⟨_, rfl⟩
  have e1 : ∑ k, ck α β k w * dS (fk χ k) (dir b) z = z.im * a / w.im ^ 2 := by
    simp only [dS_gk hU h1 hz, Fin.sum_univ_three, ha]
    cases b <;> simp [ck, dir] <;> ring
  have e2 : kv χ α β (dir b) z = c / z.im := by rw [kv, h1 z hz, hc]; ring
  have nd : ‖dir b‖ = 1 := by cases b <;> simp [dir]
  have b1 : |a - c| ≤ |β| * ρ := by
    rw [ha, hc, ← Complex.sub_re, ← sub_mul, ← map_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, nd, mul_one, Complex.norm_conj, show (α : ℂ) + β * w - (α + β * z) = (β : ℂ) * (w - z) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hzw (abs_nonneg _)
  have b2 : |c| ≤ |α| + |β| * R := by
    rw [hc]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, nd, mul_one, Complex.norm_conj]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have b3 : |z.im - w.im| ≤ ρ := by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hzw
  have pz : 0 < z.im := by linarith
  have pw : 0 < w.im := by linarith
  have e3 : z.im * a / w.im ^ 2 - c / z.im = (z.im ^ 2 * (a - c) + c * ((z.im - w.im) * (z.im + w.im))) / (w.im ^ 2 * z.im) := by field_simp; ring
  rw [e1, e2, e3, abs_div, abs_of_pos (by positivity : 0 < w.im ^ 2 * z.im), div_le_iff₀ (by positivity)]
  have b4 : |z.im ^ 2 * (a - c) + c * ((z.im - w.im) * (z.im + w.im))| ≤ R ^ 2 * (|β| * ρ) + (|α| + |β| * R) * (ρ * (2 * R)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ pz.le hzR' 2) b1 (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < z.im + w.im)]
      exact mul_le_mul b2 (mul_le_mul b3 (by linarith) (by linarith) hρ) (by positivity) (by positivity)
  have b5 : 1 / 8 ≤ w.im ^ 2 * z.im := by nlinarith [mul_le_mul hwi hwi (by norm_num) pw.le]
  have q : 0 ≤ (|β| * R ^ 2 + 2 * (|α| + |β| * R) * R) * ρ := by positivity
  nlinarith

/-- **The gradient of the position is bounded everywhere.** -/
theorem cov_all {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) (α β R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, 1 / 2 ≤ w.im → ‖w‖ ≤ R → ∀ (b : Bool) (z : ℍ), |∑ k, ck α β k w * dS (fk χ k) (dir b) z - kv χ α β (dir b) z| ≤ A := by
  have hcpt : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | 1 / 2 ≤ w.im}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hcc : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, 1 / 2 ≤ w.im → ‖w‖ ≤ R → |ck α β k w| ≤ A := fun k => by
    obtain ⟨A, hA⟩ := hcpt.exists_bound_of_continuousOn ((ck_smoothOn α β k).continuousOn.mono fun w hw => by
      have : 1 / 2 ≤ w.im := hw.2
      exact (by linarith : 0 < w.im).ne')
    exact ⟨max A 0, le_max_right _ _, fun w h1 h2 => (hA w ⟨by simpa using h2, h1⟩).trans (le_max_left _ _)⟩
  choose A hA0 hA using hcc
  have hbb : ∀ k b, ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℍ, |dS (fk χ k) (dir b) z| ≤ D := fun k b => ((siteF_fk hχ k).deriv (dir b)).exists_bound
  choose D hD0 hD using hbb
  have hkv : ∀ b, ∃ E : ℝ, 0 ≤ E ∧ ∀ z : ℍ, |kv χ α β (dir b) z| ≤ E := fun b => by
    have hc : ContinuousOn (fun z : ℍ => kv χ α β (dir b) z) K := by
      have h1 := UpperHalfPlane.continuous_coe
      have h2 := UpperHalfPlane.continuous_im
      have h3 := hχ.smooth.continuous
      unfold kv
      refine ((h3.comp h1).pow 2).continuousOn.mul (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) h2.continuousOn fun z _ => z.im_pos.ne')
    obtain ⟨E, hE⟩ := hχ.cpt.exists_bound_of_continuousOn hc
    refine ⟨max E 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact (hE z hz).trans (le_max_left _ _)
    · rw [kv, hχ.off z hz]; simp
  choose E hE0 hE using hkv
  refine ⟨∑ b, ((∑ k, A k * D k b) + E b), Finset.sum_nonneg fun b _ => add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hA0 k) (hD0 k b)) (hE0 b), fun w h1 h2 b z => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => (∑ k, A k * D k b) + E b) (fun b _ => add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hA0 k) (hD0 k b)) (hE0 b)) (Finset.mem_univ b))
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (hE b z))
  rw [abs_mul]; exact mul_le_mul (hA k w h1 h2) (hD k b z) (abs_nonneg _) (hA0 k)

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.ck_time
#print axioms RH.GravityLaw.UnfoldedOnly.cov_near
#print axioms RH.GravityLaw.UnfoldedOnly.cov_all
