import Vendor.Whole.Dec30.EinsteinLimit.VacDefs

/-!
# The step to the next point, and the sum of the steps against a field

Finitely many points of the half plane and a path of class `C²`; nothing quantum.

* **`lf_len`**: `lf z (w − z)`, the tangent vector at `z` that points to `w`, has the length `d(z, w)` in the metric of the half plane: its Euclidean length is `Im z · d(z, w)`. For all `z`, `w`.
* **`dB_lf`**: the derivatives of the bond `d(z_j, z_{j+1})²` in its first point are `−2` times the components of that step.
* `weights_near`: `∑_l c_l ⟨k(z_l), step_l⟩` with `k = α + β z` is `∫ g ⟨k(u), u'⟩ dθ` up to `nearC (ρ + 1/(n + 1)) (1 + dens₀ V)`, for all points within `ρ` of the path `u` and all weights `c_l` near the values `g(θ_l)` of a bounded Lipschitz function. The steps are not near those of the path: the difference is summed
  by parts round the circle. (`near_sum` of `OnlyFlux.lean` is the case where `c_l` is the difference quotient of a test function and `g` its derivative.)
* **`steps_near`**: the same with `c_l = g(θ_l)`, one constant for all times, all numbers of points, all positions and all `g`, linear in the bound of `g` and of its slope.

Used by name: `grad_lf` (`ClassicalForce.lean`), `gx`, `gy` (`RootIILimit/ConeClassic.lean`), `eikonal` (`RootIILimit/ConeGrad.lean`), `dB`, `fderiv_sB` (`RootIILimit/ConeBond.lean`), `cur_eq`, `covF_lip`, `norm_covF_le`, `lf_sub_le`, `norm_sq_step_le`, `sum_le_dens`, `per_next`, `parts_le`, `riemann_le`,
`Path.exists_bounds` (`OnlyFluxBond.lean`), `near_term`, `near_arith`, `covB`, `covL`, `covG`, `nearC` (`OnlyFlux.lean`), `hasDerivAt_dθ`, `contDiffAt_dθ` (`ClassicalTaylor.lean`), `im_tileC`, `isOpen_tileC`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff ComplexConjugate

/-! ## 1. The step to the next point -/

theorem gx_lf (z w : ℍ) : gx z w * z.im = -2 * (lf z ((w : ℂ) - z)).re := by
  have h := congrArg Complex.re (grad_lf z w)
  simpa using h

theorem gy_lf (z w : ℍ) : gy z w * z.im = -2 * (lf z ((w : ℂ) - z)).im := by
  have h := congrArg Complex.im (grad_lf z w)
  simpa using h

/-- **The tangent vector at `z` that points to `w` has the length of the distance.** -/
theorem lf_len (z w : ℍ) : ‖lf z ((w : ℂ) - z)‖ = z.im * dist z w := by
  have h1 : gx z w ^ 2 + gy z w ^ 2 = (2 * dist z w) ^ 2 := eikonal z w
  have h2 := gx_lf z w
  have h3 := gy_lf z w
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg z.im_pos.le dist_nonneg)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination (-(gx z w * z.im - 2 * (lf z ((w : ℂ) - z)).re) / 4) * h2 + (-(gy z w * z.im - 2 * (lf z ((w : ℂ) - z)).im) / 4) * h3 + z.im ^ 2 / 4 * h1

/-- **The derivatives of a bond in its first point** are `−2` times the components of the step to the next point, in the frame `y ∂_x`, `y ∂_y`. -/
theorem dB_lf {N : ℕ} {j : Fin N} (hj : finRotate N j ≠ j) (z : Fin N → ℍ) : dB j j 1 z = -2 * (lf (z j) ((z (finRotate N j) : ℂ) - z j)).re / (z j).im ∧ dB j j Complex.I z = -2 * (lf (z j) ((z (finRotate N j) : ℂ) - z j)).im / (z j).im := by
  have hz : (z j).im ≠ 0 := (z j).im_pos.ne'
  have e : ∀ v : ℂ, dB j j v z = (z j).im * fderiv ℝ sqd ((z j : ℂ), (z (finRotate N j) : ℂ)) (v, 0) := fun v => by
    rw [dB, fderiv_sB, Pi.single_eq_same, Pi.single_eq_of_ne hj]
  rw [e, e, eq_div_iff hz, eq_div_iff hz]
  exact ⟨gx_lf (z j) (z (finRotate N j)), gy_lf (z j) (z (finRotate N j))⟩

/-! ## 2. The sum of the steps, for general weights -/

section weights

variable {L α β R M K₁ K₂ ρ : ℝ} {g : ℝ → ℝ} {u u' : ℝ → ℂ} {n : ℕ} {z : Fin (n + 1) → ℍ}

/-- The field along the path as a covector, times a function on the circle. -/
def covQ (α β : ℝ) (g : ℝ → ℝ) (u : ℝ → ℂ) (θ : ℝ) : ℂ := (g θ : ℂ) * covF α β (u θ)

theorem covQ_lip (hK₁ : ∀ x, |g x| ≤ K₁) (hK₂ : ∀ x y, |g x - g y| ≤ K₂ * |x - y|) (hu : ∀ x, HasDerivAt u (u' x) x) (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R)
    (hM : ∀ x, ‖u' x‖ ≤ M) (x y : ℝ) : ‖covQ α β g u x - covQ α β g u y‖ ≤ covG α β R M K₁ K₂ * |x - y| := by
  have k1 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have kL := covL_nonneg (α := α) (β := β) ((norm_nonneg _).trans (hR 0))
  have a1 : ‖u x - u y‖ ≤ M * |x - y| := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (fun x _ => (hu x).hasDerivWithinAt) (fun x _ => hM x) (mem_univ y) (mem_univ x)
  have a2 : ‖covF α β (u x) - covF α β (u y)‖ ≤ covL α β R * (M * |x - y|) := (covF_lip (hi x) (hi y) (hR y)).trans (mul_le_mul_of_nonneg_left a1 kL)
  have a3 := hK₂ x y
  have a4 : ‖covF α β (u x)‖ ≤ covB α β R := norm_covF_le (hi x) (hR x)
  have e : covQ α β g u x - covQ α β g u y = ((g x - g y : ℝ) : ℂ) * covF α β (u x) + (g y : ℂ) * (covF α β (u x) - covF α β (u y)) := by
    rw [covQ, covQ]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have b1 := mul_le_mul a3 a4 (norm_nonneg _) ((abs_nonneg _).trans a3)
  have b2 := mul_le_mul (hK₁ y) a2 (norm_nonneg _) k1
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  rw [covG]; ring

theorem int_covQ (hc : Continuous u') (hG : Continuous (covQ α β g u)) : ∫ θ in (0 : ℝ)..L, g θ * cur α β (u θ) (u' θ) = (∫ θ in (0 : ℝ)..L, covQ α β g u θ * u' θ).re := by
  have a := Complex.reCLM.intervalIntegral_comp_comm (f := fun θ => covQ α β g u θ * u' θ) (μ := volume) ((hG.mul hc).intervalIntegrable 0 L)
  rw [← Complex.reCLM_apply, ← a]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show _ = (covQ α β g u θ * u' θ).re
  rw [cur_eq, covQ, mul_assoc, Complex.re_ofReal_mul]

theorem sum_cur_re (c : Fin (n + 1) → ℝ) : ∑ l, c l * cur α β (z l) (lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) =
    (∑ l, (c l : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l))).re := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Complex.re_ofReal_mul, ← cur_eq]

/-- The force of the neighbour replaced by the step, and the field at the points by the field along the path. -/
theorem steps_freeze {a : ℝ} {c : Fin (n + 1) → ℝ} (hc₁ : ∀ l, |c l| ≤ K₁) (hc₂ : ∀ l : Fin (n + 1), |c l - g ((l : ℕ) * a)| ≤ K₂ * a) (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R)
    (hz : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u ((j : ℕ) * a)‖ ≤ ρ) (hzi : ∀ j, 1 / 2 ≤ (z j : ℂ).im) (hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R) :
    ‖∑ l : Fin (n + 1), ((c l : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) - covQ α β g u ((l : ℕ) * a) * ((z (finRotate (n + 1) l) : ℂ) - z l))‖ ≤
      K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) * ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 +
        (K₁ * (covL α β R * ρ) + K₂ * a * covB α β R) * ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ := by
  have kL := covL_nonneg (α := α) (β := β) ((norm_nonneg _).trans (hR 0))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  exact near_term (hc₁ l) (hc₂ l) (norm_covF_le (hzi l) (hzR l)) (norm_covF_le (hi _) (hR _)) ((covF_lip (hzi l) (hi _) (hR _)).trans (mul_le_mul_of_nonneg_left (hz l) kL))
    (lf_sub_le (hzi l) (hzi _) ((norm_sub_le _ _).trans (by linarith [hzR l, hzR (finRotate (n + 1) l)])))

/-- What is left after `steps_freeze`: by parts round the circle, and the integral. -/
theorem steps_parts (hL : 0 < L) (hK₁ : ∀ x, |g x| ≤ K₁) (hK₂ : ∀ x y, |g x - g y| ≤ K₂ * |x - y|) (hgp : Function.Periodic g L) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hp : Function.Periodic u L)
    (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R) (hM : ∀ x, ‖u' x‖ ≤ M) (hkG : 0 ≤ covG α β R M K₁ K₂) (hz : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u ((j : ℕ) * (L / ((n : ℝ) + 1)))‖ ≤ ρ) :
    ‖∑ l : Fin (n + 1), covQ α β g u ((l : ℕ) * (L / ((n : ℝ) + 1))) * ((z (finRotate (n + 1) l) : ℂ) - z l) - ∫ θ in (0 : ℝ)..L, covQ α β g u θ * u' θ‖ ≤
      L * covG α β R M K₁ K₂ * ρ + L * covG α β R M K₁ K₂ * M * (L / ((n : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have Gl := covQ_lip (α := α) (β := β) hK₁ hK₂ hu hi hR hM
  have hGp : Function.Periodic (covQ α β g u) L := fun x => by rw [covQ, covQ, hp x, hgp x]
  have rs := riemann_le hL hkG Gl hu hc hM n
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hna : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have nx : ∀ l : Fin (n + 1), u ((finRotate (n + 1) l : ℕ) * a) = u ((l : ℕ) * a + a) := fun l => by rw [ha]; exact per_next hp l
  have ng : ∀ l : Fin (n + 1), covQ α β g u ((finRotate (n + 1) l : ℕ) * a) = covQ α β g u ((l : ℕ) * a + a) := fun l => by rw [ha]; exact per_next hGp l
  rw [← ha] at rs hz ⊢
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ θ in (0 : ℝ)..L, covQ α β g u θ * u' θ := ⟨_, rfl⟩
  rw [← hI] at rs ⊢
  have ps := parts_le (n := n) (fun l => covQ α β g u ((l : ℕ) * a)) (fun l => (z l : ℂ) - u ((l : ℕ) * a)) (K := covG α β R M K₁ K₂ * a) (fun l => by
    rw [ng l]
    refine (Gl _ _).trans (le_of_eq ?_)
    rw [show ((l : ℕ) : ℝ) * a - ((l : ℕ) * a + a) = -a by ring, abs_neg, abs_of_pos ha0]) hz
  have split : ∑ l : Fin (n + 1), covQ α β g u ((l : ℕ) * a) * ((z (finRotate (n + 1) l) : ℂ) - z l) - I =
      ∑ l : Fin (n + 1), covQ α β g u ((l : ℕ) * a) * (((z (finRotate (n + 1) l) : ℂ) - u ((finRotate (n + 1) l : ℕ) * a)) - ((z l : ℂ) - u ((l : ℕ) * a))) +
      (∑ l : Fin (n + 1), covQ α β g u ((l : ℕ) * a) * (u ((l : ℕ) * a + a) - u ((l : ℕ) * a)) - I) := by
    rw [← add_sub_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [nx l]
    ring
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add (ps.trans (le_of_eq ?_)) rs)
  linear_combination (covG α β R M K₁ K₂ * ρ) * hna

/-- **The sum of the steps against a field, for all weights near a bounded Lipschitz function on the circle.** -/
theorem weights_near (hL : 0 < L) (hK₁ : ∀ x, |g x| ≤ K₁) (hK₂ : ∀ x y, |g x - g y| ≤ K₂ * |x - y|) (hgp : Function.Periodic g L) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hp : Function.Periodic u L)
    (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R) (hM : ∀ x, ‖u' x‖ ≤ M) {c : Fin (n + 1) → ℝ} (hc₁ : ∀ l, |c l| ≤ K₁) (hc₂ : ∀ l : Fin (n + 1), |c l - g ((l : ℕ) * (L / ((n : ℝ) + 1)))| ≤ K₂ * (L / ((n : ℝ) + 1)))
    (hz : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u ((j : ℕ) * (L / ((n : ℝ) + 1)))‖ ≤ ρ) (hzi : ∀ j, 1 / 2 ≤ (z j : ℂ).im) (hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R) :
    |∑ l, c l * cur α β (z l) (lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) - ∫ θ in (0 : ℝ)..L, g θ * cur α β (u θ) (u' θ)| ≤ nearC L α β R M K₁ K₂ * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k1 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have k2 : 0 ≤ K₂ := by have := (abs_nonneg _).trans (hK₂ 1 0); rwa [sub_zero, abs_one, mul_one] at this
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz 0)
  have kB := covB_nonneg (α := α) (β := β) hR0
  have kL := covL_nonneg (α := α) (β := β) hR0
  have kG := covG_nonneg (α := α) (β := β) hR0 hM0 k1 k2
  have hGc : Continuous (covQ α β g u) := (LipschitzWith.of_dist_le_mul (K := ⟨_, kG⟩) fun x y => by rw [dist_eq_norm, Real.dist_eq]; exact covQ_lip hK₁ hK₂ hu hi hR hM x y).continuous
  have ps := steps_parts hL hK₁ hK₂ hgp hu hc hp hi hR hM kG hz
  have ts := steps_freeze (α := α) (β := β) (g := g) hc₁ hc₂ hi hR hz hzi hzR
  rw [sum_cur_re, int_covQ hc hGc, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have s2 : ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 ≤ 2 * R ^ 2 * coupling z := by
    rw [coupling, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => norm_sq_step_le (hzR l) (hzR _)
  have s1 := sum_le_dens hL n fun l => ‖(z (finRotate (n + 1) l) : ℂ) - z l‖
  rw [Finset.sum_sub_distrib] at ts
  have tri := (norm_sub_le_norm_sub_add_norm_sub (∑ l, (c l : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l))) (∑ l : Fin (n + 1), covQ α β g u ((l : ℕ) * (L / ((n : ℝ) + 1))) * ((z (finRotate (n + 1) l) : ℂ) - z l))
    (∫ θ in (0 : ℝ)..L, covQ α β g u θ * u' θ)).trans (add_le_add ts ps)
  refine tri.trans ?_
  obtain ⟨S1, hS1⟩ : ∃ S, S = ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S, S = ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hd := dens₀_nonneg hL n
  have hv0 : 0 ≤ v := by rw [hv]; exact mul_nonneg hd (ManyPoints.coupling_nonneg _ z)
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have has : L / ((n : ℝ) + 1) = L * s := by rw [hs]; ring
  have hV : coupling z = 2 * L * s * v := by rw [hv, hs, dens₀]; field_simp
  have s1 : S1 ≤ L / 2 + dens₀ L n * S2 := by rw [hS1, hS2]; exact s1
  rw [← hS2] at s2
  have s1' : S1 ≤ L / 2 + 2 * R ^ 2 * v := s1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left s2 hd).trans (le_of_eq (by rw [hv]; ring))))
  rw [hV] at s2
  rw [← hS1, ← hS2, ← hv, ← hs, has]
  have t1 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) by positivity)
  have t2 := mul_le_mul_of_nonneg_left s1' (show 0 ≤ K₁ * (covL α β R * ρ) + K₂ * (L * s) * covB α β R by positivity)
  refine (add_le_add (add_le_add t1 t2) le_rfl).trans ?_
  have fin := near_arith (c1 := K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) * (2 * R ^ 2 * (2 * L))) (c2 := K₁ * covL α β R) (c3 := K₂ * L * covB α β R) (c4 := L / 2) (c5 := 2 * R ^ 2)
    (c6 := L * covG α β R M K₁ K₂ * M * L) (c7 := L * covG α β R M K₁ K₂) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hρ hs0 hv0
  refine le_trans (le_of_eq ?_) fin
  ring

theorem nearC_smul (G : ℝ) : nearC L α β R M G G = nearC L α β R M 1 1 * G := by
  unfold nearC covG; ring

end weights

/-! ## 3. The path -/

/-- The slice of a path at one time. -/
theorem Path.slice {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {t : ℝ} (ht : t ∈ Icc σ τ) : (∀ x, HasDerivAt (fun x => w (t, x)) (dθ w (t, x)) x) ∧ Continuous fun x => dθ w (t, x) := by
  refine ⟨fun x => ?_, continuous_iff_continuousAt.2 fun x => (contDiffAt_dθ (m := 1) (hw.smooth (t, x) ht) (by norm_num)).continuousAt.comp (f := fun x : ℝ => (t, x)) (by fun_prop)⟩
  have a := hasDerivAt_dθ (Z := w) (t := t) (θ := 0) (s := x) ((hw.smooth (t, 0 + x) ht).of_le (by norm_num))
  simpa only [zero_add] using a

set_option linter.unusedVariables false in
/-- **The sum of the steps against a field tends to the slope of the path**, for all weights with one bound and one Lipschitz constant. -/
theorem steps_near {L σ τ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (α β : ℝ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ (g : ℝ → ℝ) (G : ℝ), (∀ x, |g x| ≤ G) → (∀ x y, |g x - g y| ≤ G * |x - y|) → Function.Periodic g L →
    ∀ t ∈ Icc σ τ, ∀ (n : ℕ) (z : Fin (n + 1) → ℍ) (ρ : ℝ), 1 ≤ n → ρ ≤ ρ₀ → (∀ j, ‖(z j : ℂ) - smp' L n w t j‖ ≤ ρ) →
      |∑ j : Fin (n + 1), g (j * (L / ((n : ℝ) + 1))) * cur α β (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) - ∫ θ in (0 : ℝ)..L, g θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤
        C * G * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  obtain ⟨R, M, _, hR0, hM0, _, hb⟩ := hw.exists_bounds hL isOpen_tileC hw.inside
  refine ⟨nearC L α β (R + 1) M 1 1, 1 / 4, nearC_nonneg hL (by linarith) hM0 zero_le_one zero_le_one, by norm_num, fun g G hg hgl hgp t ht n z ρ _ hρ hz => ?_⟩
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0)
  have hz : ∀ j : Fin (n + 1), ‖(z j : ℂ) - w (t, (j : ℕ) * (L / ((n : ℝ) + 1)))‖ ≤ ρ := hz
  obtain ⟨hu, hc⟩ := hw.slice ht
  have hi : ∀ x, 3 / 4 ≤ (w (t, x)).im := fun x => im_tileC (hw.inside t ht x)
  have hzi : ∀ j, 1 / 2 ≤ (z j : ℂ).im := fun j => by
    have a := (Complex.abs_im_le_norm _).trans (hz j)
    rw [Complex.sub_im] at a
    linarith [hi ((j : ℕ) * (L / ((n : ℝ) + 1))), (abs_le.1 a).1]
  have hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R + 1 := fun j => by
    have a := norm_add_le ((z j : ℂ) - w (t, (j : ℕ) * (L / ((n : ℝ) + 1)))) (w (t, (j : ℕ) * (L / ((n : ℝ) + 1))))
    rw [sub_add_cancel] at a
    linarith [hz j, (hb t ht ((j : ℕ) * (L / ((n : ℝ) + 1)))).1]
  rw [← nearC_smul]
  exact weights_near (c := fun j : Fin (n + 1) => g ((j : ℕ) * (L / ((n : ℝ) + 1)))) hL hg hgl hgp hu hc (hw.periodic t ht) (fun x => by linarith [hi x]) (fun x => (hb t ht x).1.trans (by linarith)) (fun x => (hb t ht x).2.1) (fun _ => hg _)
    (fun l => by rw [sub_self, abs_zero]; positivity) hz hzi hzR

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.lf_len
#print axioms RH.GravityLaw.EinsteinLimit.dB_lf
#print axioms RH.GravityLaw.EinsteinLimit.weights_near
#print axioms RH.GravityLaw.EinsteinLimit.steps_near
