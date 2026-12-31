import Vendor.Whole.Dec30.EinsteinLimit.OnlyStep

/-!
# The mean of a function of the positions along a slow curve

* `Slow.mean_deriv`: the mean of a function of one point is differentiable along a slow curve.
* **`mean_close`**: a function that is within `K ρ` of a constant near the path, and within `K` of it everywhere, has a mean within `L K (ρ + f)` of the constant, `f` the part of the state far from the path.
* `uF χ α β w z = χ(z) Re(k̄(w) (z − w))/(Im w)²`: the function of a point whose velocity is the current. `uF'` is its derivative when `w` moves. Both are sums of three fixed functions of `z` with coefficients that depend on `w` (`uF_sum`, `uF'_sum`), so only the coefficients depend on the time (`c3_deriv`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## Step 5: functions of one point along a slow curve -/

/-- The multiplication by a function of the point `j`. -/
def bcj (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin N) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ((f (z j) : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hf.comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j)))) (hc.exists_bound_of_continuous hf).choose fun z => by
    rw [Complex.norm_real]; exact (hc.exists_bound_of_continuous hf).choose_spec _

theorem bcj_apply (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin N) (z : Fin N → ℍ) : bcj f hf hc j z = ((f (z j) : ℝ) : ℂ) := rfl

theorem bcj_ae (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin N) (F : Core N) : (mulOp (bcj f hf hc j) (cv none F) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((f (z j) : ℝ) : ℂ) * F.1 (cz z) := by
  filter_upwards [mulOp_ae (bcj f hf hc j) (cv none F), cv_ae none F] with z a b
  rw [a, b, bcj_apply]; rfl

theorem continuous_at_pt {f : ℂ → ℝ} (hf : Continuous f) (j : Fin N) : Continuous fun z : Fin N → ℍ => f (z j) := hf.comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j))

theorem int_fF {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin N) (F : Core N) : Integrable (fun z => f (z j) * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  refine ((int_F F).const_mul C).mono' ((continuous_at_pt hf j).aestronglyMeasurable.mul (int_F F).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ‖F.1 (cz z)‖ ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

theorem inner_bcj (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin N) (F : Core N) : ⟪cv none F, mulOp (bcj f hf hc j) (cv none F)⟫_ℂ = ((∫ z, f (z j) * ‖F.1 (cz z)‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [bcj_ae f hf hc j F, cv_ae none F] with z a b
  rw [a, b, RCLike.inner_apply]
  show ((f (z j) : ℝ) : ℂ) * F.1 (cz z) * conj (F.1 (cz z)) = _
  rw [mul_assoc, Complex.mul_conj']
  push_cast; ring

section curve

variable {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)}

/-- The mean of a function of one point along a slow curve. -/
theorem Slow.mean_deriv (hS : Slow T L ħ n σ τ V y k μ s η E F F') (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (j : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc σ τ) :
    HasDerivWithinAt (fun s => ∫ z, f (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1)) (2 * (⟪cv none (F' t), mulOp (bcj f hf hc j) (cv none (F t))⟫_ℂ).re) (Icc σ τ) t := by
  have h1 := (hS.deriv (cv none)).1 t ht
  have h2 : HasDerivWithinAt (fun s => mulOp (bcj f hf hc j) (cv none (F s))) (mulOp (bcj f hf hc j) (cv none (F' t))) (Icc σ τ) t := ((mulOp (bcj f hf hc j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h1.inner ℂ h2)
  refine (h3.congr (fun s _ => ?_) ?_).congr_deriv ?_
  · show _ = (⟪cv none (F s), mulOp (bcj f hf hc j) (cv none (F s))⟫_ℂ).re
    rw [inner_bcj f hf hc j, Complex.ofReal_re]
  · show _ = (⟪cv none (F t), mulOp (bcj f hf hc j) (cv none (F t))⟫_ℂ).re
    rw [inner_bcj f hf hc j, Complex.ofReal_re]
  · show (⟪cv none (F t), mulOp (bcj f hf hc j) (cv none (F' t))⟫_ℂ + ⟪cv none (F' t), mulOp (bcj f hf hc j) (cv none (F t))⟫_ℂ).re = _
    rw [← mulOp_symm (fun z => by rw [bcj_apply, Complex.conj_ofReal]), ← inner_conj_symm, Complex.add_re, Complex.conj_re]; ring

end curve

/-- **A mean that is close to a constant near the path**: `Φ j` is within `K (ρ + 1_far)` of `c j`. -/
theorem mean_close {L : ℝ} (hL : 0 < L) {n : ℕ} {F : Core (n + 1)} {Φ : Fin (n + 1) → ℂ → ℝ} (hΦ : ∀ j, Continuous (Φ j)) (hΦc : ∀ j, HasCompactSupport (Φ j)) {c : Fin (n + 1) → ℝ} {K ρ f : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {A : Set (Fin (n + 1) → ℍ)} (hA : MeasurableSet A)
    (h1 : ∀ z ∉ A, ∀ j, |Φ j (z j) - c j| ≤ K * ρ) (h2 : ∀ z : Fin (n + 1) → ℍ, ∀ j, |Φ j (z j) - c j| ≤ K) (hF : ‖cv none F‖ ≤ 1) (hf : ‖indV hA (cv none F)‖ ^ 2 ≤ f) :
    |∑ j, L / ((n : ℝ) + 1) * ∫ z, Φ j (z j) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - (∑ j, L / ((n : ℝ) + 1) * c j) * ‖cv none F‖ ^ 2| ≤ L * K * (ρ + f) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have one : ∀ j, |∫ z, Φ j (z j) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - c j * ‖cv none F‖ ^ 2| ≤ K * (ρ + f) := fun j => by
    have iF := int_F F
    have e : ∫ z, Φ j (z j) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - c j * ‖cv none F‖ ^ 2 = ∫ z, (Φ j (z j) - c j) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
      rw [norm_F_sq, ← integral_const_mul, ← integral_sub (int_fF (hΦ j) (hΦc j) j F) (iF.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    have hg : Integrable (fun z => K * ρ * ‖F.1 (cz z)‖ ^ 2 + A.indicator (fun z => K * ‖F.1 (cz z)‖ ^ 2) z) (muN (n + 1)) := (iF.const_mul _).add ((iF.const_mul _).indicator hA)
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun z => ?_)).trans ?_
    · have hF0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hF0]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        have := mul_le_mul_of_nonneg_right (h2 z j) hF0
        have : 0 ≤ K * ρ * ‖F.1 (cz z)‖ ^ 2 := by positivity
        linarith
      · rw [indicator_of_notMem hz, add_zero]
        exact mul_le_mul_of_nonneg_right (h1 z hz j) hF0
    · rw [integral_add (iF.const_mul _) ((iF.const_mul _).indicator hA), integral_const_mul, integral_indicator hA, integral_const_mul, ← norm_F_sq, ← norm_ind_sq hA]
      have a1 : ‖cv none F‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hF
      have a2 := mul_le_mul_of_nonneg_left hf hK
      have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ K * ρ by positivity)
      linarith
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (K * (ρ + f)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (show 0 < L / ((n : ℝ) + 1) by positivity)]
        exact mul_le_mul_of_nonneg_left (one j) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

/-! ## Step 6: the function whose velocity is the current -/

/-- The coefficients: `p + i q = (α + β w)/(Im w)²`, and `v = p Re w' + q Im w'`. -/
def cp (α β : ℝ) (w : ℂ) : ℝ := (α + β * w.re) / w.im ^ 2
def cq (β : ℝ) (w : ℂ) : ℝ := β * w.im / w.im ^ 2
def cp' (α β : ℝ) (w v : ℂ) : ℝ := β * v.re / w.im ^ 2 - 2 * (α + β * w.re) * v.im / w.im ^ 3
def cq' (β : ℝ) (w v : ℂ) : ℝ := -(β * v.im / w.im ^ 2)

/-- `u = χ(z) (p (x − Re w) + q (y − Im w))`, and its derivative when `w` moves with the velocity `v`. -/
def uF (χ : ℂ → ℝ) (α β : ℝ) (w z : ℂ) : ℝ := χ z * (cp α β w * (z.re - w.re) + cq β w * (z.im - w.im))
def uF' (χ : ℂ → ℝ) (α β : ℝ) (w v z : ℂ) : ℝ := χ z * (cp' α β w v * (z.re - w.re) + cq' β w v * (z.im - w.im) - cur α β w v)

theorem cur_cpq (α β : ℝ) (w v : ℂ) : cur α β w v = cp α β w * v.re + cq β w * v.im := by
  simp only [cur, cp, cq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

theorem contDiff_uF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w : ℂ) : ContDiff ℝ 1 (uF χ α β w) := by
  have hre : ContDiff ℝ 1 fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 fun z : ℂ => z.im := Complex.imCLM.contDiff
  exact (hχ.smooth.of_le (by exact_mod_cast le_top)).mul ((contDiff_const.mul (hre.sub contDiff_const)).add (contDiff_const.mul (him.sub contDiff_const)))

theorem compact_uF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w : ℂ) : HasCompactSupport (uF χ α β w) := hχ.compact.mul_right

theorem continuous_uF' {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w v : ℂ) : Continuous (uF' χ α β w v) := by
  have := hχ.smooth.continuous
  have := Complex.continuous_re
  have := Complex.continuous_im
  unfold uF'; fun_prop

theorem compact_uF' {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (w v : ℂ) : HasCompactSupport (uF' χ α β w v) := hχ.compact.mul_right

/-- The three functions of a point. -/
def g3 (χ : ℂ → ℝ) : Fin 3 → ℂ → ℝ := ![fun z => χ z * z.re, fun z => χ z * z.im, χ]

theorem continuous_g3 {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (i : Fin 3) : Continuous (g3 χ i) := by
  have := hχ.smooth.continuous
  have := Complex.continuous_re
  have := Complex.continuous_im
  fin_cases i <;> simp only [g3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem compact_g3 {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (i : Fin 3) : HasCompactSupport (g3 χ i) := by
  fin_cases i
  · exact hχ.compact.mul_right
  · exact hχ.compact.mul_right
  · exact hχ.compact

/-- The coefficients of the three functions. -/
def c3 (α β : ℝ) (w : ℂ) : Fin 3 → ℝ := ![cp α β w, cq β w, -(cp α β w * w.re + cq β w * w.im)]
def c3' (α β : ℝ) (w v : ℂ) : Fin 3 → ℝ := ![cp' α β w v, cq' β w v, -(cp' α β w v * w.re + cp α β w * v.re + (cq' β w v * w.im + cq β w * v.im))]

theorem uF_sum (χ : ℂ → ℝ) (α β : ℝ) (w z : ℂ) : uF χ α β w z = ∑ i, c3 α β w i * g3 χ i z := by
  rw [Fin.sum_univ_three]; simp only [uF, c3, g3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem uF'_sum (χ : ℂ → ℝ) (α β : ℝ) (w v z : ℂ) : uF' χ α β w v z = ∑ i, c3' α β w v i * g3 χ i z := by
  rw [Fin.sum_univ_three, uF', cur_cpq]; simp only [c3', g3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem c3_deriv (α β : ℝ) {w : ℝ → ℂ} {v : ℂ} {t : ℝ} (hw : HasDerivAt w v t) (hy : (w t).im ≠ 0) (i : Fin 3) : HasDerivAt (fun s => c3 α β (w s) i) (c3' α β (w t) v i) t := by
  have h1 : HasDerivAt (fun s => (w s).re) v.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have h2 : HasDerivAt (fun s => (w s).im) v.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hp : HasDerivAt (fun s => cp α β (w s)) (cp' α β (w t) v) t := by
    refine (((h1.const_mul β).const_add α).div (h2.fun_pow 2) (pow_ne_zero 2 hy)).congr_deriv ?_
    rw [cp']; field_simp; push_cast; ring
  have hq : HasDerivAt (fun s => cq β (w s)) (cq' β (w t) v) t := by
    refine ((h2.const_mul β).div (h2.fun_pow 2) (pow_ne_zero 2 hy)).congr_deriv ?_
    rw [cq']; field_simp; push_cast; ring
  fin_cases i
  · exact hp
  · exact hq
  · exact ((hp.mul h1).add (hq.mul h2)).neg.congr_deriv (by simp only [c3', Fin.reduceFinMk, Matrix.cons_val])

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Slow.mean_deriv
#print axioms RH.GravityLaw.EinsteinLimit.mean_close
#print axioms RH.GravityLaw.EinsteinLimit.c3_deriv
