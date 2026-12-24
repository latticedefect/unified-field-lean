import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Linear equations with a bounded skew-adjoint coefficient

`u' = A(t) u` on a complex Hilbert space, `A` norm-continuous and `Re ⟪x, A(t) x⟫ = 0`.

* `Solves A T u`: `u` solves the equation on `[−T, T]`. `Solves.norm_eq`: the norm is constant, so a solution is determined by one value
  (`Solves.eq`).
* `exists_solves`: through every value at every time of `[−T, T]` there is a solution on all of `[−T, T]`. The field is cut off by the
  retraction `ret R` onto the ball of radius `R = ‖x‖ + 1`, which is Lipschitz; the norm of a solution of the cut-off equation is constant.

On the proof path: the finite approximations of the time-dependent evolution of the lattice theory.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open Set Filter

open scoped Topology InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `u` solves `u' = A(t) u` on `[−T, T]`. -/
def Solves (A : ℝ → H →L[ℂ] H) (T : ℝ) (u : ℝ → H) : Prop :=
  ∀ t ∈ Icc (-T) T, HasDerivWithinAt u (A t (u t)) (Icc (-T) T) t

/-- A function on `[−T, T]` whose velocity has no component along it has constant norm. -/
theorem norm_eq_of_skew {u u' : ℝ → H} {T : ℝ} (hu : ∀ t ∈ Icc (-T) T, HasDerivWithinAt u (u' t) (Icc (-T) T) t)
    (h0 : ∀ t ∈ Icc (-T) T, (⟪u t, u' t⟫_ℂ).re = 0) {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖u t‖ = ‖u s‖ := by
  have hd : ∀ r ∈ Icc (-T) T, HasDerivWithinAt (fun r => (⟪u r, u r⟫_ℂ).re) 0 (Icc (-T) T) r := fun r hr => by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r ((hu r hr).inner ℂ (hu r hr))
    refine h1.congr_deriv ?_
    show (⟪u r, u' r⟫_ℂ + ⟪u' r, u r⟫_ℂ).re = 0
    rw [Complex.add_re, h0 r hr, ← inner_conj_symm, Complex.conj_re, h0 r hr, add_zero]
  have h1 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  have e : ∀ r, (⟪u r, u r⟫_ℂ).re = ‖u r‖ ^ 2 := fun r => inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [e] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

section

variable {A : ℝ → H →L[ℂ] H} {T : ℝ}

theorem Solves.norm_eq (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) {u : ℝ → H} (hu : Solves A T u) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖u t‖ = ‖u s‖ :=
  norm_eq_of_skew hu (fun r _ => hA r (u r)) hs ht

theorem Solves.add {u w : ℝ → H} (hu : Solves A T u) (hw : Solves A T w) : Solves A T fun t => u t + w t := fun t ht =>
  ((hu t ht).add (hw t ht)).congr_deriv (map_add _ _ _).symm

theorem Solves.smul {u : ℝ → H} (hu : Solves A T u) (c : ℂ) : Solves A T fun t => c • u t := fun t ht =>
  ((hu t ht).const_smul c).congr_deriv (map_smul _ _ _).symm

theorem Solves.sub {u w : ℝ → H} (hu : Solves A T u) (hw : Solves A T w) : Solves A T fun t => u t - w t := fun t ht =>
  ((hu t ht).sub (hw t ht)).congr_deriv (map_sub _ _ _).symm

/-- Two solutions stay at the same distance. -/
theorem Solves.dist_eq (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) {u w : ℝ → H} (hu : Solves A T u) (hw : Solves A T w) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖u t - w t‖ = ‖u s - w s‖ := (hu.sub hw).norm_eq hA hs ht

/-- A solution is determined by one value. -/
theorem Solves.eq (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) {u w : ℝ → H} (hu : Solves A T u) (hw : Solves A T w) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (h : u s = w s) (ht : t ∈ Icc (-T) T) : u t = w t := by
  have h1 := hu.dist_eq hA hw hs ht
  rwa [h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h1

end

/-- The retraction onto the ball of radius `R`. -/
def ret (R : ℝ) (x : H) : H := ((R / max R ‖x‖ : ℝ) : ℂ) • x

theorem ret_of_le {R : ℝ} (hR : 0 < R) {x : H} (hx : ‖x‖ ≤ R) : ret R x = x := by
  rw [ret, max_eq_left hx, div_self hR.ne', Complex.ofReal_one, one_smul]

theorem norm_ret_le {R : ℝ} (hR : 0 < R) (x : H) : ‖ret R x‖ ≤ R := by
  have hm : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  rw [ret, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem ret_lipschitz {R : ℝ} (hR : 0 < R) (x y : H) : ‖ret R x - ret R y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have hy : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  set m := max R ‖x‖
  set k := max R ‖y‖
  have e : ret R x - ret R y = ((R / m : ℝ) : ℂ) • (x - y) + ((R / m - R / k : ℝ) : ℂ) • y := by
    rw [ret, ret, smul_sub]
    push_cast
    rw [sub_smul]
    abel
  have h1 : |k - m| ≤ ‖x - y‖ := by
    have h2 : |k - m| ≤ |‖y‖ - ‖x‖| := by
      have := abs_max_sub_max_le_max R ‖y‖ R ‖x‖
      simpa using this
    exact h2.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have h3 : ‖((R / m : ℝ) : ℂ) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx).2 (le_max_left _ _))
  have h4 : ‖((R / m - R / k : ℝ) : ℂ) • y‖ ≤ ‖x - y‖ := by
    have e2 : R / m - R / k = R / m * ((k - m) / k) := by field_simp
    rw [norm_smul, Complex.norm_real, e2, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hR hx), abs_div, abs_of_pos hy]
    have h5 : R / m ≤ 1 := (div_le_one hx).2 (le_max_left _ _)
    have h6 : ‖y‖ / k ≤ 1 := (div_le_one hy).2 (le_max_right _ _)
    calc R / m * (|k - m| / k) * ‖y‖ = R / m * (‖y‖ / k) * |k - m| := by ring
      _ ≤ 1 * 1 * |k - m| := by gcongr
      _ ≤ _ := by rw [one_mul, one_mul]; exact h1
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Existence on `[−T, T]`.** -/
theorem exists_solves [CompleteSpace H] {A : ℝ → H →L[ℂ] H} (hc : Continuous A) (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) {T s : ℝ}
    (hs : s ∈ Icc (-T) T) (x : H) : ∃ u, u s = x ∧ Solves A T u := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
  set R := ‖x‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hT : 0 ≤ T := by linarith [hs.1, hs.2]
  have hPL : IsPicardLindelof (fun t y => A t (ret R y)) (⟨s, hs⟩ : Icc (-T) T) x ⟨M * R * (2 * T), by positivity⟩ 0
      ⟨M * R, by positivity⟩ ⟨M * 2, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      show _ ≤ M * 2 * ‖y - z‖
      calc _ ≤ ‖A t‖ * ‖ret R y - ret R z‖ := (A t).le_opNorm _
        _ ≤ M * (2 * ‖y - z‖) := mul_le_mul (hM t ht) (ret_lipschitz hR0 y z) (norm_nonneg _) hM0
        _ = _ := by ring
    · exact (hc.clm_apply continuous_const).continuousOn
    · show _ ≤ M * R
      exact ((A t).le_opNorm _).trans (mul_le_mul (hM t ht) (norm_ret_le hR0 y) (norm_nonneg _) hM0)
    · show M * R * max (T - s) (s - -T) ≤ M * R * (2 * T) - 0
      rw [sub_zero]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity) <;> linarith [hs.1, hs.2]
  obtain ⟨u, h0, hu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have h0 : u s = x := h0
  have hn : ∀ t ∈ Icc (-T) T, ‖u t‖ = ‖x‖ := fun t ht => by
    rw [← h0]
    refine norm_eq_of_skew hu (fun r _ => ?_) hs ht
    rw [ret, map_smul, inner_smul_right, Complex.re_ofReal_mul, hA, mul_zero]
  refine ⟨u, h0, fun t ht => ?_⟩
  have := hu t ht
  rwa [ret_of_le hR0 (by rw [hn t ht]; linarith)] at this

end RH.GravityLaw.Root
