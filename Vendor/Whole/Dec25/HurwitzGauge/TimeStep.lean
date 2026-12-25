import Vendor.Whole.Dec25.HurwitzGauge.WilsonBound

/-!
# The Hurwitz step as a step of time: what holds by construction, and the sign that a positive step cannot carry

ym_gap's reading A (`ClassTimeModel`, `.lake/ym_gap/YMGap/ClassClock.lean`) asks for an equation: the correlation at time
distance `t` is `⟨E Φ, Sᵗ E₀ Ψ⟩` for a half-step `S`. Its structure speaks of OpenAI's `History`, which is not at this pin, so it is
not instantiated here. Its field `time` is tested on the 2D Hurwitz theory.

* **`hurwitz_time`**: in the 2D theory with the holonomy of one time slice as variable, the correlation of the characters of spin
  `m/2` and `n/2` at time distance `t` is `δ_{mn} κ_n(p)^t`, with `S` the Hurwitz step itself. So the equation holds by
  construction, with the walk on `SU(2)` in place of a walk on classes.
* **`no_positive_step`**: no symmetric contraction `S ≥ 0` of a real inner product space, and no vectors `e`, `c`, have
  `⟨e, Sᵗ c⟩ = (-a)ᵗ` for every `t`, when `a > 0`.
* **`hurwitz_three_no_positive_step`**: at `p = 3`, spin 4, the correlation is `(-13/243)ᵗ`, so no positive step carries it. One
  Hurwitz step is not a reflection-positive transfer step; two steps have coefficients `κ_n² ≥ 0`.

What this excludes: a model of the 2D Hurwitz theory of `3` whose half-step is a positive operator. A half-step of a family of
several classes can have negative eigenvalues and is not excluded. The Hurwitz order has one class
(`RH.HurwitzWalk.oneClass_ramanujan`), and on one class the walk on classes is the identity.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D RH.DLadder.Four

/-- **The correlation at time distance `t` is the `t`-th power of the Hecke coefficient.** -/
theorem hurwitz_time {p : ℕ} (hp : 0 < p) (m n t : ℕ) :
    ∫ Q, chiK m Q * (avg (S p) (hurwitzPoint p))^[t] (chiK n) Q ∂(sunHaar 2) =
      if m = n then hurwitzKappa p n ^ t else 0 := by
  rw [avg_iterate_chiK]
  have e : ∀ Q, chiK m Q * (coef (S p) (hurwitzPoint p) n ^ t * chiK n Q) =
      coef (S p) (hurwitzPoint p) n ^ t * (chiK m Q * chiK n Q) := fun Q => by ring
  simp only [e]
  rw [integral_const_mul, char_orthonormal openSU2CharacterStatements, coef_eq_hurwitzKappa hp]
  split_ifs <;> simp

section positive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `‖f - S f‖ ≤ ‖f‖` for a symmetric contraction `S ≥ 0`. -/
theorem norm_sub_le_of_pos {S : H →ₗ[ℝ] H} (hs : S.IsSymmetric) (h0 : ∀ f, 0 ≤ inner ℝ f (S f))
    (h1 : ∀ f, ‖S f‖ ≤ ‖f‖) (f : H) : ‖f - S f‖ ≤ ‖f‖ := by
  have h2 := h0 (f - S f)
  have h3 : inner ℝ (S f) (S (S f)) ≤ ‖S f‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith [h1 (S f), norm_nonneg (S f)])
  have h4 : inner ℝ f (S (S f)) = ‖S f‖ ^ 2 := by
    have := hs f (S f)
    rw [← this, real_inner_self_eq_norm_sq]
  have h5 : inner ℝ (S f) (S f) = ‖S f‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h4, h5] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [@norm_sub_sq_real]
  nlinarith [sq_nonneg ‖S f‖]

/-- **A positive step cannot carry a correlation `(-a)ᵗ`, `a > 0`.** -/
theorem no_positive_step {S : H →ₗ[ℝ] H} (hs : S.IsSymmetric) (h0 : ∀ f, 0 ≤ inner ℝ f (S f))
    (h1 : ∀ f, ‖S f‖ ≤ ‖f‖) {a : ℝ} (ha : 0 < a) (e c : H) : ¬ ∀ t : ℕ, inner ℝ e ((S ^ t) c) = (-a) ^ t := by
  intro h
  -- `(1 - S)^m` pairs to `(1 + a)^m`, and has norm at most one
  have key : ∀ m t : ℕ, inner ℝ e ((S ^ t) (((1 - S) ^ m) c)) = (1 + a) ^ m * (-a) ^ t := by
    intro m
    induction m with
    | zero => intro t; simpa using h t
    | succ m ih =>
      intro t
      have e1 : (S ^ t) (((1 - S) ^ (m + 1)) c) = (S ^ t) (((1 - S) ^ m) c) - (S ^ (t + 1)) (((1 - S) ^ m) c) := by
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, pow_succ,
          Module.End.mul_apply]
      rw [e1, inner_sub_right, ih, ih]; ring
  have hn : ∀ m : ℕ, ‖((1 - S) ^ m) c‖ ≤ ‖c‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (norm_sub_le_of_pos hs h0 h1 _).trans ih
  have hb : ∀ m : ℕ, (1 + a) ^ m ≤ ‖e‖ * ‖c‖ := fun m => by
    have h2 := key m 0
    simp only [pow_zero, mul_one, Module.End.one_apply] at h2
    rw [← h2]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hn m) (norm_nonneg e))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖e‖ * ‖c‖) (by linarith : 1 < 1 + a)
  exact absurd (hb m) (not_le.2 hm)

/-- **At `p = 3` and spin 4 the correlation of the 2D Hurwitz theory is carried by no positive step.** -/
theorem hurwitz_three_no_positive_step {T : H →ₗ[ℝ] H} (hs : T.IsSymmetric) (h0 : ∀ f, 0 ≤ inner ℝ f (T f))
    (h1 : ∀ f, ‖T f‖ ≤ ‖f‖) (e c : H) :
    ¬ ∀ t : ℕ, ∫ Q, chiK 8 Q * (avg (S 3) (hurwitzPoint 3))^[t] (chiK 8) Q ∂(sunHaar 2) = inner ℝ e ((T ^ t) c) := by
  intro h
  refine no_positive_step hs h0 h1 (by norm_num : (0 : ℝ) < 13 / 243) e c fun t => ?_
  rw [← h t, hurwitz_time (by norm_num), if_pos rfl, hurwitzKappa_eight_three_neg]
  congr 1; norm_num

end positive

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.hurwitz_time
#print axioms RH.HurwitzGauge.no_positive_step
#print axioms RH.HurwitzGauge.hurwitz_three_no_positive_step
