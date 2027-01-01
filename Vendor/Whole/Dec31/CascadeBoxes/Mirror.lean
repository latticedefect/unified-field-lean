import Mathlib

/-!
# A free field looks the same from the other side of a mirror: reflection positivity

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Physics/Scalar/Selection.lean`), who proves it on the sphere with its harmonics. Here it is by the mirror alone, so it holds on any space with one.

**In plain words.** A field is free if its correlations are the inverse of an energy. Put a mirror through the space and test the field on one side of it. Then the correlation of a test with its mirror image is never negative. This is what lets a field on a space become a quantum field in time. The reason is one comparison: a wave that vanishes on the mirror costs the same energy whether its image is added or taken away, and the waves that change sign in the mirror are all of this kind.

* `cov`: the correlation of two tests, `(‖f + g‖² − ‖f − g‖²)/4` in the norm dual to the energy. `cov_eq`: where a test `f` has a potential `u`, `⟪u, ·⟫ = f`, it is `g(u)`.
* `Mirror`: a reflection `θ` that keeps the energy, and a set `N` of waves on one side: orthogonal to their images, and such that every odd wave is a limit of differences `n − θn`.
* **`mirror_positive`**: a test that does not see the images of `N` has `cov (f ∘ θ) f ≥ 0`.
* **`second_pole_breaks`**: on a line, the difference of two free correlations, which is what a second pole gives, is negative on some test on one side: a field with a second pole is a ghost.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Set Filter

open scoped Topology InnerProductSpace

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The correlation of two tests** in the free field whose energy is `‖·‖²`. -/
def cov (f g : V →L[ℝ] ℝ) : ℝ := (‖f + g‖ ^ 2 - ‖f - g‖ ^ 2) / 4

/-- The norm of a test that has a potential. -/
theorem norm_of_potential {f : V →L[ℝ] ℝ} {u : V} (h : ∀ v, f v = ⟪u, v⟫_ℝ) : ‖f‖ = ‖u‖ := by
  refine le_antisymm (f.opNorm_le_bound (norm_nonneg _) fun v => by rw [h]; exact norm_inner_le_norm u v) ?_
  have h1 := f.le_opNorm u
  rw [h, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith [sq ‖u‖]) h0

/-- **It is the inverse of the energy**: a test on the potential of the other. -/
theorem cov_eq {f g : V →L[ℝ] ℝ} {u w : V} (hf : ∀ v, f v = ⟪u, v⟫_ℝ) (hg : ∀ v, g v = ⟪w, v⟫_ℝ) : cov f g = g u := by
  have h1 : ‖f + g‖ = ‖u + w‖ := norm_of_potential fun v => by rw [add_apply, hf, hg, inner_add_left]
  have h2 : ‖f - g‖ = ‖u - w‖ := norm_of_potential fun v => by rw [sub_apply, hf, hg, inner_sub_left]
  rw [cov, h1, h2, norm_add_sq_real, norm_sub_sq_real, hg, real_inner_comm]; ring

/-- **A mirror**: a reflection that keeps the energy, and waves on one side of it. -/
structure Mirror (θ : V →ₗᵢ[ℝ] V) (N : Set V) : Prop where
  twice : ∀ v, θ (θ v) = v
  apart : ∀ n ∈ N, ⟪n, θ n⟫_ℝ = 0
  odd : ∀ v : V, ∀ ε > 0, ∃ n ∈ N, ‖(v - θ v) - (n - θ n)‖ < ε

variable {θ : V →ₗᵢ[ℝ] V} {N : Set V}

/-- A wave on one side costs the same with its image added or taken away. -/
theorem Mirror.same (h : Mirror θ N) {n : V} (hn : n ∈ N) : ‖n + θ n‖ = ‖n - θ n‖ := by
  have e : ‖n + θ n‖ ^ 2 = ‖n - θ n‖ ^ 2 := by rw [norm_add_sq_real, norm_sub_sq_real, h.apart n hn]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e

/-- **Reflection positivity of a free field.** -/
theorem mirror_positive (h : Mirror θ N) {f : V →L[ℝ] ℝ} (hf : ∀ n ∈ N, f (θ n) = 0) : 0 ≤ cov (f.comp θ.toContinuousLinearMap) f := by
  obtain ⟨g, hg⟩ : ∃ g : V →L[ℝ] ℝ, g = f.comp θ.toContinuousLinearMap := ⟨_, rfl⟩
  have ga : ∀ v, g v = f (θ v) := fun v => by rw [hg]; rfl
  rw [← hg]
  -- on the odd waves the test is at most half of the even test
  have key : ∀ n ∈ N, |f (n - θ n)| ≤ ‖g + f‖ / 2 * ‖n - θ n‖ := fun n hn => by
    have h1 : f (n - θ n) = (g + f) (n + θ n) / 2 := by
      rw [add_apply, ga, map_add, map_add, map_sub, map_add, h.twice, hf n hn]; ring
    have h2 := (g + f).le_opNorm (n + θ n)
    rw [h.same hn, Real.norm_eq_abs] at h2
    rw [h1, abs_div, abs_two]; linarith
  have all : ∀ v, |f (v - θ v)| ≤ ‖g + f‖ / 2 * ‖v - θ v‖ := fun v => by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn, hnv⟩ := h.odd v (δ / (‖f‖ + ‖g + f‖ / 2 + 1)) (by positivity)
    obtain ⟨w, hw⟩ : ∃ w, w = v - θ v := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = n - θ n := ⟨_, rfl⟩
    have k := key n hn
    rw [← hw, ← hm] at hnv
    rw [← hm] at k
    rw [← hw]
    have h1 : |f w| ≤ |f m| + ‖f‖ * ‖w - m‖ := by
      have := f.le_opNorm (w - m)
      rw [map_sub, Real.norm_eq_abs] at this
      linarith [abs_sub_abs_le_abs_sub (f w) (f m)]
    have h2 : ‖m‖ ≤ ‖w‖ + ‖w - m‖ := by
      have := norm_sub_le w (w - m); rwa [sub_sub_cancel] at this
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ‖g + f‖ / 2 by positivity)
    have h4 : (‖f‖ + ‖g + f‖ / 2 + 1) * ‖w - m‖ ≤ δ := by
      rw [lt_div_iff₀ (by positivity)] at hnv; linarith
    linarith [norm_nonneg (w - m)]
  have h5 : ‖g - f‖ ≤ ‖g + f‖ := by
    refine (g - f).opNorm_le_bound (norm_nonneg _) fun v => ?_
    have h6 : (g - f) v = -f (v - θ v) := by rw [sub_apply, ga, map_sub]; ring
    rw [h6, norm_neg, Real.norm_eq_abs]
    refine (all v).trans ?_
    have h7 : ‖v - θ v‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by rw [θ.norm_map]; linarith)
    have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ ‖g + f‖ / 2 by positivity)
    linarith
  have := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [cov]; linarith

/-! ## A second pole -/

/-- The correlation at the distance `t` of a field on a line with the two poles `a²` and `b²`, up to a positive factor. -/
def twoPole (a b t : ℝ) : ℝ := Real.exp (-(a * t)) / (2 * a) - Real.exp (-(b * t)) / (2 * b)

/-- With one pole a test on one side and its image are never negatively correlated. -/
theorem one_pole_positive {k : Type*} [Fintype k] {a : ℝ} (ha : 0 < a) (t z : k → ℝ) : 0 ≤ ∑ i, ∑ j, z i * z j * (Real.exp (-(a * (t i + t j))) / (2 * a)) := by
  have e : ∑ i, ∑ j, z i * z j * (Real.exp (-(a * (t i + t j))) / (2 * a)) = (∑ i, z i * Real.exp (-(a * t i))) ^ 2 / (2 * a) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, neg_add, Real.exp_add]; ring
  rw [e]; positivity

/-- **A second pole makes a ghost**: there is a test at two places on one side whose correlation with its image is negative. -/
theorem second_pole_breaks {a b : ℝ} (hb : 0 < b) (hab : a ≠ b) {s t : ℝ} (hst : s ≠ t) :
    ∃ z : Fin 2 → ℝ, ∑ i, ∑ j, z i * z j * twoPole a b (![s, t] i + ![s, t] j) < 0 := by
  refine ⟨![Real.exp (-(a * t)), -Real.exp (-(a * s))], ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp (-(a * t)) * Real.exp (-(b * s)) - Real.exp (-(a * s)) * Real.exp (-(b * t)) := ⟨_, rfl⟩
  have hne : D ≠ 0 := by
    rw [hD, ← Real.exp_add, ← Real.exp_add, sub_ne_zero]
    intro h
    have h1 := Real.exp_injective h
    have : (a - b) * (s - t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact hab (sub_eq_zero.1 h2)
    · exact hst (sub_eq_zero.1 h2)
  have e : ∑ i, ∑ j, ![Real.exp (-(a * t)), -Real.exp (-(a * s))] i * ![Real.exp (-(a * t)), -Real.exp (-(a * s))] j * twoPole a b (![s, t] i + ![s, t] j) = -(D ^ 2 / (2 * b)) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, twoPole, mul_add, neg_add, Real.exp_add, hD]
    generalize Real.exp (-(a * t)) = x
    generalize Real.exp (-(a * s)) = y
    generalize Real.exp (-(b * t)) = u
    generalize Real.exp (-(b * s)) = w
    ring
  rw [e]
  have : 0 < D ^ 2 / (2 * b) := by positivity
  linarith

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.cov_eq
#print axioms RH.CascadeBoxes.mirror_positive
#print axioms RH.CascadeBoxes.second_pole_breaks
