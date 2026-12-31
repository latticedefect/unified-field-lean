import Mathlib.Analysis.InnerProductSpace.Calculus
import Vendor.Whole.Dec25.RootIILimit.ConeClassic

/-!
# The energy of the error, uniformly in the number of points

`e_j`, `ν_j`, `d_j` are complex functions on the circle of `n + 1` points, with `e' = ν`, `d_j' = N (ν_{j+1} − ν_j)` and `ν_j' = e^{−2t} N (d_j − d_{j−1}) + X_j`: a linear wave
on the lattice with a source `X`. The source is bounded by the error itself and a number `h`: `‖X_j‖ ≤ C (‖e_j‖ + ‖ν_j‖ + ‖d_j‖ + ‖d_{j−1}‖ + h)`.

* **`energy_bound`**: if all three start at `0` at the time `σ`, then `‖e_j‖² + ‖ν_j‖² + e^{−2t} ‖d_j‖² ≤ 5 C² (n + 1) h² (t − σ) exp (Λ e^τ e^{−σ})`, `Λ = grow C τ`, which
  does not depend on `n` or `N`. With `h = 1/N = L/(n + 1)` the right side is of the size `1/n`.

The terms with `N` cancel after a summation by parts on the circle. Used by name: `cone_gronwall` (`RootIILimit/ConeClassic.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set RH.GravityLaw.RootIILimit

open scoped RealInnerProductSpace

/-- The rate of growth of the energy. -/
def grow (C τ : ℝ) : ℝ := 2 + 5 * C ^ 2 + 10 * C ^ 2 * Real.exp τ ^ 2

theorem sq_five {a b c d h C x : ℝ} (hx : 0 ≤ x) (hxC : x ≤ C * (a + b + c + d + h)) : x ^ 2 ≤ 5 * C ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + h ^ 2) := by
  have h1 : x ^ 2 ≤ (C * (a + b + c + d + h)) ^ 2 := pow_le_pow_left₀ hx hxC 2
  have h2 : (a + b + c + d + h) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + h ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - h), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - h), sq_nonneg (c - d),
        sq_nonneg (c - h), sq_nonneg (d - h)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
  linarith [mul_pow C (a + b + c + d + h) 2]

section

variable {n : ℕ} {σ T τ N C h : ℝ} {e ν d X : ℝ → Fin (n + 1) → ℂ}

/-- The energy of the error. -/
def errE (e ν d : ℝ → Fin (n + 1) → ℂ) (t : ℝ) : ℝ := ∑ j, (‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2 + Real.exp (-t) ^ 2 * ‖d t j‖ ^ 2)

/-- The derivative of the energy, after the summation by parts. -/
theorem errE_deriv (he : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => e t j) (ν t j) (Icc σ T) t)
    (hν : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => ν t j) (((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (N : ℂ) * (d t j - d t ((finRotate (n + 1)).symm j)) + X t j) (Icc σ T) t)
    (hd : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => d t j) ((N : ℂ) * (ν t (finRotate (n + 1) j) - ν t j)) (Icc σ T) t) {t : ℝ} (ht : t ∈ Icc σ T) :
    HasDerivWithinAt (errE e ν d) (∑ j, (2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, X t j⟫ - 2 * (Real.exp (-t) ^ 2 * ‖d t j‖ ^ 2))) (Icc σ T) t := by
  set ρ := finRotate (n + 1) with hρ
  set u := Real.exp (-t) with hu
  have hex : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-u) t := ((hasDerivAt_id t).neg.exp).congr_deriv (by simp [hu])
  have h1 : HasDerivWithinAt (errE e ν d) (∑ j, (2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, ((u ^ 2 : ℝ) : ℂ) * (N : ℂ) * (d t j - d t (ρ.symm j)) + X t j⟫ +
      (2 * u * -u * ‖d t j‖ ^ 2 + u ^ 2 * (2 * ⟪d t j, (N : ℂ) * (ν t (ρ j) - ν t j)⟫)))) (Icc σ T) t := by
    refine HasDerivWithinAt.fun_sum fun j _ => ?_
    have k := ((he t ht j).norm_sq.add (hν t ht j).norm_sq).add ((hex.hasDerivWithinAt (s := Icc σ T)).pow 2 |>.mul (hd t ht j).norm_sq)
    refine (k.congr_deriv ?_).congr (fun r _ => ?_) ?_
    · simp only [Pi.pow_apply, ← hu, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  refine h1.congr_deriv ?_
  have s1 : ∀ v w : ℂ, ⟪v, ((u ^ 2 : ℝ) : ℂ) * (N : ℂ) * w⟫ = u ^ 2 * N * ⟪v, w⟫ := fun v w => by
    rw [← Complex.ofReal_mul, ← Complex.real_smul, inner_smul_right]
  have s2 : ∀ v w : ℂ, ⟪v, (N : ℂ) * w⟫ = N * ⟪v, w⟫ := fun v w => by rw [← Complex.real_smul, inner_smul_right]
  have parts : ∑ j, u ^ 2 * N * ⟪ν t j, d t (ρ.symm j)⟫ = ∑ j, u ^ 2 * N * ⟪ν t (ρ j), d t j⟫ := by
    rw [← Equiv.sum_comp ρ]
    simp only [Equiv.symm_apply_apply]
  have h2 : ∑ j, (2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, ((u ^ 2 : ℝ) : ℂ) * (N : ℂ) * (d t j - d t (ρ.symm j)) + X t j⟫ + (2 * u * -u * ‖d t j‖ ^ 2 + u ^ 2 * (2 * ⟪d t j,
      (N : ℂ) * (ν t (ρ j) - ν t j)⟫))) =
      ∑ j, (2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, X t j⟫ - 2 * (u ^ 2 * ‖d t j‖ ^ 2)) + 2 * (∑ j, u ^ 2 * N * ⟪ν t (ρ j), d t j⟫ - ∑ j, u ^ 2 * N * ⟪ν t j, d t (ρ.symm j)⟫) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_add_right, s1, s2, inner_sub_right, inner_sub_right, real_inner_comm (ν t (ρ j)) (d t j), real_inner_comm (ν t j) (d t j)]
    ring
  rw [h2, parts, sub_self, mul_zero, add_zero]

/-- The energy grows at most exponentially, with a source of the size `(n + 1) h²`. -/
theorem errE_growth (hTτ : T ≤ τ) (hX : ∀ t ∈ Icc σ T, ∀ j, ‖X t j‖ ≤ C * (‖e t j‖ + ‖ν t j‖ + ‖d t j‖ + ‖d t ((finRotate (n + 1)).symm j)‖ + h)) {t : ℝ} (ht : t ∈ Icc σ T) :
    ∑ j, (2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, X t j⟫ - 2 * (Real.exp (-t) ^ 2 * ‖d t j‖ ^ 2)) ≤ grow C τ * errE e ν d t + 5 * C ^ 2 * ((n + 1) * h ^ 2) := by
  set ρ := finRotate (n + 1) with hρ
  set u := Real.exp (-t) with hu
  set g := Real.exp τ ^ 2 with hg
  have hug : 1 ≤ g * u ^ 2 := by
    rw [hg, hu, ← mul_pow, ← Real.exp_add]
    exact one_le_pow₀ (Real.one_le_exp (by linarith [ht.2]))
  have hd : ∀ j, ‖d t j‖ ^ 2 ≤ g * (u ^ 2 * ‖d t j‖ ^ 2) := fun j => by
    rw [← mul_assoc]; exact le_mul_of_one_le_left (sq_nonneg _) hug
  have term : ∀ j, 2 * ⟪e t j, ν t j⟫ + 2 * ⟪ν t j, X t j⟫ - 2 * (u ^ 2 * ‖d t j‖ ^ 2) ≤
      (2 + 5 * C ^ 2) * (‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2) + 5 * C ^ 2 * g * (u ^ 2 * ‖d t j‖ ^ 2) + 5 * C ^ 2 * g * (u ^ 2 * ‖d t (ρ.symm j)‖ ^ 2) + 5 * C ^ 2 * h ^ 2 := fun j => by
    have h1 := real_inner_le_norm (e t j) (ν t j)
    have h2 := real_inner_le_norm (ν t j) (X t j)
    have h3 := sq_five (norm_nonneg _) (hX t ht j)
    have h4 := sq_nonneg (‖e t j‖ - ‖ν t j‖)
    have h5 := sq_nonneg (‖ν t j‖ - ‖X t j‖)
    have h6 := mul_le_mul_of_nonneg_left (hd j) (show 0 ≤ 5 * C ^ 2 by positivity)
    have h7 := mul_le_mul_of_nonneg_left (hd (ρ.symm j)) (show 0 ≤ 5 * C ^ 2 by positivity)
    have h8 : 0 ≤ u ^ 2 * ‖d t j‖ ^ 2 := by positivity
    have h9 := sq_nonneg ‖e t j‖
    nlinarith
  refine (Finset.sum_le_sum fun j _ => term j).trans ?_
  have parts : ∑ j, 5 * C ^ 2 * g * (u ^ 2 * ‖d t (ρ.symm j)‖ ^ 2) = ∑ j, 5 * C ^ 2 * g * (u ^ 2 * ‖d t j‖ ^ 2) := Equiv.sum_comp ρ.symm fun j => 5 * C ^ 2 * g *
      (u ^ 2 * ‖d t j‖ ^ 2)
  have hE1 : ∑ j, (‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2) + ∑ j, u ^ 2 * ‖d t j‖ ^ 2 = errE e ν d t := by rw [errE, ← Finset.sum_add_distrib]
  have p1 : 0 ≤ ∑ j, (‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2) := Finset.sum_nonneg fun j _ => by positivity
  have p2 : 0 ≤ ∑ j, u ^ 2 * ‖d t j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, parts, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
    ← hE1, grow, ← hg]
  push_cast
  have p3 : 0 ≤ 10 * C ^ 2 * g * ∑ j, (‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2) := by positivity
  have p4 : 0 ≤ (2 + 5 * C ^ 2) * ∑ j, u ^ 2 * ‖d t j‖ ^ 2 := by positivity
  linarith

/-- **The error is small, uniformly in the number of points.** -/
theorem energy_bound (hTτ : T ≤ τ) (he : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => e t j) (ν t j) (Icc σ T) t)
    (hν : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => ν t j) (((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (N : ℂ) * (d t j - d t ((finRotate (n + 1)).symm j)) + X t j) (Icc σ T) t)
    (hd : ∀ t ∈ Icc σ T, ∀ j, HasDerivWithinAt (fun t => d t j) ((N : ℂ) * (ν t (finRotate (n + 1) j) - ν t j)) (Icc σ T) t)
    (hX : ∀ t ∈ Icc σ T, ∀ j, ‖X t j‖ ≤ C * (‖e t j‖ + ‖ν t j‖ + ‖d t j‖ + ‖d t ((finRotate (n + 1)).symm j)‖ + h))
    (e0 : ∀ j, e σ j = 0) (ν0 : ∀ j, ν σ j = 0) (d0 : ∀ j, d σ j = 0) {t : ℝ} (ht : t ∈ Icc σ T) (j : Fin (n + 1)) :
    ‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2 + Real.exp (-t) ^ 2 * ‖d t j‖ ^ 2 ≤ 5 * C ^ 2 * ((n + 1) * h ^ 2) * (t - σ) * Real.exp (grow C τ * Real.exp τ * Real.exp (-σ)) := by
  have hg : 0 ≤ grow C τ := by unfold grow; positivity
  have hE0 : ∀ t, 0 ≤ errE e ν d t := fun t => Finset.sum_nonneg fun j _ => by positivity
  have key := cone_gronwall (E := errE e ν d) (c := grow C τ * Real.exp τ) (η := 5 * C ^ 2 * ((n + 1) * h ^ 2)) (by positivity) (by positivity)
      (fun t ht => errE_deriv he hν hd ht) (fun t ht => by
    refine (errE_growth hTτ hX ht).trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (hE0 t)) _)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hg (Real.one_le_exp (by linarith [ht.2]))) ht
  have hs : errE e ν d σ = 0 := by simp [errE, e0, ν0, d0]
  rw [hs, zero_mul, zero_add] at key
  exact (Finset.single_le_sum (f := fun j => ‖e t j‖ ^ 2 + ‖ν t j‖ ^ 2 + Real.exp (-t) ^ 2 * ‖d t j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)).trans key

end

end RH.GravityLaw.EinsteinLimit
