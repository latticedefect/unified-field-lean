import Mathlib

/-!
# The bell curve on the plane of complex time

**In plain words.** One wave that runs forward in time and one that runs backward, each with a bell curve of width one, are the real and the imaginary part of one number `z = x + iy`. The bell curve on the plane looks the same from every side, so the mean of every power of `z` is nothing (`bell_pow`), and the mean of a polynomial in `z` is its value at nought (**`bell_poly`**). Whatever meets the two waves only in the sum `x + iy` does not know that they are there.
The means of `x²` and `y²` are one and that of `xy` is nothing (`re_sq`, `im_sq`, `re_im`): one of the two waves alone is seen.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Filter Topology MeasureTheory ProbabilityTheory

/-! ## One wave, forward and backward in time -/

section one

local notation "bell" => stdGaussian ℂ

theorem bell_int {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) (h : ∀ z, ‖f z‖ ≤ ‖z‖ ^ n) : Integrable f bell := by
  have m : MemLp (id : ℂ → ℂ) n bell := IsGaussian.memLp_id bell n (by simp)
  exact (m.integrable_norm_pow' ).mono' hf.aestronglyMeasurable (Eventually.of_forall h)

/-- The bell curve does not change when the plane is turned. -/
theorem bell_turn (w : Circle) (f : ℂ → ℂ) : ∫ z, f (w * z) ∂bell = ∫ z, f z ∂bell := by
  have h := stdGaussian_map (E := ℂ) (F := ℂ) (rotation w)
  conv_rhs => rw [← h]
  exact (integral_map_equiv (μ := stdGaussian ℂ) (rotation w).toHomeomorph.toMeasurableEquiv f).symm

theorem bell_odd {f : ℂ → ℂ} (h : ∀ z, f (-z) = -f z) : ∫ z, f z ∂bell = 0 := by
  have e := bell_turn (-1) f
  have : (fun z : ℂ => f (((-1 : Circle) : ℂ) * z)) = fun z => -f z := funext fun z => by
    rw [← h]; congr 1; simp
  rw [this, integral_neg] at e
  linear_combination (-1 / 2 : ℂ) * e

/-- **The mean of a power is nothing**: forward and backward together, turned by `i`, cancel in every order. -/
theorem bell_pow {n : ℕ} (hn : n ≠ 0) : ∫ z, z ^ n ∂bell = 0 := by
  have e := bell_turn (Circle.exp (Real.pi / n)) fun z => z ^ n
  have w : ((Circle.exp (Real.pi / n) : Circle) : ℂ) ^ n = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast; field_simp
  simp only [mul_pow, w, neg_one_mul, integral_neg] at e
  linear_combination (-1 / 2 : ℂ) * e

theorem bell_poly (p : Polynomial ℂ) : ∫ z, p.eval z ∂bell = p.eval 0 := by
  have i : ∀ k ∈ p.support, Integrable (fun z : ℂ => p.coeff k * z ^ k) bell := fun k _ =>
    (bell_int (continuous_pow k) k fun z => (norm_pow z k).le).const_mul _
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [integral_finsetSum _ i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  rcases eq_or_ne k 0 with rfl | h
  · simp
  · rw [bell_pow h, zero_pow h]

theorem re_sq : ∫ z : ℂ, (z.re : ℂ) * z.re ∂bell = 1 := by
  have v := variance_dual_stdGaussian (E := ℂ) Complex.reCLM
  have m := integral_strongDual_stdGaussian (E := ℂ) Complex.reCLM
  rw [variance_eq_integral Complex.reCLM.continuous.aemeasurable, m] at v
  have e : ∫ z : ℂ, (z.re : ℂ) * z.re ∂bell = ((∫ z : ℂ, (Complex.reCLM z - 0) ^ 2 ∂bell : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun z => by simp [sq])
  rw [e, v]; simp

theorem im_sq : ∫ z : ℂ, (z.im : ℂ) * z.im ∂bell = 1 := by
  rw [← re_sq, ← bell_turn ⟨Complex.I, by simp [Submonoid.unitSphere]⟩ fun z => (z.im : ℂ) * z.im]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp)

theorem re_im : ∫ z : ℂ, (z.re : ℂ) * z.im ∂bell = 0 := by
  have e := bell_turn ⟨Complex.I, by simp [Submonoid.unitSphere]⟩ fun z => (z.re : ℂ) * z.im
  have : (fun z : ℂ => (((Complex.I * z).re : ℝ) : ℂ) * ((Complex.I * z).im : ℝ)) = fun z : ℂ => -((z.re : ℂ) * z.im) := funext fun z => by
    simp; ring
  have e' : ∫ z : ℂ, -((z.re : ℂ) * z.im) ∂bell = ∫ z : ℂ, (z.re : ℂ) * z.im ∂bell := by rw [← this]; exact e
  rw [integral_neg] at e'
  linear_combination (-1 / 2 : ℂ) * e'

end one

end RH.Pauli

#print axioms RH.Pauli.bell_poly
#print axioms RH.Pauli.re_sq
#print axioms RH.Pauli.re_im
