import Mathlib
import Vendor.Whole.Dec24.GravityLaw.Calculus.Partial

/-!
# The wave operator of a stationary axisymmetric metric

For a metric in the coordinates `(t, r, θ, φ)` with the components `g_tt = A`, `g_tφ = B`, `g_φφ = F`, `g_rr = C`, `g_θθ = E`, none
depending on `t` or `φ`, `block_wave` computes `RH.GravityLaw.waveOpC` from the definition of the Christoffel symbols. Kerr's
wave equation is a case. `coordPartial_line_two`: second partial derivatives as derivatives along the coordinate lines.

On the proof path: the wave equation whose modes near the horizon are Hawking's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology Function RH.GravityLaw.Calculus

variable {n : ℕ}

/-- A second partial derivative as an iterated derivative along the two coordinate lines. -/
theorem coordPartial_line_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : Coord n → V} {p : Coord n}
    (h : ContDiffAt ℝ 2 Φ p) (i j : Fin n) :
    coordPartial i (coordPartial j Φ) p =
      deriv (fun s => deriv (fun u => Φ (update (update p i s) j u)) (update p i s j)) (p i) := by
  rw [coordPartial_eq_deriv_update (differentiableAt_coordPartial h j)]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Tendsto (fun s : ℝ => update p i s) (𝓝 (p i)) (𝓝 p) := by
    have : Continuous (fun s : ℝ => update p i s) := continuous_const.update i continuous_id
    simpa using this.tendsto (p i)
  filter_upwards [hc.eventually (eventually_differentiableAt h)] with s hs
  rw [coordPartial_eq_deriv_update hs]

/-- The partial derivative of a function that does not depend on the coordinate is zero. -/
theorem coordPartial_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : Coord n → V} (i : Fin n)
    (h : ∀ p s, Φ (update p i s) = Φ p) (p : Coord n) : coordPartial i Φ p = 0 := by
  by_cases hd : DifferentiableAt ℝ Φ p
  · rw [coordPartial_eq_deriv_update hd]; simp [h]
  · rw [coordPartial, fderiv_zero_of_not_differentiableAt hd]; rfl

/-- The metric with components `g_tt = A`, `g_tφ = B`, `g_φφ = F`, `g_rr = C`, `g_θθ = E` in `(t, r, θ, φ)`. -/
def blockMetric (A B F C E : Coord 4 → ℝ) : MetricField 4 := fun p =>
  !![A p, 0, 0, B p; 0, C p, 0, 0; 0, 0, E p, 0; B p, 0, 0, F p]

theorem blockMetric_inv {A B F C E : Coord 4 → ℝ} {p : Coord 4} (hD : A p * F p - B p ^ 2 ≠ 0) (hC : C p ≠ 0) (hE : E p ≠ 0) :
    inverseMetric (blockMetric A B F C E) p =
      !![F p / (A p * F p - B p ^ 2), 0, 0, -B p / (A p * F p - B p ^ 2); 0, 1 / C p, 0, 0; 0, 0, 1 / E p, 0;
        -B p / (A p * F p - B p ^ 2), 0, 0, A p / (A p * F p - B p ^ 2)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMetric, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- **The wave operator of a stationary axisymmetric metric**, from its Christoffel symbols. The first-derivative terms are the
logarithmic derivatives of `√|det g| g^{rr}` and `√|det g| g^{θθ}`. -/
theorem block_wave {A B F C E : Coord 4 → ℝ} {p : Coord 4} (hD : A p * F p - B p ^ 2 ≠ 0) (hC : C p ≠ 0) (hE : E p ≠ 0)
    (dA : DifferentiableAt ℝ A p) (dB : DifferentiableAt ℝ B p) (dF : DifferentiableAt ℝ F p)
    (h0 : ∀ X ∈ [A, B, F, C, E], coordPartial 0 X p = 0) (h3 : ∀ X ∈ [A, B, F, C, E], coordPartial 3 X p = 0)
    (Φ : Coord 4 → ℂ) :
    waveOpC (blockMetric A B F C E) Φ p =
      ((F p : ℂ) * coordPartial 0 (coordPartial 0 Φ) p
          - B p * (coordPartial 0 (coordPartial 3 Φ) p + coordPartial 3 (coordPartial 0 Φ) p)
          + A p * coordPartial 3 (coordPartial 3 Φ) p) / ((A p * F p - B p ^ 2 : ℝ) : ℂ)
        + (1 / C p : ℝ) * (coordPartial 1 (coordPartial 1 Φ) p
          + ((coordPartial 1 (fun q => A q * F q - B q ^ 2) p / (2 * (A p * F p - B p ^ 2))
              + coordPartial 1 E p / (2 * E p) - coordPartial 1 C p / (2 * C p) : ℝ) : ℂ) * coordPartial 1 Φ p)
        + (1 / E p : ℝ) * (coordPartial 2 (coordPartial 2 Φ) p
          + ((coordPartial 2 (fun q => A q * F q - B q ^ 2) p / (2 * (A p * F p - B p ^ 2))
              + coordPartial 2 C p / (2 * C p) - coordPartial 2 E p / (2 * E p) : ℝ) : ℂ) * coordPartial 2 Φ p) := by
  have hdet : ∀ i : Fin 4, coordPartial i (fun q => A q * F q - B q ^ 2) p =
      coordPartial i A p * F p + A p * coordPartial i F p - 2 * B p * coordPartial i B p := by
    intro i
    have h := ((dA.hasFDerivAt.mul dF.hasFDerivAt).sub (dB.hasFDerivAt.pow 2)).fderiv
    simp only [coordPartial]
    have e : (fun q => A q * F q - B q ^ 2) = (A * F - fun x => B x ^ 2) := rfl
    rw [e, h]
    simp
    ring
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h0 h3
  obtain ⟨a0, b0, f0, c0, e0⟩ := h0
  obtain ⟨a3, b3, f3, c3, e3⟩ := h3
  rw [hdet, hdet]
  set δ := A p * F p - B p ^ 2 with hδ
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hD
  have hC' : (C p : ℂ) ≠ 0 := by exact_mod_cast hC
  have hE' : (E p : ℂ) ≠ 0 := by exact_mod_cast hE
  simp only [waveOpC, christoffel, blockMetric_inv hD hC hE, ← hδ, Fin.sum_univ_four]
  simp only [blockMetric, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_fin_one, coordPartial_const, a0, b0, f0, c0, e0, a3, b3, f3, c3, e3]
  push_cast
  field_simp
  ring

end RH.GravityLaw.Bogoliubov
