import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.Kasner.Bianchi

/-!
# The Bianchi II metric and its Christoffel symbols

`bianchiTwo N b` is `−N(t)² dt² + e^(2 b₀(t)) (dx − z dy)² + e^(2 b₁(t)) dy² + e^(2 b₂(t)) dz²` on `ℝ⁴` with the coordinates
`(t, x, y, z) = (x₀, x₁, x₂, x₃)`. It is Lorentzian where `N ≠ 0`;
its inverse is `inverseMetric_bianchiTwo`; `coordPartial_poly` differentiates quadratics in `z` with coefficients in `t`.

On the proof path: the one direction that does not commute, `dx − z dy`, gives the wall of the billiard; the Ricci tensor of
this metric is computed from it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Kasner (sgn exp_two_log)
open scoped BigOperators Topology Matrix
open Filter

/-- The Bianchi II metric `−N(t)² dt² + e^(2 b₀) (dx − z dy)² + e^(2 b₁) dy² + e^(2 b₂) dz²`. -/
def bianchiTwo (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) : MetricField 4 := fun q =>
  !![-N (q 0) ^ 2, 0, 0, 0;
    0, Real.exp (2 * b 0 (q 0)), -q 3 * Real.exp (2 * b 0 (q 0)), 0;
    0, -q 3 * Real.exp (2 * b 0 (q 0)), q 3 ^ 2 * Real.exp (2 * b 0 (q 0)) + Real.exp (2 * b 1 (q 0)), 0;
    0, 0, 0, Real.exp (2 * b 2 (q 0))]

/-- The quadratic form of the metric is `−N² dt² + e^(2 b₀) (dx − z dy)² + e^(2 b₁) dy² + e^(2 b₂) dz²`. -/
theorem quad_bianchiTwo (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (q v : Coord 4) :
    quad (bianchiTwo N b) q v = -N (q 0) ^ 2 * v 0 ^ 2 + Real.exp (2 * b 0 (q 0)) * (v 1 - q 3 * v 2) ^ 2 +
      Real.exp (2 * b 1 (q 0)) * v 2 ^ 2 + Real.exp (2 * b 2 (q 0)) * v 3 ^ 2 := by
  simp [quad, bianchiTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- The metric is Lorentzian wherever the lapse `N` is not zero. -/
theorem bianchiTwo_isLorentzianAt {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {q : Coord 4} (hN : N (q 0) ≠ 0) :
    IsLorentzianAt (bianchiTwo N b) q := by
  have e : ∀ a : ℝ, Real.exp (2 * a) = Real.exp a ^ 2 := fun a => by rw [← Real.exp_nat_mul]; norm_num
  have h0 := Real.exp_ne_zero (b 0 (q 0))
  have h1 := Real.exp_ne_zero (b 1 (q 0))
  have h2 := Real.exp_ne_zero (b 2 (q 0))
  refine ⟨?_, !![(N (q 0))⁻¹, 0, 0, 0; 0, (Real.exp (b 0 (q 0)))⁻¹, q 3 * (Real.exp (b 1 (q 0)))⁻¹, 0;
    0, 0, (Real.exp (b 1 (q 0)))⁻¹, 0; 0, 0, 0, (Real.exp (b 2 (q 0)))⁻¹], 0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bianchiTwo]
  · rw [isUnit_iff_ne_zero]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hN]
  · simp only [bianchiTwo, e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> field_simp <;> ring

/-- The inverse metric. -/
theorem inverseMetric_bianchiTwo {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {q : Coord 4} (hN : N (q 0) ≠ 0) :
    inverseMetric (bianchiTwo N b) q =
      !![-(N (q 0) ^ 2)⁻¹, 0, 0, 0;
        0, (Real.exp (2 * b 0 (q 0)))⁻¹ + q 3 ^ 2 * (Real.exp (2 * b 1 (q 0)))⁻¹,
          q 3 * (Real.exp (2 * b 1 (q 0)))⁻¹, 0;
        0, q 3 * (Real.exp (2 * b 1 (q 0)))⁻¹, (Real.exp (2 * b 1 (q 0)))⁻¹, 0;
        0, 0, 0, (Real.exp (2 * b 2 (q 0)))⁻¹] := by
  have h0 := Real.exp_ne_zero (2 * b 0 (q 0))
  have h1 := Real.exp_ne_zero (2 * b 1 (q 0))
  have h2 := Real.exp_ne_zero (2 * b 2 (q 0))
  apply inverseMetric_of_mul_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bianchiTwo, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-! ## Partial derivatives of quadratics in `z` with coefficients in `t` -/

/-- The partial derivatives of `u(t) + z v(t) + z² w(t)`. -/
theorem coordPartial_poly {u v w : ℝ → ℝ} {u' v' w' : ℝ} {p : Coord 4} (hu : HasDerivAt u u' (p 0))
    (hv : HasDerivAt v v' (p 0)) (hw : HasDerivAt w w' (p 0)) (i : Fin 4) :
    coordPartial i (fun q => u (q 0) + q 3 * v (q 0) + q 3 ^ 2 * w (q 0)) p =
      if i = 0 then u' + p 3 * v' + p 3 ^ 2 * w' else if i = 3 then v (p 0) + 2 * p 3 * w (p 0) else 0 := by
  have h0 : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (p 0) → DifferentiableAt ℝ (fun q : Coord 4 => f (q 0)) p :=
    fun h => DifferentiableAt.comp (f := fun q : Coord 4 => q 0) p h.differentiableAt (differentiableAt_apply 0 p)
  have h3 : DifferentiableAt ℝ (fun q : Coord 4 => q 3) p := differentiableAt_apply 3 p
  rw [coordPartial_add ((h0 hu).fun_add (h3.fun_mul (h0 hv))) ((h3.fun_pow 2).fun_mul (h0 hw)),
    coordPartial_add (h0 hu) (h3.fun_mul (h0 hv)), coordPartial_mul h3 (h0 hv),
    coordPartial_mul (h3.fun_pow 2) (h0 hw), coordPartial_pow h3, coordPartial_coord, coordPartial_coord_fun,
    coordPartial_coord_fun, coordPartial_coord_fun, hu.deriv, hv.deriv, hw.deriv]
  fin_cases i <;> simp

end RH.GravityLaw.BianchiTwo
