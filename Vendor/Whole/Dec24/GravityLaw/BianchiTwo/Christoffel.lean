import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Metric

/-!
# The Christoffel symbols of the Bianchi II metric

`christoffel_bianchiTwo`: at a point where `N ≠ 0` and `N`, `bᵢ` are differentiable, the Christoffel symbols of
`bianchiTwo N b` are the explicit functions `Gam N b`.

On the proof path: the Ricci tensor of the Bianchi II metric is computed from these symbols.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology Matrix
open Filter

/-- The components of the metric's derivative: `metricD l i j = ∂_l g_{ij}`. -/
def metricD (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (q : Coord 4) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![-(2 * N (q 0) * deriv N (q 0)), 0, 0, 0;
      0, 2 * deriv (b 0) (q 0) * Real.exp (2 * b 0 (q 0)), -q 3 * (2 * deriv (b 0) (q 0) * Real.exp (2 * b 0 (q 0))), 0;
      0, -q 3 * (2 * deriv (b 0) (q 0) * Real.exp (2 * b 0 (q 0))),
        q 3 ^ 2 * (2 * deriv (b 0) (q 0) * Real.exp (2 * b 0 (q 0))) +
          2 * deriv (b 1) (q 0) * Real.exp (2 * b 1 (q 0)), 0;
      0, 0, 0, 2 * deriv (b 2) (q 0) * Real.exp (2 * b 2 (q 0))]
  | 1 => 0
  | 2 => 0
  | 3 => !![0, 0, 0, 0; 0, 0, -Real.exp (2 * b 0 (q 0)), 0;
      0, -Real.exp (2 * b 0 (q 0)), 2 * q 3 * Real.exp (2 * b 0 (q 0)), 0; 0, 0, 0, 0]

section

variable {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {q : Coord 4}

theorem hasDerivAt_exp_two {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s => Real.exp (2 * f s)) (2 * deriv f t * Real.exp (2 * f t)) t := by
  have h := (hf.hasDerivAt.const_mul 2).exp
  rwa [mul_comm] at h

theorem coordPartial_bianchiTwo (hN : DifferentiableAt ℝ N (q 0)) (hb : ∀ i, DifferentiableAt ℝ (b i) (q 0))
    (l i j : Fin 4) : coordPartial l (fun p => bianchiTwo N b p i j) q = metricD N b q l i j := by
  have z := hasDerivAt_const (q 0) (0 : ℝ)
  have hA := hasDerivAt_exp_two (hb 0)
  have hB := hasDerivAt_exp_two (hb 1)
  have hC := hasDerivAt_exp_two (hb 2)
  have hNN : HasDerivAt (fun s => -N s ^ 2) (-(2 * N (q 0) * deriv N (q 0))) (q 0) := by
    simpa using (hN.hasDerivAt.fun_pow 2).fun_neg
  have cz : coordPartial l (fun _ : Coord 4 => (0 : ℝ)) q = 0 := coordPartial_const l 0 q
  have c00 := coordPartial_poly hNN z z l
  have c11 := coordPartial_poly hA z z l
  have c12 := coordPartial_poly z hA.fun_neg z l
  have c22 := coordPartial_poly hB z hA l
  have c33 := coordPartial_poly hC z z l
  simp only [mul_zero, add_zero, zero_add, mul_neg, ← neg_mul] at c00 c11 c12 c22 c33
  have e22 : (fun p : Coord 4 => p 3 ^ 2 * Real.exp (2 * b 0 (p 0)) + Real.exp (2 * b 1 (p 0))) =
      fun p => Real.exp (2 * b 1 (p 0)) + p 3 ^ 2 * Real.exp (2 * b 0 (p 0)) := by
    funext p; ring
  fin_cases i <;> fin_cases j <;>
    simp only [bianchiTwo, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e22, cz, c00, c11,
      c12, c22, c33] <;>
    (fin_cases l <;> simp [metricD] <;> ring)

/-- The Christoffel symbols of the Bianchi II metric, `gam n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z k i j = Γ^k_{ij}`, in the logarithmic
rates `n = N'/N`, `aᵢ = bᵢ'`, in `κᵢ = e^(2 bᵢ) bᵢ'/N²`, and in `S = ½ e^(2 b₀ − 2 b₁)`, `T = ½ e^(2 b₀ − 2 b₂)`. -/
def gam (n a₀ a₁ a₂ κ₀ κ₁ κ₂ S T z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![n, 0, 0, 0; 0, κ₀, -z * κ₀, 0; 0, -z * κ₀, z ^ 2 * κ₀ + κ₁, 0; 0, 0, 0, κ₂]
  | 1 => !![0, a₀, z * (a₁ - a₀), 0; a₀, 0, 0, -z * S; z * (a₁ - a₀), 0, 0, z ^ 2 * S - 1 / 2;
      0, -z * S, z ^ 2 * S - 1 / 2, 0]
  | 2 => !![0, 0, a₁, 0; 0, 0, 0, -S; a₁, 0, 0, z * S; 0, -S, z * S, 0]
  | 3 => !![0, 0, 0, a₂; 0, 0, T, 0; 0, T, -2 * z * T, 0; a₂, 0, 0, 0]

/-- The symbols as functions of the point. -/
def Gam (N : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (k i j : Fin 4) (q : Coord 4) : ℝ :=
  gam (deriv N (q 0) / N (q 0)) (deriv (b 0) (q 0)) (deriv (b 1) (q 0)) (deriv (b 2) (q 0))
    (Real.exp (2 * b 0 (q 0)) * deriv (b 0) (q 0) / N (q 0) ^ 2)
    (Real.exp (2 * b 1 (q 0)) * deriv (b 1) (q 0) / N (q 0) ^ 2)
    (Real.exp (2 * b 2 (q 0)) * deriv (b 2) (q 0) / N (q 0) ^ 2)
    (Real.exp (2 * b 0 (q 0) - 2 * b 1 (q 0)) / 2) (Real.exp (2 * b 0 (q 0) - 2 * b 2 (q 0)) / 2) (q 3) k i j

/-- **The Christoffel symbols of the Bianchi II metric.** -/
theorem christoffel_bianchiTwo (hN0 : N (q 0) ≠ 0) (hN : DifferentiableAt ℝ N (q 0))
    (hb : ∀ i, DifferentiableAt ℝ (b i) (q 0)) (k i j : Fin 4) :
    christoffel (bianchiTwo N b) k i j q = Gam N b k i j q := by
  simp only [christoffel, coordPartial_bianchiTwo hN hb, inverseMetric_bianchiTwo hN0, Gam, Real.exp_sub]
  have hA := Real.exp_ne_zero (2 * b 0 (q 0))
  have hB := Real.exp_ne_zero (2 * b 1 (q 0))
  have hC := Real.exp_ne_zero (2 * b 2 (q 0))
  unfold metricD
  generalize Real.exp (2 * b 0 (q 0)) = A at hA ⊢
  generalize Real.exp (2 * b 1 (q 0)) = B at hB ⊢
  generalize Real.exp (2 * b 2 (q 0)) = C at hC ⊢
  generalize deriv (b 0) (q 0) = a₀
  generalize deriv (b 1) (q 0) = a₁
  generalize deriv (b 2) (q 0) = a₂
  generalize deriv N (q 0) = n
  generalize N (q 0) = M at hN0 ⊢
  generalize q 3 = z
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gam, Fin.sum_univ_four] <;> field_simp <;> ring

end

end RH.GravityLaw.BianchiTwo
