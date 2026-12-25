import Vendor.Whole.Dec25.RootIILimit.ThermoFirstLaw

/-!
# The mass and spin densities of a Gowdy metric are the Komar densities of its two symmetries

**Used by name.** `massDensity`, `spinDensity` (`ThermoField.lean`); `HoleEnd.mass_charge`, `HoleEnd.spin_charge`, `IsHorizonCharge`
(`ThermoHorizon.lean`); `christoffel_gowdy`, `inverseMetric_gowdy`, `gowdy_eq`, `gam`, `gmInv` (`Vendor/Whole/Dec24/GravityLaw/Gowdy/Metric.lean`);
`christoffel`, `inverseMetric` (`Defs.lean`).

**New here.**
* `komarDensity g ξ`: `2 √|det g| ∇^τ ξ^δ` for a field `ξ` with constant components, `∇^μ ξ^ν = g^{μα} Γ^ν_{αβ} ξ^β`: the `(Z, σ)`-component of the
  two-form `*dξ` that Komar's integral takes over a surface `τ = const`, `δ = const`, for any metric on four coordinates.
* **`komar_time`**, **`komar_rotation`**: for every Gowdy metric (`P`, `Q`, `λ` differentiable, no field equation) the Komar density of `∂_δ` is
  `massDensity` and that of `∂_σ` is `−spinDensity`.
* `torusBlock P Q`: `h = e^(−τ) G`, the metric of the symmetry torus. **`torusBlock_log_deriv`**: `h⁻¹ ∂_τ h` in the rows `(σ, δ)`: its `δδ` component is
  `−massDensity`, its `δσ` component `spinDensity`. `torusBlock_trace`: its trace is `−2`, so the other diagonal component is `massDensity − 2`.
* **`HoleEnd.komar_mass`**, **`HoleEnd.komar_spin`**: for the hole, `(1/8π) ∮ Komar(∂_t) = m` and `−(1/16π) ∮ Komar(∂_φ) = m a` over the horizon, `φ` of
  period `2π` (in `KerrInterior.chart` with `KerrInterior.pullback_eq_gowdy`, `δ = t`, `σ = φ`; at the inner end `m = −M`).

**Triviality check.** `komarDensity` contains neither `massDensity` nor a `1`: the `1` is half the trace of `h⁻¹ ∂_τ h`, that is the rate at which the
area `e^(−τ)` of the torus goes out. The density identities hold for every Gowdy metric and say nothing special of the hole; the hole enters in the values `m`, `m a`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open scoped Topology Matrix

variable {m a k : ℝ} {P Q lam : Coord 2 → ℝ}

/-- **The Komar density** `2 √|det g| ∇^0 ξ^3` of a field with constant components `ξ`. -/
def komarDensity (g : MetricField 4) (ξ : Fin 4 → ℝ) (p : Coord 4) : ℝ :=
  2 * √|(g p).det| * ∑ α, inverseMetric g p 0 α * ∑ β, christoffel g 3 α β p * ξ β

theorem det_gm (j : Jet) (hE : j.E ≠ 0) : (gm j).det = -(j.W * j.S ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [gm, Fin.succAbove]
  field_simp
  ring

/-- `√|det g| = e^((τ−λ)/2) e^(−2τ)`. -/
theorem sqrt_det_gowdy (P Q lam : Coord 2 → ℝ) (p : Coord 4) :
    √|(gowdy P Q lam p).det| = (jt P Q lam p).W * (jt P Q lam p).S ^ 2 := by
  have h : 0 ≤ (jt P Q lam p).W * (jt P Q lam p).S ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
  rw [gowdy_eq, det_gm _ (jt_E_ne _ _ _ _), abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h]

/-- The Komar density of a Gowdy metric: `−2 Γ^δ_{τβ} ξ^β`. -/
theorem komar_gowdy {p : Coord 4} (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p))
    (hL : DifferentiableAt ℝ lam (base p)) (ξ : Fin 4 → ℝ) :
    komarDensity (gowdy P Q lam) ξ p = massDensity P Q (base p) * ξ 3 - spinDensity P Q (base p) * ξ 2 := by
  unfold komarDensity
  rw [sqrt_det_gowdy, inverseMetric_gowdy]
  simp only [christoffel_gowdy hP hQ hL]
  have hW := jt_W_ne P Q lam p
  have hS := jt_S_ne P Q lam p
  have e : massDensity P Q (base p) = 1 + (jt P Q lam p).P0 - (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q * (jt P Q lam p).Q0 := by
    unfold massDensity; rw [Gowdy.exp_two]; rfl
  have e' : spinDensity P Q (base p) = (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q0 := by
    unfold spinDensity; rw [Gowdy.exp_two]; rfl
  rw [e, e']
  generalize jt P Q lam p = j at *
  simp [Fin.sum_univ_four, gmInv, gam]
  field_simp
  ring

/-- **The mass density is the Komar density of the time translation `∂_δ`**, for every Gowdy metric. -/
theorem komar_time {p : Coord 4} (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p))
    (hL : DifferentiableAt ℝ lam (base p)) :
    komarDensity (gowdy P Q lam) ![0, 0, 0, 1] p = massDensity P Q (base p) := by
  rw [komar_gowdy hP hQ hL]; simp

/-- **The spin density is minus the Komar density of the rotation `∂_σ`**, for every Gowdy metric. -/
theorem komar_rotation {p : Coord 4} (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p))
    (hL : DifferentiableAt ℝ lam (base p)) :
    komarDensity (gowdy P Q lam) ![0, 0, 1, 0] p = -spinDensity P Q (base p) := by
  rw [komar_gowdy hP hQ hL]; simp

/-! ## The block of the torus -/

/-- `h = e^(−τ) G`: the metric on the orbits of the two symmetries, in the basis `(∂_σ, ∂_δ)`. -/
def torusBlock (P Q : Coord 2 → ℝ) (q : Coord 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp (-q 0) * exp (P q), exp (-q 0) * (exp (P q) * Q q);
    exp (-q 0) * (exp (P q) * Q q), exp (-q 0) * (exp (P q) * Q q ^ 2 + exp (-P q))]

/-- It is the block of the Gowdy metric. -/
theorem torusBlock_eq (P Q lam : Coord 2 → ℝ) (p : Coord 4) (i j : Fin 2) :
    torusBlock P Q (base p) i j = gowdy P Q lam p (Fin.natAdd 2 i) (Fin.natAdd 2 j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- **`h⁻¹ ∂_τ h` for the torus block of every Gowdy metric**, rows and columns `(σ, δ)`: the `δδ` component is minus the mass density
and the `δσ` component is the spin density. -/
theorem torusBlock_log_deriv {q : Coord 2} (hP : DifferentiableAt ℝ P q) (hQ : DifferentiableAt ℝ Q q) :
    (torusBlock P Q q)⁻¹ * Matrix.of (fun i j => coordPartial 0 (fun r => torusBlock P Q r i j) q) =
      !![massDensity P Q q - 2, 2 * Q q * coordPartial 0 P q + coordPartial 0 Q q - exp (2 * P q) * Q q ^ 2 * coordPartial 0 Q q;
        spinDensity P Q q, -massDensity P Q q] := by
  have h0 : DifferentiableAt ℝ (fun r : Coord 2 => -r 0) q := (contDiffAt_c0 q (m := 1)).differentiableAt one_ne_zero |>.neg
  have dS : coordPartial 0 (fun r : Coord 2 => exp (-r 0)) q = -exp (-q 0) := by
    rw [coordPartial_exp h0, coordPartial_neg, coordPartial_coord]; simp
  have hS := h0.exp
  have hE := hP.exp
  have hEi := hP.fun_neg.exp
  have hEQ := hE.fun_mul hQ
  have hD : DifferentiableAt ℝ (fun r => exp (P r) * Q r ^ 2 + exp (-P r)) q := (hE.fun_mul (hQ.fun_pow 2)).fun_add hEi
  have d11 : coordPartial 0 (fun r => exp (-r 0) * exp (P r)) q = -exp (-q 0) * exp (P q) + exp (-q 0) * (exp (P q) * coordPartial 0 P q) := by
    rw [coordPartial_mul hS hE, dS, coordPartial_exp hP]
  have d12 : coordPartial 0 (fun r => exp (-r 0) * (exp (P r) * Q r)) q = -exp (-q 0) * (exp (P q) * Q q) +
      exp (-q 0) * (exp (P q) * coordPartial 0 P q * Q q + exp (P q) * coordPartial 0 Q q) := by
    rw [coordPartial_mul hS hEQ, dS, coordPartial_mul hE hQ, coordPartial_exp hP]
  have d22 : coordPartial 0 (fun r => exp (-r 0) * (exp (P r) * Q r ^ 2 + exp (-P r))) q =
      -exp (-q 0) * (exp (P q) * Q q ^ 2 + exp (-P q)) + exp (-q 0) * (exp (P q) * coordPartial 0 P q * Q q ^ 2 +
        exp (P q) * (2 * Q q * coordPartial 0 Q q) + exp (-P q) * -coordPartial 0 P q) := by
    rw [coordPartial_mul hS hD, dS, coordPartial_add (hE.fun_mul (hQ.fun_pow 2)) hEi, coordPartial_mul hE (hQ.fun_pow 2),
      coordPartial_exp hP, coordPartial_pow hQ, coordPartial_exp hP.fun_neg, coordPartial_neg]
    simp
  have hdet : torusBlock P Q q * !![exp (q 0) * (exp (P q) * Q q ^ 2 + exp (-P q)), -(exp (q 0) * (exp (P q) * Q q));
      -(exp (q 0) * (exp (P q) * Q q)), exp (q 0) * exp (P q)] = 1 := by
    have e1 : exp (-q 0) * exp (q 0) = 1 := by rw [← exp_add]; simp
    have e2 : exp (P q) * exp (-P q) = 1 := by rw [← exp_add]; simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusBlock, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination exp (P q) * exp (-P q) * e1 + e2
    · ring
    · ring
    · linear_combination exp (P q) * exp (-P q) * e1 + e2
  rw [Matrix.inv_eq_right_inv hdet]
  have e1 : exp (q 0) * exp (-q 0) = 1 := by rw [← exp_add]; simp
  have hx : exp (-P q) = (exp (P q))⁻¹ := exp_neg _
  have hx0 := exp_ne_zero (P q)
  have hy : exp (-q 0) = (exp (q 0))⁻¹ := exp_neg _
  have hy0 := exp_ne_zero (q 0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [torusBlock, massDensity, spinDensity, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, d11, d12, d22, Gowdy.exp_two, hx, hy] <;>
    field_simp <;> ring

/-- The trace of `h⁻¹ ∂_τ h` is `−2`: the area of the torus is `e^(−τ)`. The `1` in the mass density is half of it. -/
theorem torusBlock_trace {q : Coord 2} (hP : DifferentiableAt ℝ P q) (hQ : DifferentiableAt ℝ Q q) :
    ((torusBlock P Q q)⁻¹ * Matrix.of (fun i j => coordPartial 0 (fun r => torusBlock P Q r i j) q)).trace = -2 := by
  rw [torusBlock_log_deriv hP hQ, Matrix.trace_fin_two]; simp; ring

/-! ## The hole -/

theorem IsHorizonCharge.congr {f g : Coord 2 → ℝ} {c : ℝ} (h : IsHorizonCharge k f c) (hfg : ∀ q ∈ wedge k, f q = g q) :
    IsHorizonCharge k g c := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L, fun z h0 hz => (h1 z h0 hz).congr' ?_, h2⟩
  filter_upwards [eventually_segment hz] with t ht
  refine intervalIntegral.integral_congr fun s hs => hfg _ (ht s ?_)
  rwa [uIcc_of_le (by linarith)] at hs

theorem IsHorizonCharge.const_mul {f : Coord 2 → ℝ} {c : ℝ} (h : IsHorizonCharge k f c) (b : ℝ) :
    IsHorizonCharge k (fun q => b * f q) (b * c) := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨fun z => b * L z, fun z h0 hz => ((h1 z h0 hz).const_mul b).congr fun t => (intervalIntegral.integral_const_mul _ _).symm,
    h2.const_mul b⟩

/-- **The mass of the hole is the Komar integral of the time translation over the horizon**: `(1/8π) ∮ = m`; the factor `2π` is the integral over
the angle `σ = φ`. -/
theorem HoleEnd.komar_mass (h : HoleEnd m a k) (σ δ : ℝ) :
    IsHorizonCharge k (fun q => 1 / (8 * π) * (2 * π * komarDensity (gowdy (kerrP m a k) (kerrQ m a k) (kerrLam m a k)) ![0, 0, 0, 1]
      ![q 0, q 1, σ, δ])) m := by
  have hp := pi_pos.ne'
  have h1 := (h.mass_charge.2.const_mul (1 / 4))
  rw [show 1 / 4 * (4 * m) = m by ring] at h1
  refine h1.congr fun q hq => ?_
  have hb : base (![q 0, q 1, σ, δ] : Coord 4) = q := by ext i; fin_cases i <;> rfl
  rw [komar_time (by rw [hb]; exact (h.contDiffAt_P hq (n := 1)).differentiableAt one_ne_zero)
    (by rw [hb]; exact (h.contDiffAt_Q hq (n := 1)).differentiableAt one_ne_zero)
    (by rw [hb]; exact (h.contDiffAt_lam hq (n := 1)).differentiableAt one_ne_zero), hb]
  field_simp
  ring

/-- **The angular momentum is the Komar integral of the rotation over the horizon**: `−(1/16π) ∮ = m a`. -/
theorem HoleEnd.komar_spin (h : HoleEnd m a k) (σ δ : ℝ) :
    IsHorizonCharge k (fun q => -(1 / (16 * π)) * (2 * π * komarDensity (gowdy (kerrP m a k) (kerrQ m a k) (kerrLam m a k)) ![0, 0, 1, 0]
      ![q 0, q 1, σ, δ])) (m * a) := by
  have hp := pi_pos.ne'
  have h1 := (h.spin_charge.2.const_mul (1 / 8))
  rw [show 1 / 8 * (8 * (m * a)) = m * a by ring] at h1
  refine h1.congr fun q hq => ?_
  have hb : base (![q 0, q 1, σ, δ] : Coord 4) = q := by ext i; fin_cases i <;> rfl
  rw [komar_rotation (by rw [hb]; exact (h.contDiffAt_P hq (n := 1)).differentiableAt one_ne_zero)
    (by rw [hb]; exact (h.contDiffAt_Q hq (n := 1)).differentiableAt one_ne_zero)
    (by rw [hb]; exact (h.contDiffAt_lam hq (n := 1)).differentiableAt one_ne_zero), hb]
  field_simp
  ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.komar_gowdy
#print axioms RH.GravityLaw.RootIILimit.komar_time
#print axioms RH.GravityLaw.RootIILimit.komar_rotation
#print axioms RH.GravityLaw.RootIILimit.torusBlock_eq
#print axioms RH.GravityLaw.RootIILimit.torusBlock_log_deriv
#print axioms RH.GravityLaw.RootIILimit.torusBlock_trace
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.komar_mass
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.komar_spin
