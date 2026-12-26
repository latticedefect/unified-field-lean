import Vendor.Whole.Dec26.DiracTwistor.YanoKerr

/-!
# The electron's operator commutes with Dirac's operator

Tom, 2026-12-26: "Build it from Z's imaginary part and tie its constant to Carter's".

* `opD0`, `opD1`, `opLm`, `opLp`: two operators in `r` and two in `θ`. **`op1_comm`**: an operator in `r` and one in `θ` commute. `dirac_rows`, `hole_rows`: Dirac's operator and `holeOp` are made of the four.
* **`hole_forms`**: each component of `holeOp Ψ` is `±i` times one half of the component of Dirac's operator, plus `±a cos θ` or `±i r` times Dirac's own.
* **`holeOp_commutes`**: so on every spinor field with two continuous derivatives the two operators commute, for every mass and spin of the hole.

**What it teaches.** Why there is a hidden constant for the electron: Dirac's operator is an `r` half and a `θ` half over `ρ = r − i a cos θ`, and the operator is the same two halves weighed with the two parts of
`ρ`, `a cos θ` and `r`. The weights add up to `ρ` again, and what is left is that `r` and `θ` do not disturb each other.

**Triviality check.** The commutation is of second order in the derivatives, on all fields and not on separated ones. It is known in general for such forms (Carter and McLenaghan); the proof here is for Kerr.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic

variable {M a : ℝ} {q : Coord 4}

/-! ## Operators in `r` and operators in `θ` -/

/-- A first-order operator with coefficients that depend on the coordinate `j` alone. -/
def op1 (j : Fin 4) (α : ℝ → Fin 4 → ℂ) (α₀ : ℝ → ℂ) (f : Coord 4 → ℂ) (q : Coord 4) : ℂ := ∑ m, α (q j) m * coordPartial m f q + α₀ (q j) * f q

theorem op1_congr {j : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} {f h : Coord 4 → ℂ} (e : f =ᶠ[𝓝 q] h) : op1 j α α₀ f q = op1 j α α₀ h q := by
  have h1 : ∀ m, coordPartial m f q = coordPartial m h q := fun m => by unfold coordPartial; rw [e.fderiv_eq]
  simp only [op1, h1, e.self_of_nhds]

theorem op1_add {j : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} {f h : Coord 4 → ℂ} (hf : DifferentiableAt ℝ f q) (hh : DifferentiableAt ℝ h q) :
    op1 j α α₀ (fun x => f x + h x) q = op1 j α α₀ f q + op1 j α α₀ h q := by
  have h1 : ∀ m, coordPartial m (fun x => f x + h x) q = coordPartial m f q + coordPartial m h q := fun m => by
    unfold coordPartial; rw [fderiv_fun_add hf hh]; rfl
  simp only [op1, h1, Fin.sum_univ_four]; ring

/-- A function of another coordinate `k` passes through, when the operator does not differentiate along `k`. -/
theorem op1_mul {j k : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} (hα : ∀ x, α x k = 0) {c : ℝ → ℂ} {f : Coord 4 → ℂ} (hc : DifferentiableAt ℝ c (q k)) (hf : DifferentiableAt ℝ f q) :
    op1 j α α₀ (fun x => c (x k) * f x) q = c (q k) * op1 j α α₀ f q := by
  have hcq : DifferentiableAt ℝ (fun x : Coord 4 => c (x k)) q := RH.GravityLaw.KerrWave.differentiableAt_coord k hc
  have h1 : ∀ m, α (q j) m * coordPartial m (fun x => c (x k) * f x) q = α (q j) m * (c (q k) * coordPartial m f q) := fun m => by
    rw [coordPartial_mulC' hcq hf]
    by_cases hm : m = k
    · subst hm; rw [hα]; ring
    · have : coordPartial m (fun x : Coord 4 => c (x k)) q = 0 := by
        rw [Calculus.coordPartial_eq_deriv_update hcq]
        simp [Function.update_of_ne (Ne.symm hm)]
      rw [this]; ring
  simp only [op1, h1, Fin.sum_univ_four]; ring

theorem op1_const {j : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} (c : ℂ) {f : Coord 4 → ℂ} (hf : DifferentiableAt ℝ f q) : op1 j α α₀ (fun x => c * f x) q = c * op1 j α α₀ f q := by
  have h1 : ∀ m, coordPartial m (fun x => c * f x) q = c * coordPartial m f q := fun m => by
    unfold coordPartial; rw [fderiv_const_mul hf]; rfl
  simp only [op1, h1, Fin.sum_univ_four]; ring

theorem diff_op1 {j : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} (hα : ∀ m, DifferentiableAt ℝ (fun x => α x m) (q j)) (h0 : DifferentiableAt ℝ α₀ (q j)) {f : Coord 4 → ℂ}
    (hf : ContDiffAt ℝ 2 f q) : DifferentiableAt ℝ (op1 j α α₀ f) q := by
  unfold op1
  refine DifferentiableAt.fun_add (DifferentiableAt.fun_sum fun m _ => ?_) ?_
  · exact (RH.GravityLaw.KerrWave.differentiableAt_coord j (hα m)).fun_mul ((Calculus.contDiffAt_coordPartial hf (m := 1) (by norm_num) m).differentiableAt one_ne_zero)
  · exact (RH.GravityLaw.KerrWave.differentiableAt_coord j h0).fun_mul (hf.differentiableAt two_ne_zero)

/-- **An operator in `r` and an operator in `θ` commute.** -/
theorem op1_comm {j k : Fin 4} {α β : ℝ → Fin 4 → ℂ} {α₀ β₀ : ℝ → ℂ} (hα : ∀ m, DifferentiableAt ℝ (fun x => α x m) (q j)) (h0 : DifferentiableAt ℝ α₀ (q j))
    (hβ : ∀ m, DifferentiableAt ℝ (fun x => β x m) (q k)) (h0' : DifferentiableAt ℝ β₀ (q k)) (hαk : ∀ x, α x k = 0) (hβj : ∀ x, β x j = 0) {f : Coord 4 → ℂ}
    (hf : ContDiffAt ℝ 2 f q) : op1 j α α₀ (op1 k β β₀ f) q = op1 k β β₀ (op1 j α α₀ f) q := by
  have hd : ∀ m, DifferentiableAt ℝ (coordPartial m f) q := fun m => (Calculus.contDiffAt_coordPartial hf (m := 1) (by norm_num) m).differentiableAt one_ne_zero
  have hf1 := hf.differentiableAt two_ne_zero
  -- each term by itself
  have key : ∀ {j k : Fin 4} {α β : ℝ → Fin 4 → ℂ} {α₀ β₀ : ℝ → ℂ}, (∀ m, DifferentiableAt ℝ (fun x => β x m) (q k)) → DifferentiableAt ℝ β₀ (q k) → (∀ x, α x k = 0) →
      op1 j α α₀ (op1 k β β₀ f) q = ∑ m, β (q k) m * op1 j α α₀ (coordPartial m f) q + β₀ (q k) * op1 j α α₀ f q := by
    intro j k α β α₀ β₀ hβ h0' hαk
    have d : ∀ m, DifferentiableAt ℝ (fun x : Coord 4 => β (x k) m * coordPartial m f x) q := fun m =>
      (RH.GravityLaw.KerrWave.differentiableAt_coord k (hβ m)).fun_mul (hd m)
    have d0 : DifferentiableAt ℝ (fun x : Coord 4 => β₀ (x k) * f x) q := (RH.GravityLaw.KerrWave.differentiableAt_coord k h0').fun_mul hf1
    have e : op1 k β β₀ f = fun x => ((β (x k) 0 * coordPartial 0 f x + β (x k) 1 * coordPartial 1 f x) + β (x k) 2 * coordPartial 2 f x) + β (x k) 3 * coordPartial 3 f x + β₀ (x k) * f x := by
      funext x; simp only [op1, Fin.sum_univ_four]
    rw [e, op1_add ((((d 0).fun_add (d 1)).fun_add (d 2)).fun_add (d 3)) d0, op1_add (((d 0).fun_add (d 1)).fun_add (d 2)) (d 3), op1_add ((d 0).fun_add (d 1)) (d 2), op1_add (d 0) (d 1),
      op1_mul (c := fun x => β x 0) hαk (hβ 0) (hd 0), op1_mul (c := fun x => β x 1) hαk (hβ 1) (hd 1), op1_mul (c := fun x => β x 2) hαk (hβ 2) (hd 2),
      op1_mul (c := fun x => β x 3) hαk (hβ 3) (hd 3), op1_mul (c := β₀) hαk h0' hf1, Fin.sum_univ_four]
  have hs : ∀ m n, coordPartial n (coordPartial m f) q = coordPartial m (coordPartial n f) q := fun m n => Calculus.coordPartial_comm hf n m
  rw [key hβ h0' hαk, key hα h0 hβj]
  simp only [op1, Fin.sum_univ_four, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  ring

/-! ## Dirac's operator and the twistor's, in these terms -/

/-- `𝒟₀`, along the outgoing light. -/
def opD0 (M a : ℝ) : (Coord 4 → ℂ) → Coord 4 → ℂ := op1 1 (fun r => ![((r : ℂ) ^ 2 + (a : ℂ) ^ 2) / (Del M a r : ℝ), 1, 0, a / (Del M a r : ℝ)]) fun _ => 0
/-- `𝒟₁`, along the ingoing light. -/
def opD1 (M a : ℝ) : (Coord 4 → ℂ) → Coord 4 → ℂ := op1 1 (fun r => ![-((r : ℂ) ^ 2 + (a : ℂ) ^ 2), (Del M a r : ℝ), 0, -a]) fun r => r - M
/-- `ℒ₋`. -/
def opLm (a : ℝ) : (Coord 4 → ℂ) → Coord 4 → ℂ :=
  op1 2 (fun θ => ![-(Complex.I * a * (Real.sin θ : ℝ)), 0, 1, -(Complex.I / (Real.sin θ : ℝ))]) fun θ => (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))
/-- `ℒ₊`. -/
def opLp (a : ℝ) : (Coord 4 → ℂ) → Coord 4 → ℂ :=
  op1 2 (fun θ => ![Complex.I * a * (Real.sin θ : ℝ), 0, 1, Complex.I / (Real.sin θ : ℝ)]) fun θ => (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))

section Letters

variable {M a r s c S D R Q i p0 p1 p2 p3 p z0 z1 z2 z3 z : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem lrow0 : S * (-((r ^ 2 + a ^ 2) / S * p0 + -(D / S) * p1 + a / S * p3) + (-(i * a * s / R) * z0 + 1 / R * z2 + -(i / (s * R)) * z3) + (r - M) / S * p +
      i * (3 * c ^ 2 * a - i * r * c - 2 * a) / (2 * s * S) * z) =
    (-(r ^ 2 + a ^ 2) * p0 + D * p1 + -a * p3 + (r - M) * p) + (-(i * a * s) * (Q * z0) + (-(i * a * s) * z + Q * z2) + -(i / s) * (Q * z3) + c / (2 * s) * (Q * z)) := by
  rw [hS]; field_simp; redd

theorem lrow1 : Q * (-((r ^ 2 + a ^ 2) / D * z0 + z1 + a / D * z3) + (i * a * s / Q * p0 + 1 / Q * p2 + i / (s * Q) * p3) + c / (2 * s * Q) * p + -(1 / Q) * z) =
    -((r ^ 2 + a ^ 2) / D * (Q * z0) + (z + Q * z1) + a / D * (Q * z3)) + (i * a * s * p0 + p2 + i / s * p3 + c / (2 * s) * p) := by
  field_simp; redd

theorem lrow2 : R * (((r ^ 2 + a ^ 2) / D * z0 + z1 + a / D * z3) + (-(i * a * s / R) * p0 + 1 / R * p2 + -(i / (s * R)) * p3) + 1 / R * z + c / (2 * s * R) * p) =
    ((r ^ 2 + a ^ 2) / D * (R * z0) + (z + R * z1) + a / D * (R * z3)) + (-(i * a * s) * p0 + p2 + -(i / s) * p3 + c / (2 * s) * p) := by
  field_simp; redd

theorem lrow3 : S * (((r ^ 2 + a ^ 2) / S * p0 + -(D / S) * p1 + a / S * p3) + (i * a * s / Q * z0 + 1 / Q * z2 + i / (s * Q) * z3) +
      -(i * (3 * c ^ 2 * a + i * r * c - 2 * a) / (2 * s * S)) * z + -((r - M) / S) * p) =
    -(-(r ^ 2 + a ^ 2) * p0 + D * p1 + -a * p3 + (r - M) * p) + (i * a * s * (R * z0) + (i * a * s * z + R * z2) + i / s * (R * z3) + c / (2 * s) * (R * z)) := by
  rw [hS]; field_simp; redd

theorem mrow0 : S * (-(a * c) * -((r ^ 2 + a ^ 2) / S * p0 + -(D / S) * p1 + a / S * p3) + -(i * r) * (-(i * a * s / R) * z0 + 1 / R * z2 + -(i / (s * R)) * z3) +
      -(a * c * (r - M) / S) * p + (-(a * r * s / S) - i * r * c / (2 * s * R)) * z) =
    -i * (-(i * a * c) * (-(r ^ 2 + a ^ 2) * p0 + D * p1 + -a * p3 + (r - M) * p) +
      r * (-(i * a * s) * (Q * z0) + (-(i * a * s) * z + Q * z2) + -(i / s) * (Q * z3) + c / (2 * s) * (Q * z))) := by
  rw [hS]; field_simp; redd

theorem mrow1 : Q * (a * c * -((r ^ 2 + a ^ 2) / D * z0 + z1 + a / D * z3) + i * r * (i * a * s / Q * p0 + 1 / Q * p2 + i / (s * Q) * p3) + i * r * c / (2 * s * Q) * p + -(a * c / Q) * z) =
    i * (i * a * c * ((r ^ 2 + a ^ 2) / D * (Q * z0) + (z + Q * z1) + a / D * (Q * z3)) + r * (i * a * s * p0 + p2 + i / s * p3 + c / (2 * s) * p)) := by
  field_simp; redd

theorem mrow2 : R * -(a * c * ((r ^ 2 + a ^ 2) / D * z0 + z1 + a / D * z3) + -(i * r) * (-(i * a * s / R) * p0 + 1 / R * p2 + -(i / (s * R)) * p3) + a * c / R * z +
      -(i * r * c / (2 * s * R)) * p) =
    i * (i * a * c * ((r ^ 2 + a ^ 2) / D * (R * z0) + (z + R * z1) + a / D * (R * z3)) + r * (-(i * a * s) * p0 + p2 + -(i / s) * p3 + c / (2 * s) * p)) := by
  field_simp; redd

theorem mrow3 : S * -(-(a * c) * ((r ^ 2 + a ^ 2) / S * p0 + -(D / S) * p1 + a / S * p3) + i * r * (i * a * s / Q * z0 + 1 / Q * z2 + i / (s * Q) * z3) +
      (-(a * r * s / S) + i * r * c / (2 * s * Q)) * z + a * c * (r - M) / S * p) =
    -i * (-(i * a * c) * (-(r ^ 2 + a ^ 2) * p0 + D * p1 + -a * p3 + (r - M) * p) +
      r * (i * a * s * (R * z0) + (i * a * s * z + R * z2) + i / s * (R * z3) + c / (2 * s) * (R * z))) := by
  rw [hS]; field_simp; redd

end Letters

/-- The partials of `ρ f` and `ρ̄ f`. -/
theorem coordPartial_rho_mul {f : Coord 4 → ℂ} (hf : DifferentiableAt ℝ f q) (m : Fin 4) :
    coordPartial m (fun x => rhoC a x * f x) q = ![0, 1, Complex.I * a * (Real.sin (q 2) : ℝ), 0] m * f q + rhoC a q * coordPartial m f q ∧
    coordPartial m (fun x => rhoB a x * f x) q = ![0, 1, -(Complex.I * a * (Real.sin (q 2) : ℝ)), 0] m * f q + rhoB a q * coordPartial m f q := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 (q 1) := by simpa using (hasDerivAt_id' (q 1)).ofReal_comp
  have hc : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) (-Real.sin (q 2)) (q 2) := by simpa using (Real.hasDerivAt_cos (q 2)).ofReal_comp
  have h1 : coordPartial m (rhoC a) q = ![0, 1, Complex.I * a * (Real.sin (q 2) : ℝ), 0] m := coordPartial_rθC (F := fun r θ => (r - Complex.I * a * (Real.cos θ : ℝ) : ℂ)) (diff_rho a q).1
    (hx.sub_const _) (((hc.const_mul (Complex.I * a)).const_sub ((q 1 : ℝ) : ℂ)).congr_deriv (by ring)) m
  have h2 : coordPartial m (rhoB a) q = ![0, 1, -(Complex.I * a * (Real.sin (q 2) : ℝ)), 0] m := coordPartial_rθC (F := fun r θ => (r + Complex.I * a * (Real.cos θ : ℝ) : ℂ)) (diff_rho a q).2
    (hx.add_const _) (((hc.const_mul (Complex.I * a)).const_add ((q 1 : ℝ) : ℂ)).congr_deriv (by ring)) m
  exact ⟨by rw [coordPartial_mulC' (diff_rho a q).1 hf, h1], by rw [coordPartial_mulC' (diff_rho a q).2 hf, h2]⟩

/-- **Dirac's operator in terms of the four**, for every spinor field. -/
theorem dirac_rows (hq : q ∈ kerrDomain M a) {Ψ : Coord 4 → Fin 4 → ℂ} (hΨ : ∀ s, DifferentiableAt ℝ (fun x => Ψ x s) q) :
    (Sig a (q 1) (q 2) : ℝ) * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 0 = opD1 M a (fun x => Ψ x 2) q + opLm a (fun x => rhoB a x * Ψ x 3) q ∧
    rhoB a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 1 = -opD0 M a (fun x => rhoB a x * Ψ x 3) q + opLp a (fun x => Ψ x 2) q ∧
    rhoC a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 2 = opD0 M a (fun x => rhoC a x * Ψ x 0) q + opLm a (fun x => Ψ x 1) q ∧
    (Sig a (q 1) (q 2) : ℝ) * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 3 = -opD1 M a (fun x => Ψ x 1) q + opLp a (fun x => rhoC a x * Ψ x 0) q := by
  have L := letters hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dirac_kerr hq] <;>
    simp only [gam4, tC, frameD, kerrFrame, eC, opD0, opD1, opLm, opLp, op1, (coordPartial_rho_mul (a := a) (hΨ _) _).1, (coordPartial_rho_mul (a := a) (hΨ _) _).2, Fin.sum_univ_four, of_apply,
      cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', zero_mul, add_zero, zero_add, one_mul, neg_mul, mul_zero]
  · have := lrow0 (p0 := coordPartial 0 (fun x => Ψ x 2) q) (p1 := coordPartial 1 (fun x => Ψ x 2) q) (p3 := coordPartial 3 (fun x => Ψ x 2) q) (p := Ψ q 2)
      (z0 := coordPartial 0 (fun x => Ψ x 3) q) (z2 := coordPartial 2 (fun x => Ψ x 3) q) (z3 := coordPartial 3 (fun x => Ψ x 3) q) (z := Ψ q 3)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := lrow1 (p0 := coordPartial 0 (fun x => Ψ x 2) q) (p2 := coordPartial 2 (fun x => Ψ x 2) q) (p3 := coordPartial 3 (fun x => Ψ x 2) q) (p := Ψ q 2)
      (z0 := coordPartial 0 (fun x => Ψ x 3) q) (z1 := coordPartial 1 (fun x => Ψ x 3) q) (z3 := coordPartial 3 (fun x => Ψ x 3) q) (z := Ψ q 3)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := lrow2 (p0 := coordPartial 0 (fun x => Ψ x 1) q) (p2 := coordPartial 2 (fun x => Ψ x 1) q) (p3 := coordPartial 3 (fun x => Ψ x 1) q) (p := Ψ q 1)
      (z0 := coordPartial 0 (fun x => Ψ x 0) q) (z1 := coordPartial 1 (fun x => Ψ x 0) q) (z3 := coordPartial 3 (fun x => Ψ x 0) q) (z := Ψ q 0)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := lrow3 (p0 := coordPartial 0 (fun x => Ψ x 1) q) (p1 := coordPartial 1 (fun x => Ψ x 1) q) (p3 := coordPartial 3 (fun x => Ψ x 1) q) (p := Ψ q 1)
      (z0 := coordPartial 0 (fun x => Ψ x 0) q) (z2 := coordPartial 2 (fun x => Ψ x 0) q) (z3 := coordPartial 3 (fun x => Ψ x 0) q) (z := Ψ q 0)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this

/-- The operator of the twistor's imaginary part in terms of the four. -/
theorem hole_rows (hq : q ∈ kerrDomain M a) {Ψ : Coord 4 → Fin 4 → ℂ} (hΨ : ∀ s, DifferentiableAt ℝ (fun x => Ψ x s) q) :
    (Sig a (q 1) (q 2) : ℝ) * holeOp M a Ψ q 0 =
      -Complex.I * (-(Complex.I * a * (Real.cos (q 2) : ℝ)) * opD1 M a (fun x => Ψ x 2) q + q 1 * opLm a (fun x => rhoB a x * Ψ x 3) q) ∧
    rhoB a q * holeOp M a Ψ q 1 = Complex.I * (Complex.I * a * (Real.cos (q 2) : ℝ) * opD0 M a (fun x => rhoB a x * Ψ x 3) q + q 1 * opLp a (fun x => Ψ x 2) q) ∧
    rhoC a q * holeOp M a Ψ q 2 = Complex.I * (Complex.I * a * (Real.cos (q 2) : ℝ) * opD0 M a (fun x => rhoC a x * Ψ x 0) q + q 1 * opLm a (fun x => Ψ x 1) q) ∧
    (Sig a (q 1) (q 2) : ℝ) * holeOp M a Ψ q 3 =
      -Complex.I * (-(Complex.I * a * (Real.cos (q 2) : ℝ)) * opD1 M a (fun x => Ψ x 1) q + q 1 * opLp a (fun x => rhoC a x * Ψ x 0) q) := by
  have L := letters hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [holeOp_eq hq] <;>
    simp only [gam4, kC, phiC, hand, frameD, kerrFrame, eC, opD0, opD1, opLm, opLp, op1, (coordPartial_rho_mul (a := a) (hΨ _) _).1, (coordPartial_rho_mul (a := a) (hΨ _) _).2,
      Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', zero_mul, add_zero, zero_add, one_mul, neg_mul, mul_zero]
  · have := mrow0 (p0 := coordPartial 0 (fun x => Ψ x 2) q) (p1 := coordPartial 1 (fun x => Ψ x 2) q) (p3 := coordPartial 3 (fun x => Ψ x 2) q) (p := Ψ q 2)
      (z0 := coordPartial 0 (fun x => Ψ x 3) q) (z2 := coordPartial 2 (fun x => Ψ x 3) q) (z3 := coordPartial 3 (fun x => Ψ x 3) q) (z := Ψ q 3)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := mrow1 (p0 := coordPartial 0 (fun x => Ψ x 2) q) (p2 := coordPartial 2 (fun x => Ψ x 2) q) (p3 := coordPartial 3 (fun x => Ψ x 2) q) (p := Ψ q 2)
      (z0 := coordPartial 0 (fun x => Ψ x 3) q) (z1 := coordPartial 1 (fun x => Ψ x 3) q) (z3 := coordPartial 3 (fun x => Ψ x 3) q) (z := Ψ q 3)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := mrow2 (p0 := coordPartial 0 (fun x => Ψ x 1) q) (p2 := coordPartial 2 (fun x => Ψ x 1) q) (p3 := coordPartial 3 (fun x => Ψ x 1) q) (p := Ψ q 1)
      (z0 := coordPartial 0 (fun x => Ψ x 0) q) (z1 := coordPartial 1 (fun x => Ψ x 0) q) (z3 := coordPartial 3 (fun x => Ψ x 0) q) (z := Ψ q 0)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this
  · have := mrow3 (p0 := coordPartial 0 (fun x => Ψ x 1) q) (p1 := coordPartial 1 (fun x => Ψ x 1) q) (p3 := coordPartial 3 (fun x => Ψ x 1) q) (p := Ψ q 1)
      (z0 := coordPartial 0 (fun x => Ψ x 0) q) (z2 := coordPartial 2 (fun x => Ψ x 0) q) (z3 := coordPartial 3 (fun x => Ψ x 0) q) (z := Ψ q 0)
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    linear_combination this

/-- **Each component of the operator is `i` times one half of Dirac's, plus `r` or `a cos θ` times Dirac's own.** -/
theorem hole_forms (hq : q ∈ kerrDomain M a) {Ψ : Coord 4 → Fin 4 → ℂ} (hΨ : ∀ s, DifferentiableAt ℝ (fun x => Ψ x s) q) :
    (rhoC a q * holeOp M a Ψ q 0 = -Complex.I * opLm a (fun x => rhoB a x * Ψ x 3) q + -(a * (Real.cos (q 2) : ℝ)) * (rhoC a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 0) ∧
      rhoC a q * holeOp M a Ψ q 0 = Complex.I * opD1 M a (fun x => Ψ x 2) q + -(Complex.I * q 1) * (rhoC a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 0)) ∧
    (holeOp M a Ψ q 1 = Complex.I * opLp a (fun x => Ψ x 2) q + a * (Real.cos (q 2) : ℝ) * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 1 ∧
      holeOp M a Ψ q 1 = Complex.I * opD0 M a (fun x => rhoB a x * Ψ x 3) q + Complex.I * q 1 * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 1) ∧
    (holeOp M a Ψ q 2 = Complex.I * opLm a (fun x => Ψ x 1) q + -(a * (Real.cos (q 2) : ℝ)) * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 2 ∧
      holeOp M a Ψ q 2 = -Complex.I * opD0 M a (fun x => rhoC a x * Ψ x 0) q + Complex.I * q 1 * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 2) ∧
    (rhoB a q * holeOp M a Ψ q 3 = -Complex.I * opLp a (fun x => rhoC a x * Ψ x 0) q + a * (Real.cos (q 2) : ℝ) * (rhoB a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 3) ∧
      rhoB a q * holeOp M a Ψ q 3 = -Complex.I * opD1 M a (fun x => Ψ x 1) q + -(Complex.I * q 1) * (rhoB a q * dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 3)) := by
  have L := letters hq
  have hR := L.R0
  have hQ := L.Q0
  obtain ⟨d0, d1, d2, d3⟩ := dirac_rows hq hΨ
  obtain ⟨m0, m1, m2, m3⟩ := hole_rows hq hΨ
  rw [rho_mul] at d0 d3 m0 m3
  have eR : rhoC a q = q 1 - Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  have eQ : rhoB a q = q 1 + Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  have hI := Complex.I_sq
  generalize dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 0 = e0 at *
  generalize dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 1 = e1 at *
  generalize dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 2 = e2 at *
  generalize dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q 3 = e3 at *
  generalize holeOp M a Ψ q 0 = h0 at *
  generalize holeOp M a Ψ q 1 = h1 at *
  generalize holeOp M a Ψ q 2 = h2 at *
  generalize holeOp M a Ψ q 3 = h3 at *
  generalize opD1 M a (fun x => Ψ x 2) q = A at *
  generalize opLm a (fun x => rhoB a x * Ψ x 3) q = B at *
  generalize opD0 M a (fun x => rhoB a x * Ψ x 3) q = A' at *
  generalize opLp a (fun x => Ψ x 2) q = B' at *
  generalize opD0 M a (fun x => rhoC a x * Ψ x 0) q = F at *
  generalize opLm a (fun x => Ψ x 1) q = G at *
  generalize opD1 M a (fun x => Ψ x 1) q = P at *
  generalize opLp a (fun x => rhoC a x * Ψ x 0) q = T at *
  generalize ((Real.cos (q 2) : ℝ) : ℂ) = c at *
  generalize ((q 1 : ℝ) : ℂ) = r at *
  generalize rhoC a q = R at *
  generalize rhoB a q = Q at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply mul_left_cancel₀ hQ; linear_combination m0 + a * c * d0 + Complex.I * B * eQ + (a * c * (A + B)) * hI
  · apply mul_left_cancel₀ hQ; linear_combination m0 + Complex.I * r * d0 - Complex.I * A * eQ
  · apply mul_left_cancel₀ hQ; linear_combination m1 - a * c * d1 - Complex.I * B' * eQ + (a * c * (A' - B')) * hI
  · apply mul_left_cancel₀ hQ; linear_combination m1 - Complex.I * r * d1 - Complex.I * A' * eQ
  · apply mul_left_cancel₀ hR; linear_combination m2 + a * c * d2 - Complex.I * G * eR + (a * c * (F + G)) * hI
  · apply mul_left_cancel₀ hR; linear_combination m2 - Complex.I * r * d2 + Complex.I * F * eR
  · apply mul_left_cancel₀ hR; linear_combination m3 - a * c * d3 + Complex.I * T * eR + (a * c * (P - T)) * hI
  · apply mul_left_cancel₀ hR; linear_combination m3 + Complex.I * r * d3 + Complex.I * P * eR

/-! ## The commutation -/

theorem contDiff_rho (a : ℝ) : ContDiff ℝ 2 (rhoC a) ∧ ContDiff ℝ 2 (rhoB a) := by
  have h1 : ContDiff ℝ 2 (fun x : Coord 4 => ((x 1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 4))
  have hc : ContDiff ℝ 2 (fun x : Coord 4 => ((Real.cos (x 2) : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ (2 : Fin 4)))
  exact ⟨h1.sub (contDiff_const.mul hc), h1.add (contDiff_const.mul hc)⟩

section Coefficients

variable (hq : q ∈ kerrDomain M a)
include hq

theorem coefD : (∀ m, DifferentiableAt ℝ (fun r : ℝ => (![((r : ℂ) ^ 2 + (a : ℂ) ^ 2) / (Del M a r : ℝ), 1, 0, a / (Del M a r : ℝ)] : Fin 4 → ℂ) m) (q 1)) ∧
    ∀ m, DifferentiableAt ℝ (fun r : ℝ => (![-((r : ℂ) ^ 2 + (a : ℂ) ^ 2), (Del M a r : ℝ), 0, -a] : Fin 4 → ℂ) m) (q 1) := by
  have L := letters hq
  have hx : DifferentiableAt ℝ (fun r : ℝ => (r : ℂ)) (q 1) := (Complex.ofRealCLM.differentiableAt)
  have hn : DifferentiableAt ℝ (fun r : ℝ => (r : ℂ) ^ 2 + (a : ℂ) ^ 2) (q 1) := (hx.fun_pow 2).add_const _
  have hD : DifferentiableAt ℝ (fun r : ℝ => ((Del M a r : ℝ) : ℂ)) (q 1) := (hasDerivAt_Del M a (q 1)).ofReal_comp.differentiableAt
  have hDi := hD.fun_inv L.D0
  constructor
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val, cons_val_zero, cons_val_one, div_eq_mul_inv]
    · exact hn.fun_mul hDi
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact hDi.const_mul _
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val, cons_val_zero, cons_val_one]
    · exact hn.fun_neg
    · exact hD
    · exact differentiableAt_const _
    · exact differentiableAt_const _

theorem coefL : (∀ m, DifferentiableAt ℝ (fun θ : ℝ => (![-(Complex.I * a * (Real.sin θ : ℝ)), 0, 1, -(Complex.I / (Real.sin θ : ℝ))] : Fin 4 → ℂ) m) (q 2)) ∧
    (∀ m, DifferentiableAt ℝ (fun θ : ℝ => (![Complex.I * a * (Real.sin θ : ℝ), 0, 1, Complex.I / (Real.sin θ : ℝ)] : Fin 4 → ℂ) m) (q 2)) ∧
    DifferentiableAt ℝ (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) / (2 * (Real.sin θ : ℝ))) (q 2) := by
  have L := letters hq
  have hs : DifferentiableAt ℝ (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) (q 2) := (Real.hasDerivAt_sin (q 2)).ofReal_comp.differentiableAt
  have hc : DifferentiableAt ℝ (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) (q 2) := (Real.hasDerivAt_cos (q 2)).ofReal_comp.differentiableAt
  have hsi := hs.fun_inv L.s0
  refine ⟨?_, ?_, ?_⟩
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val, cons_val_zero, cons_val_one, div_eq_mul_inv]
    · exact (hs.const_mul _).fun_neg
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (hsi.const_mul _).fun_neg
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val, cons_val_zero, cons_val_one, div_eq_mul_inv]
    · exact hs.const_mul _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact hsi.const_mul _
  · simp only [div_eq_mul_inv]
    exact hc.fun_mul ((hs.const_mul 2).fun_inv (mul_ne_zero two_ne_zero L.s0))

end Coefficients

/-- An operator on `c f + h(x_k) e`, when it does not differentiate along `k`. -/
theorem op1_form {j k : Fin 4} {α : ℝ → Fin 4 → ℂ} {α₀ : ℝ → ℂ} (hα : ∀ x, α x k = 0) {φ f e : Coord 4 → ℂ} {c : ℂ} {h : ℝ → ℂ} (hh : DifferentiableAt ℝ h (q k))
    (hf : DifferentiableAt ℝ f q) (he : DifferentiableAt ℝ e q) (E : φ =ᶠ[𝓝 q] fun x => c * f x + h (x k) * e x) :
    op1 j α α₀ φ q = c * op1 j α α₀ f q + h (q k) * op1 j α α₀ e q := by
  rw [op1_congr E, op1_add (hf.const_mul c) ((RH.GravityLaw.KerrWave.differentiableAt_coord k hh).fun_mul he), op1_const c hf, op1_mul hα hh he]

/-- **The operator commutes with Dirac's operator around the hole**, on every spinor field with two continuous derivatives: what it measures is conserved for the electron, as Carter's constant is for
a body. -/
theorem holeOp_commutes (hq : q ∈ kerrDomain M a) {Ψ : Coord 4 → Fin 4 → ℂ} (hΨ : ∀ s, ContDiffAt ℝ 2 (fun x => Ψ x s) q) :
    dirac (kerrBL M a) (kerrFrame M a) gam4 (holeOp M a Ψ) q = holeOp M a (dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ) q := by
  have L := letters hq
  have hdom : ∀ᶠ x in 𝓝 q, x ∈ kerrDomain M a := (isOpen_domain M a).mem_nhds hq
  have hΨd : ∀ᶠ x in 𝓝 q, ∀ s, DifferentiableAt ℝ (fun y => Ψ y s) x := Filter.eventually_all.2 fun s => Calculus.eventually_differentiableAt (hΨ s)
  have hev := hdom.and hΨd
  obtain ⟨cD0, cD1⟩ := coefD hq
  obtain ⟨cLm, cLp, cL0⟩ := coefL hq
  have cr : DifferentiableAt ℝ (fun r : ℝ => (r : ℂ) - M) (q 1) := (Complex.ofRealCLM.differentiableAt (x := q 1)).sub_const _
  have cz : DifferentiableAt ℝ (fun _ : ℝ => (0 : ℂ)) (q 1) := differentiableAt_const _
  have X0 : ContDiffAt ℝ 2 (fun x => rhoC a x * Ψ x 0) q := (contDiff_rho a).1.contDiffAt.mul (hΨ 0)
  have X3 : ContDiffAt ℝ 2 (fun x => rhoB a x * Ψ x 3) q := (contDiff_rho a).2.contDiffAt.mul (hΨ 3)
  -- the four pieces are differentiable
  have dA := diff_op1 cD1 cr (hΨ 2)
  have dB := diff_op1 cLm cL0 X3
  have dA' := diff_op1 cD0 cz X3
  have dB' := diff_op1 cLp cL0 (hΨ 2)
  have dF := diff_op1 cD0 cz X0
  have dG := diff_op1 cLm cL0 (hΨ 1)
  have dP := diff_op1 cD1 cr (hΨ 1)
  have dT := diff_op1 cLp cL0 X0
  obtain ⟨dR, dQ⟩ := diff_rho a q
  -- Dirac's operator, scaled
  set d := dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ with hd
  have E0 : (fun x => rhoC a x * d x 0) =ᶠ[𝓝 q] fun x => (opD1 M a (fun x => Ψ x 2) x + opLm a (fun x => rhoB a x * Ψ x 3) x) / rhoB a x := hev.mono fun x hx => by
    have h := (dirac_rows hx.1 hx.2).1
    rw [rho_mul] at h
    show rhoC a x * d x 0 = _
    rw [eq_div_iff (letters hx.1).Q0, ← h]; ring
  have E1 : (fun x => d x 1) =ᶠ[𝓝 q] fun x => (-opD0 M a (fun x => rhoB a x * Ψ x 3) x + opLp a (fun x => Ψ x 2) x) / rhoB a x := hev.mono fun x hx => by
    show d x 1 = _
    rw [eq_div_iff (letters hx.1).Q0, ← (dirac_rows hx.1 hx.2).2.1]; ring
  have E2 : (fun x => d x 2) =ᶠ[𝓝 q] fun x => (opD0 M a (fun x => rhoC a x * Ψ x 0) x + opLm a (fun x => Ψ x 1) x) / rhoC a x := hev.mono fun x hx => by
    show d x 2 = _
    rw [eq_div_iff (letters hx.1).R0, ← (dirac_rows hx.1 hx.2).2.2.1]; ring
  have E3 : (fun x => rhoB a x * d x 3) =ᶠ[𝓝 q] fun x => (-opD1 M a (fun x => Ψ x 1) x + opLp a (fun x => rhoC a x * Ψ x 0) x) / rhoC a x := hev.mono fun x hx => by
    have h := (dirac_rows hx.1 hx.2).2.2.2
    rw [rho_mul] at h
    show rhoB a x * d x 3 = _
    rw [eq_div_iff (letters hx.1).R0, ← h]; ring
  have de0 : DifferentiableAt ℝ (fun x => rhoC a x * d x 0) q := E0.differentiableAt_iff.2 (diffC_div (dA.fun_add dB) dQ L.Q0)
  have de1 : DifferentiableAt ℝ (fun x => d x 1) q := E1.differentiableAt_iff.2 (diffC_div (dA'.fun_neg.fun_add dB') dQ L.Q0)
  have de2 : DifferentiableAt ℝ (fun x => d x 2) q := E2.differentiableAt_iff.2 (diffC_div (dF.fun_add dG) dR L.R0)
  have de3 : DifferentiableAt ℝ (fun x => rhoB a x * d x 3) q := E3.differentiableAt_iff.2 (diffC_div (dP.fun_neg.fun_add dT) dR L.R0)
  have cancel : ∀ {ρ f : Coord 4 → ℂ}, DifferentiableAt ℝ ρ q → (∀ᶠ x in 𝓝 q, ρ x ≠ 0) → DifferentiableAt ℝ (fun x => ρ x * f x) q → DifferentiableAt ℝ f q := fun {ρ f} hρ h0 hf => by
    have e : f =ᶠ[𝓝 q] fun x => ρ x * f x / ρ x := h0.mono fun x hx => (mul_div_cancel_left₀ _ hx).symm
    exact e.differentiableAt_iff.2 (diffC_div hf hρ h0.self_of_nhds)
  have nR : ∀ᶠ x in 𝓝 q, rhoC a x ≠ 0 := hdom.mono fun x hx => (letters hx).R0
  have nQ : ∀ᶠ x in 𝓝 q, rhoB a x ≠ 0 := hdom.mono fun x hx => (letters hx).Q0
  have dd : ∀ s, DifferentiableAt ℝ (fun x => d x s) q := all4 (cancel dR nR de0) de1 de2 (cancel dQ nQ de3)
  -- the two forms of the operator
  have hcos : DifferentiableAt ℝ (fun θ : ℝ => (a : ℂ) * (Real.cos θ : ℝ)) (q 2) := (Real.hasDerivAt_cos (q 2)).ofReal_comp.differentiableAt.const_mul _
  have hr : DifferentiableAt ℝ (fun r : ℝ => Complex.I * (r : ℂ)) (q 1) := (Complex.ofRealCLM.differentiableAt (x := q 1)).const_mul _
  set Φ := holeOp M a Ψ with hΦ
  have F0t : (fun x => rhoC a x * Φ x 0) =ᶠ[𝓝 q] fun x => -Complex.I * opLm a (fun x => rhoB a x * Ψ x 3) x + (fun θ : ℝ => -((a : ℂ) * (Real.cos θ : ℝ))) (x 2) * (rhoC a x * d x 0) :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).1.1
  have F0r : (fun x => rhoC a x * Φ x 0) =ᶠ[𝓝 q] fun x => Complex.I * opD1 M a (fun x => Ψ x 2) x + (fun r : ℝ => -(Complex.I * (r : ℂ))) (x 1) * (rhoC a x * d x 0) :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).1.2
  have F1t : (fun x => Φ x 1) =ᶠ[𝓝 q] fun x => Complex.I * opLp a (fun x => Ψ x 2) x + (fun θ : ℝ => (a : ℂ) * (Real.cos θ : ℝ)) (x 2) * d x 1 :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.1.1
  have F1r : (fun x => Φ x 1) =ᶠ[𝓝 q] fun x => Complex.I * opD0 M a (fun x => rhoB a x * Ψ x 3) x + (fun r : ℝ => Complex.I * (r : ℂ)) (x 1) * d x 1 :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.1.2
  have F2t : (fun x => Φ x 2) =ᶠ[𝓝 q] fun x => Complex.I * opLm a (fun x => Ψ x 1) x + (fun θ : ℝ => -((a : ℂ) * (Real.cos θ : ℝ))) (x 2) * d x 2 :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.2.1.1
  have F2r : (fun x => Φ x 2) =ᶠ[𝓝 q] fun x => -Complex.I * opD0 M a (fun x => rhoC a x * Ψ x 0) x + (fun r : ℝ => Complex.I * (r : ℂ)) (x 1) * d x 2 :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.2.1.2
  have F3t : (fun x => rhoB a x * Φ x 3) =ᶠ[𝓝 q] fun x => -Complex.I * opLp a (fun x => rhoC a x * Ψ x 0) x + (fun θ : ℝ => (a : ℂ) * (Real.cos θ : ℝ)) (x 2) * (rhoB a x * d x 3) :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.2.2.1
  have F3r : (fun x => rhoB a x * Φ x 3) =ᶠ[𝓝 q] fun x => -Complex.I * opD1 M a (fun x => Ψ x 1) x + (fun r : ℝ => -(Complex.I * (r : ℂ))) (x 1) * (rhoB a x * d x 3) :=
    hev.mono fun x hx => (hole_forms hx.1 hx.2).2.2.2.2
  have c1 : ∀ f : ℝ → ℂ, DifferentiableAt ℝ f (q 2) → DifferentiableAt ℝ (fun x : Coord 4 => f (x 2)) q := fun f hf => RH.GravityLaw.KerrWave.differentiableAt_coord 2 hf
  have dΦ : ∀ s, DifferentiableAt ℝ (fun x => Φ x s) q := all4
    (cancel dR nR (F0t.differentiableAt_iff.2 ((dB.const_mul _).fun_add ((c1 _ hcos.fun_neg).fun_mul de0))))
    (F1t.differentiableAt_iff.2 ((dB'.const_mul _).fun_add ((c1 _ hcos).fun_mul de1)))
    (F2t.differentiableAt_iff.2 ((dG.const_mul _).fun_add ((c1 _ hcos.fun_neg).fun_mul de2)))
    (cancel dQ nQ (F3t.differentiableAt_iff.2 ((dT.const_mul _).fun_add ((c1 _ hcos).fun_mul de3))))
  -- the rows
  obtain ⟨r0, r1, r2, r3⟩ := dirac_rows hq dΦ
  obtain ⟨m0, m1, m2, m3⟩ := hole_rows hq dd
  have kD0 : ∀ x : ℝ, (![((x : ℂ) ^ 2 + (a : ℂ) ^ 2) / (Del M a x : ℝ), 1, 0, a / (Del M a x : ℝ)] : Fin 4 → ℂ) 2 = 0 := fun x => rfl
  have kD1 : ∀ x : ℝ, (![-((x : ℂ) ^ 2 + (a : ℂ) ^ 2), (Del M a x : ℝ), 0, -a] : Fin 4 → ℂ) 2 = 0 := fun x => rfl
  have kLm : ∀ x : ℝ, (![-(Complex.I * a * (Real.sin x : ℝ)), 0, 1, -(Complex.I / (Real.sin x : ℝ))] : Fin 4 → ℂ) 1 = 0 := fun x => rfl
  have kLp : ∀ x : ℝ, (![Complex.I * a * (Real.sin x : ℝ), 0, 1, Complex.I / (Real.sin x : ℝ)] : Fin 4 → ℂ) 1 = 0 := fun x => rfl
  have hI := Complex.I_sq
  funext x
  revert x
  refine all4 ?_ ?_ ?_ ?_
  · apply mul_left_cancel₀ L.S0
    have a1 : opD1 M a (fun x => Φ x 2) q = _ := op1_form kD1 hcos.fun_neg dG de2 F2t
    have a2 : opLm a (fun x => rhoB a x * Φ x 3) q = _ := op1_form kLm hr.fun_neg dP de3 F3r
    have cm : opD1 M a (opLm a (fun x => Ψ x 1)) q = opLm a (opD1 M a (fun x => Ψ x 1)) q := op1_comm cD1 cr cLm cL0 kD1 kLm (hΨ 1)
    rw [r0, m0, a1, a2]
    show Complex.I * opD1 M a (opLm a (fun x => Ψ x 1)) q + -((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD1 M a (fun x => d x 2) q +
      (-Complex.I * opLm a (opD1 M a (fun x => Ψ x 1)) q + -(Complex.I * (q 1 : ℂ)) * opLm a (fun x => rhoB a x * d x 3) q) = _
    rw [cm]
    linear_combination (-((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD1 M a (fun x => d x 2) q) * hI
  · apply mul_left_cancel₀ L.Q0
    have a1 : opD0 M a (fun x => rhoB a x * Φ x 3) q = _ := op1_form kD0 hcos dT de3 F3t
    have a2 : opLp a (fun x => Φ x 2) q = _ := op1_form kLp hr dF de2 F2r
    have cm : opD0 M a (opLp a (fun x => rhoC a x * Ψ x 0)) q = opLp a (opD0 M a (fun x => rhoC a x * Ψ x 0)) q := op1_comm cD0 cz cLp cL0 kD0 kLp X0
    rw [r1, m1, a1, a2]
    show -(-Complex.I * opD0 M a (opLp a (fun x => rhoC a x * Ψ x 0)) q + (a : ℂ) * (Real.cos (q 2) : ℝ) * opD0 M a (fun x => rhoB a x * d x 3) q) +
      (-Complex.I * opLp a (opD0 M a (fun x => rhoC a x * Ψ x 0)) q + Complex.I * (q 1 : ℂ) * opLp a (fun x => d x 2) q) = _
    rw [cm]
    linear_combination (-((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD0 M a (fun x => rhoB a x * d x 3) q) * hI
  · apply mul_left_cancel₀ L.R0
    have a1 : opD0 M a (fun x => rhoC a x * Φ x 0) q = _ := op1_form kD0 hcos.fun_neg dB de0 F0t
    have a2 : opLm a (fun x => Φ x 1) q = _ := op1_form kLm hr dA' de1 F1r
    have cm : opD0 M a (opLm a (fun x => rhoB a x * Ψ x 3)) q = opLm a (opD0 M a (fun x => rhoB a x * Ψ x 3)) q := op1_comm cD0 cz cLm cL0 kD0 kLm X3
    rw [r2, m2, a1, a2]
    show -Complex.I * opD0 M a (opLm a (fun x => rhoB a x * Ψ x 3)) q + -((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD0 M a (fun x => rhoC a x * d x 0) q +
      (Complex.I * opLm a (opD0 M a (fun x => rhoB a x * Ψ x 3)) q + Complex.I * (q 1 : ℂ) * opLm a (fun x => d x 1) q) = _
    rw [cm]
    linear_combination (-((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD0 M a (fun x => rhoC a x * d x 0) q) * hI
  · apply mul_left_cancel₀ L.S0
    have a1 : opD1 M a (fun x => Φ x 1) q = _ := op1_form kD1 hcos dB' de1 F1t
    have a2 : opLp a (fun x => rhoC a x * Φ x 0) q = _ := op1_form kLp hr.fun_neg dA de0 F0r
    have cm : opD1 M a (opLp a (fun x => Ψ x 2)) q = opLp a (opD1 M a (fun x => Ψ x 2)) q := op1_comm cD1 cr cLp cL0 kD1 kLp (hΨ 2)
    rw [r3, m3, a1, a2]
    show -(Complex.I * opD1 M a (opLp a (fun x => Ψ x 2)) q + (a : ℂ) * (Real.cos (q 2) : ℝ) * opD1 M a (fun x => d x 1) q) +
      (Complex.I * opLp a (opD1 M a (fun x => Ψ x 2)) q + -(Complex.I * (q 1 : ℂ)) * opLp a (fun x => rhoC a x * d x 0) q) = _
    rw [cm]
    linear_combination (-((a : ℂ) * (Real.cos (q 2) : ℝ)) * opD1 M a (fun x => d x 1) q) * hI

end RH.DiracTwistor
