import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices

/-!
# The massless field of spin one is Maxwell's

Tom, 2026-12-26: "keep going roger penrose".

`DiracTwistor.every_spin` calls the pairs `Weyl φ₀ φ₁`, `Weyl φ₁ φ₂` the equations of the photon. **`maxwell_iff`**: at a real event they are Maxwell's equations in empty space, `div F = 0` and
`∂_t F = i curl F`, for `F = ((φ₂ − φ₀)/2, (φ₂ + φ₀)/(2i), φ₁)`. With `F = E − iB` the real and imaginary parts are the four equations.

**Triviality check.** A change of coordinates; it is what makes the name photon a statement.

What is not here: charges and currents; spin two against the linearised Einstein equations of `RH.GravityLaw.Linearised`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex RH.PenroseTwistor RH.GravityLaw

theorem maxwell_iff {φ₀ φ₁ φ₂ : Pt → ℂ} {q : Coord 4} (h₀ : DifferentiableAt ℂ φ₀ (ev 1 q)) (h₁ : DifferentiableAt ℂ φ₁ (ev 1 q))
    (h₂ : DifferentiableAt ℂ φ₂ (ev 1 q)) {F₁ F₂ F₃ : Coord 4 → ℂ} (e₁ : F₁ = fun q => (φ₂ (ev 1 q) - φ₀ (ev 1 q)) / 2)
    (e₂ : F₂ = fun q => (φ₂ (ev 1 q) + φ₀ (ev 1 q)) / (2 * I)) (e₃ : F₃ = fun q => φ₁ (ev 1 q)) :
    (Weyl φ₀ φ₁ (ev 1 q) ∧ Weyl φ₁ φ₂ (ev 1 q)) ↔
      coordPartial 1 F₁ q + coordPartial 2 F₂ q + coordPartial 3 F₃ q = 0 ∧
      coordPartial 0 F₁ q = I * (coordPartial 2 F₃ q - coordPartial 3 F₂ q) ∧
      coordPartial 0 F₂ q = I * (coordPartial 3 F₁ q - coordPartial 1 F₃ q) ∧
      coordPartial 0 F₃ q = I * (coordPartial 1 F₂ q - coordPartial 2 F₁ q) := by
  have hI : ∀ z : ℂ, z / (2 * I) = -I * z / 2 := fun z => by
    rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]; linear_combination z * I_sq
  have d1 : ∀ μ, coordPartial μ F₁ q = (fderiv ℂ φ₂ (ev 1 q) (ev 1 (Pi.single μ 1)) - fderiv ℂ φ₀ (ev 1 q) (ev 1 (Pi.single μ 1))) / 2 := fun μ => by
    have hd : HasFDerivAt (fun p => (φ₂ p - φ₀ p) / 2) ((2 : ℂ)⁻¹ • (fderiv ℂ φ₂ (ev 1 q) - fderiv ℂ φ₀ (ev 1 q))) (ev 1 q) := by
      simpa [div_eq_inv_mul] using (h₂.hasFDerivAt.sub h₀.hasFDerivAt).const_mul (2 : ℂ)⁻¹
    rw [e₁, partial_ev (ψ := fun p => (φ₂ p - φ₀ p) / 2) hd.differentiableAt μ, hd.fderiv]
    simp [div_eq_inv_mul]
  have d2 : ∀ μ, coordPartial μ F₂ q = -I * (fderiv ℂ φ₂ (ev 1 q) (ev 1 (Pi.single μ 1)) + fderiv ℂ φ₀ (ev 1 q) (ev 1 (Pi.single μ 1))) / 2 := fun μ => by
    have hd : HasFDerivAt (fun p => (φ₂ p + φ₀ p) / (2 * I)) ((2 * I : ℂ)⁻¹ • (fderiv ℂ φ₂ (ev 1 q) + fderiv ℂ φ₀ (ev 1 q))) (ev 1 q) := by
      simpa [div_eq_inv_mul] using (h₂.hasFDerivAt.add h₀.hasFDerivAt).const_mul (2 * I : ℂ)⁻¹
    rw [e₂, partial_ev (ψ := fun p => (φ₂ p + φ₀ p) / (2 * I)) hd.differentiableAt μ, hd.fderiv, ← hI, div_eq_inv_mul]
    rfl
  have d3 : ∀ μ, coordPartial μ F₃ q = fderiv ℂ φ₁ (ev 1 q) (ev 1 (Pi.single μ 1)) := fun μ => by rw [e₃]; exact partial_ev h₁ μ
  have hκ : (1 / (√2 : ℝ) : ℂ) ≠ 0 := div_ne_zero one_ne_zero sqrt_two_ne
  simp only [d1, d2, d3, ev_t, ev_x, ev_y, ev_z, map_smul, map_add, map_sub, smul_eq_mul, Weyl, ofReal_one, one_mul]
  rw [show (I / (√2 : ℝ) : ℂ) = 1 / (√2 : ℝ) * I by ring]
  generalize (1 / (√2 : ℝ) : ℂ) = κ at *
  generalize fderiv ℂ φ₀ (ev 1 q) = A
  generalize fderiv ℂ φ₁ (ev 1 q) = B
  generalize fderiv ℂ φ₂ (ev 1 q) = D
  constructor
  · rintro ⟨⟨w1, w2⟩, w3, w4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination κ * (w3 - w2) - κ * (D eZ - D eZ' + (A eZ - A eZ')) / 2 * I_sq
    · linear_combination κ * (w1 - w4) - κ * (B eZ - B eZ' + (D eU + D eV + (A eU + A eV)) / 2) * I_sq
    · linear_combination I * κ * (w1 + w4)
    · linear_combination (-κ) * (w2 + w3) + κ * ((D eZ + D eZ' + (A eZ + A eZ')) / 2 + (D eZ - D eZ' - (A eZ - A eZ')) / 2) * I_sq
  · rintro ⟨m0, m1, m2, m3⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply mul_left_cancel₀ hκ
    · linear_combination (m1 - I * m2) / 2 + κ * (B eZ - B eZ' + (D eU + D eV + (A eU + A eV)) / 2) / 2 * I_sq + κ * (A eV + B eZ + B eZ' - D eU) / 2 * I_sq
    · linear_combination (-(m0 + m3)) / 2 - κ * (D eZ - D eZ' + (A eZ - A eZ')) / 4 * I_sq + κ * ((D eZ + D eZ' + (A eZ + A eZ')) / 2 + (D eZ - D eZ' - (A eZ - A eZ')) / 2) / 2 * I_sq
    · linear_combination (m0 - m3) / 2 + κ * (D eZ - D eZ' + (A eZ - A eZ')) / 4 * I_sq + κ * ((D eZ + D eZ' + (A eZ + A eZ')) / 2 + (D eZ - D eZ' - (A eZ - A eZ')) / 2) / 2 * I_sq
    · linear_combination (-(m1 + I * m2)) / 2 - κ * (B eZ - B eZ' + (D eU + D eV + (A eU + A eV)) / 2) / 2 * I_sq + κ * (A eV + B eZ + B eZ' - D eU) / 2 * I_sq

end RH.DiracTwistor
