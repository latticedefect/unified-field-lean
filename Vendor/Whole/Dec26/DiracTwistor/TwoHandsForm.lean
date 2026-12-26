import Vendor.Whole.Dec26.DiracTwistor.TwoHandsTable

/-!
# The form of a curvature with two hands

`handF d₀ d₁ d₂ d₃ u t` (`TwoHandsTable.lean`) is a curvature in a frame with two numbers in it. Here, for any two numbers: it is antisymmetric in the two directions (`handF_anti`), its Ricci tensor is zero (`handF_ricci`), it is
skew for the metric of the frame when `d₀ d₃ = d₁ d₂ = 1` (`handF_skew`), and its square is `48 (u² + t²)` (`handF_square`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

theorem zero_of_neg {f : Matrix (Fin 4) (Fin 4) ℝ} (h : f = -f) : f = 0 := by
  ext a b
  have := congrFun (congrFun h a) b
  rw [Matrix.neg_apply] at this
  rw [Matrix.zero_apply]
  linarith

variable (d₀ d₁ d₂ d₃ u t : ℝ)

theorem hF01 : handF d₀ d₁ d₂ d₃ u t 0 1 = !![0, u * d₁, 0, 0; -(u * d₀), 0, 0, 0; 0, 0, 0, t * d₁; 0, 0, -(t * d₀), 0] := rfl
theorem hF10 : handF d₀ d₁ d₂ d₃ u t 1 0 = -handF d₀ d₁ d₂ d₃ u t 0 1 := rfl
theorem hF02 : handF d₀ d₁ d₂ d₃ u t 0 2 = !![0, 0, u * d₂, 0; 0, 0, 0, -(t * d₂); -(u * d₀), 0, 0, 0; 0, t * d₀, 0, 0] := rfl
theorem hF20 : handF d₀ d₁ d₂ d₃ u t 2 0 = -handF d₀ d₁ d₂ d₃ u t 0 2 := rfl
theorem hF03 : handF d₀ d₁ d₂ d₃ u t 0 3 = !![0, 0, 0, -(2 * u * d₃); 0, 0, -(2 * t * d₂), 0; 0, 2 * t * d₁, 0, 0; 2 * u * d₀, 0, 0, 0] := rfl
theorem hF30 : handF d₀ d₁ d₂ d₃ u t 3 0 = -handF d₀ d₁ d₂ d₃ u t 0 3 := rfl
theorem hF12 : handF d₀ d₁ d₂ d₃ u t 1 2 = !![0, 0, 0, -(2 * t * d₃); 0, 0, -(2 * u * d₂), 0; 0, 2 * u * d₁, 0, 0; 2 * t * d₀, 0, 0, 0] := rfl
theorem hF21 : handF d₀ d₁ d₂ d₃ u t 2 1 = -handF d₀ d₁ d₂ d₃ u t 1 2 := rfl
theorem hF13 : handF d₀ d₁ d₂ d₃ u t 1 3 = !![0, 0, -(t * d₃), 0; 0, 0, 0, u * d₃; t * d₁, 0, 0, 0; 0, -(u * d₁), 0, 0] := rfl
theorem hF31 : handF d₀ d₁ d₂ d₃ u t 3 1 = -handF d₀ d₁ d₂ d₃ u t 1 3 := rfl
theorem hF23 : handF d₀ d₁ d₂ d₃ u t 2 3 = !![0, t * d₃, 0, 0; -(t * d₂), 0, 0, 0; 0, 0, 0, u * d₃; 0, 0, -(u * d₂), 0] := rfl
theorem hF32 : handF d₀ d₁ d₂ d₃ u t 3 2 = -handF d₀ d₁ d₂ d₃ u t 2 3 := rfl
theorem hF00 : handF d₀ d₁ d₂ d₃ u t 0 0 = 0 := rfl
theorem hF11 : handF d₀ d₁ d₂ d₃ u t 1 1 = 0 := rfl
theorem hF22 : handF d₀ d₁ d₂ d₃ u t 2 2 = 0 := rfl
theorem hF33 : handF d₀ d₁ d₂ d₃ u t 3 3 = 0 := rfl

theorem handF_anti : ∀ c d : Fin 4, handF d₀ d₁ d₂ d₃ u t d c = -handF d₀ d₁ d₂ d₃ u t c d := by
  have z : (0 : Matrix (Fin 4) (Fin 4) ℝ) = -0 := neg_zero.symm
  exact all4 (all4 z rfl rfl rfl) (all4 (neg_neg _).symm z rfl rfl) (all4 (neg_neg _).symm (neg_neg _).symm z rfl) (all4 (neg_neg _).symm (neg_neg _).symm (neg_neg _).symm z)

theorem handF_ricci : ∀ b d : Fin 4, ∑ a, handF d₀ d₁ d₂ d₃ u t a d a b = 0 := by
  intro b d
  rw [Fin.sum_univ_four]
  revert b d
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [hF00, hF11, hF22, hF33, hF10, hF20, hF30, hF21, hF31, hF32, Matrix.neg_apply, hF01, hF02, hF03, hF12, hF13, hF23] <;> entries <;> ring1

/-- One plane: `D Φ` is skew when its entries pair up. -/
theorem skew_of {f : Matrix (Fin 4) (Fin 4) ℝ} {e : Fin 4 → ℝ} (h : ∀ a b, e a * f a b = -(e b * f b a)) : (Matrix.diagonal e * f)ᵀ = -(Matrix.diagonal e * f) := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
  exact h b a

variable {d₀ d₁ d₂ d₃}

theorem hFs01 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 0 1 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 0 1 b a) := by
  rw [hF01]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt01 : (handF d₀ d₁ d₂ d₃ u t 0 1 * handF d₀ d₁ d₂ d₃ u t 0 1).trace = -(2 * (u ^ 2 + t ^ 2) * (d₀ * d₁)) := by
  rw [hF01, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1
theorem hFs02 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 0 2 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 0 2 b a) := by
  rw [hF02]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt02 : (handF d₀ d₁ d₂ d₃ u t 0 2 * handF d₀ d₁ d₂ d₃ u t 0 2).trace = -(2 * (u ^ 2 + t ^ 2) * (d₀ * d₂)) := by
  rw [hF02, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1
theorem hFs03 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 0 3 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 0 3 b a) := by
  rw [hF03]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt03 : (handF d₀ d₁ d₂ d₃ u t 0 3 * handF d₀ d₁ d₂ d₃ u t 0 3).trace = -(8 * (u ^ 2 * (d₀ * d₃) + t ^ 2 * (d₁ * d₂))) := by
  rw [hF03, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1
theorem hFs12 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 1 2 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 1 2 b a) := by
  rw [hF12]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt12 : (handF d₀ d₁ d₂ d₃ u t 1 2 * handF d₀ d₁ d₂ d₃ u t 1 2).trace = -(8 * (t ^ 2 * (d₀ * d₃) + u ^ 2 * (d₁ * d₂))) := by
  rw [hF12, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1
theorem hFs13 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 1 3 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 1 3 b a) := by
  rw [hF13]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt13 : (handF d₀ d₁ d₂ d₃ u t 1 3 * handF d₀ d₁ d₂ d₃ u t 1 3).trace = -(2 * (u ^ 2 + t ^ 2) * (d₁ * d₃)) := by
  rw [hF13, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1
theorem hFs23 (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ a b, ![d₀, d₁, d₂, d₃] a * handF d₀ d₁ d₂ d₃ u t 2 3 a b = -(![d₀, d₁, d₂, d₃] b * handF d₀ d₁ d₂ d₃ u t 2 3 b a) := by
  rw [hF23]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> entries <;> first | ring1 | linear_combination t * (h - h') | linear_combination t * (h' - h) | linear_combination 2 * t * (h - h') | linear_combination 2 * t * (h' - h)
theorem hFt23 : (handF d₀ d₁ d₂ d₃ u t 2 3 * handF d₀ d₁ d₂ d₃ u t 2 3).trace = -(2 * (u ^ 2 + t ^ 2) * (d₂ * d₃)) := by
  rw [hF23, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  entries
  ring1

theorem handF_skew (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) : ∀ c d : Fin 4, (Matrix.diagonal ![d₀, d₁, d₂, d₃] * handF d₀ d₁ d₂ d₃ u t c d)ᵀ = -(Matrix.diagonal ![d₀, d₁, d₂, d₃] * handF d₀ d₁ d₂ d₃ u t c d) := by
  have z : (Matrix.diagonal ![d₀, d₁, d₂, d₃] * (0 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ = -(Matrix.diagonal ![d₀, d₁, d₂, d₃] * 0) := by rw [Matrix.mul_zero, Matrix.transpose_zero, neg_zero]
  have n : ∀ {f : Matrix (Fin 4) (Fin 4) ℝ}, (Matrix.diagonal ![d₀, d₁, d₂, d₃] * f)ᵀ = -(Matrix.diagonal ![d₀, d₁, d₂, d₃] * f) → (Matrix.diagonal ![d₀, d₁, d₂, d₃] * -f)ᵀ = -(Matrix.diagonal ![d₀, d₁, d₂, d₃] * -f) := fun {f} hf => by
    rw [Matrix.mul_neg, Matrix.transpose_neg, hf]
  have s01 := skew_of (hFs01 u t h h')
  have s02 := skew_of (hFs02 u t h h')
  have s03 := skew_of (hFs03 u t h h')
  have s12 := skew_of (hFs12 u t h h')
  have s13 := skew_of (hFs13 u t h h')
  have s23 := skew_of (hFs23 u t h h')
  exact all4 (all4 z s01 s02 s03) (all4 (n s01) z s12 s13) (all4 (n s02) (n s12) z s23) (all4 (n s03) (n s13) (n s23) z)

theorem handF_square (h : d₀ * d₃ = 1) (h' : d₁ * d₂ = 1) :
    ∑ c : Fin 4, ∑ d : Fin 4, (![d₀, d₁, d₂, d₃] c)⁻¹ * (![d₀, d₁, d₂, d₃] d)⁻¹ * (handF d₀ d₁ d₂ d₃ u t c d * handF d₀ d₁ d₂ d₃ u t c d).trace = -(48 * (u ^ 2 + t ^ 2)) := by
  have n0 : d₀ ≠ 0 := left_ne_zero_of_mul_eq_one h
  have n1 : d₁ ≠ 0 := left_ne_zero_of_mul_eq_one h'
  have n2 : d₂ ≠ 0 := right_ne_zero_of_mul_eq_one h'
  have n3 : d₃ ≠ 0 := right_ne_zero_of_mul_eq_one h
  simp only [Fin.sum_univ_four, hF00, hF11, hF22, hF33, hF10, hF20, hF30, hF21, hF31, hF32, neg_mul_neg, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add, add_zero, hFt01, hFt02, hFt03, hFt12, hFt13, hFt23,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have p : ∀ {a b : ℝ} (c : ℝ), a ≠ 0 → b ≠ 0 → a⁻¹ * b⁻¹ * -(c * (a * b)) = -c := fun {a b} c ha hb => by field_simp
  have p' : ∀ {a b : ℝ} (c : ℝ), a ≠ 0 → b ≠ 0 → b⁻¹ * a⁻¹ * -(c * (a * b)) = -c := fun {a b} c ha hb => by field_simp
  have i3 : d₀⁻¹ * d₃⁻¹ = 1 := by rw [← mul_inv, h, inv_one]
  have i3' : d₃⁻¹ * d₀⁻¹ = 1 := by rw [mul_comm]; exact i3
  have i2 : d₁⁻¹ * d₂⁻¹ = 1 := by rw [← mul_inv, h', inv_one]
  have i2' : d₂⁻¹ * d₁⁻¹ = 1 := by rw [mul_comm]; exact i2
  rw [p _ n0 n1, p _ n0 n2, p' _ n0 n1, p _ n1 n3, p' _ n0 n2, p _ n2 n3, p' _ n1 n3, p' _ n2 n3, i3, i3', i2, i2', h, h']
  ring

end RH.DiracTwistor
