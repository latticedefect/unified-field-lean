import Vendor.Whole.Dec26.DiracTwistor.DiracTable

/-!
# Gamma matrices for the null frame, and the part of Dirac's operator without derivatives

`gam4`, `gam4_clifford`: four matrices with entries `0, ±1` that obey Clifford's relations for `l · n = −2`, `m · m̄ = 2`. `alg_T`: the spin connection of `DiracTable.lean` summed against them.
`alg_eigen`: the frame is made of eigenvectors of the twistor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix

variable {M a r s c S D R Q i : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)

/-- The gamma matrices with the index up. -/
def gam4 : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 0, 0, 0], !![0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0], !![0, 0, 0, 1; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]]

/-- With the index down, by the inner products of the frame. -/
def gam4l : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![(-2 : ℂ) • gam4 1, (-2 : ℂ) • gam4 0, (2 : ℂ) • gam4 3, (2 : ℂ) • gam4 2]

theorem gam4l_eq : ∀ A, gam4l A = ∑ B, etaC A B • gam4 B := by
  refine all4 ?_ ?_ ?_ ?_ <;> simp [gam4l, etaC, Fin.sum_univ_four]

theorem gam4_mul (A B x y : Fin 4) : (gam4 A * gam4 B) x y = ∑ z, gam4 A x z * gam4 B z y := Matrix.mul_apply

theorem gam4_anti : ∀ A B x y, ∑ z, gam4 A x z * gam4 B z y + ∑ z, gam4 B x z * gam4 A z y =
    (!![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) A B * (if x = y then 1 else 0) := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, neg_neg] <;> norm_num <;> decide

/-- **Clifford's relations** for the inner products of the frame. -/
theorem gam4_clifford (A B : Fin 4) : gam4 A * gam4l B + gam4l B * gam4 A = if A = B then 2 else 0 := by
  have h : ∀ A B, gam4 A * gam4 B + gam4 B * gam4 A =
      ((!![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) A B) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun A B => by
    ext x y
    rw [Matrix.add_apply, gam4_mul, gam4_mul, gam4_anti, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h2 : (2 : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℂ) • 1 := by rw [two_smul, one_add_one_eq_two]
  revert A B
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4l, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul_comm, smul_mul_assoc, ← smul_add, h, h2] <;> simp

/-- The part of Dirac's operator without derivatives. -/
def tC (M a r s c S R Q i : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, (r - M) / S, i * (3 * c ^ 2 * a - i * r * c - 2 * a) / (2 * s * S); 0, 0, c / (2 * s * Q), -(1 / Q);
     1 / R, c / (2 * s * R), 0, 0; -(i * (3 * c ^ 2 * a + i * r * c - 2 * a) / (2 * s * S)), -((r - M) / S), 0, 0]

include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem alg_T : ∀ x y : Fin 4, ∑ A, ∑ z, gam4 A x z * (-(1 / 4) * ∑ B, ∑ C, wC M a r s c S D R Q i A B C * ∑ w, gam4 B z w * gam4 C w y) = tC M a r s c S R Q i x y := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4, wC, tC, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, neg_neg] <;>
    first | ring1 | (field_simp; red)

/-! ## The twistor in the letters of the tables -/

/-- `Z = ρ (A + i B)`. -/
def zC (a r s R i : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, R, i * a * s * R, 0; -R, 0, 0, a * s ^ 2 * R; -(i * a * s * R), 0, 0, i * s * (r ^ 2 + a ^ 2) * R; 0, -(a * s ^ 2 * R), -(i * s * (r ^ 2 + a ^ 2) * R), 0]

/-- The signs of the eigenvalues. -/
def sgnZ : Fin 4 → ℂ := ![-1, 1, -1, 1]

theorem alg_eigen : ∀ A k : Fin 4, ∑ j, zC a r s R i k j * eC a r s S D R Q i A j = sgnZ A * R * fC a r s S D R Q i A k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [zC, sgnZ, eC, fC, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, neg_neg] <;>
    first | done | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; rw [hS']; ring1) | (field_simp; simp only [hS, hR, hQ]; ring1) |
      (field_simp; simp only [hS]; ring_nf; simp only [hi]; ring1) | (field_simp; red) | (rw [hS']; field_simp; ring1)

end RH.DiracTwistor
