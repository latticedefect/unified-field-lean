import Vendor.Whole.Dec26.DiracTwistor.YanoTable

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix

variable {M a r s c S D R Q i : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)

/-- `γ^A γ^B γ^C` against the volume, over `6`. -/
def tfC (a s S D R Q i : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, i * D / S, -(a * s / R); 0, 0, a * s / Q, i; i, a * s / R, 0, 0; -(a * s / Q), i * D / S, 0, 0]

theorem alg_tf : ∀ x y : Fin 4, ∑ A, ∑ B, ∑ C, d3C a s S D R Q i A B C * ∑ w, (∑ z, gam4 A x z * gam4 B z w) * gam4 C w y = 6 * tfC a s S D R Q i x y := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [d3C, tfC, gam4, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, neg_neg] <;> ring1

include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem alg_K : ∀ x y : Fin 4, ∑ A, phiC a r c i A * ∑ z, gam4 A x z * (-(1 / 4) * ∑ B, ∑ C, wC M a r s c S D R Q i A B C * ∑ w, gam4 B z w * gam4 C w y) + tfC a s S D R Q i x y =
    kC M a r s c S R Q i x y := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4, wC, phiC, tfC, kC, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_zero, mul_neg, neg_mul, neg_neg] <;>
    first | ring1 | (field_simp; redd; done)

end RH.DiracTwistor
