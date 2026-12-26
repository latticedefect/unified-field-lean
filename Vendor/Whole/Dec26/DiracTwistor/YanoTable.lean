import Vendor.Whole.Dec26.DiracTwistor.DiracGamma

/-!
# Tables for the operator of the twistor's imaginary part

For `YanoKerr.lean`: `alg_dyano`, the derivative of `yano`; `alg_feigen`, its eigenvalues on the frame; `alg_d3`, the volume of three vectors of the frame; `gam5`. `YanoTableK.lean`: `alg_tf`, `alg_K`, the part of the
operator without derivatives.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix

/-- The volume of three of the coordinates `r, θ, φ`: `±1`, and `0` when `t` or a repetition is among them. -/
def epsS {K : Type*} [Ring K] : Fin 4 → Matrix (Fin 4) (Fin 4) K :=
  ![0, !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0], !![0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0]]

section Real

variable {M a r s c S D : ℝ} (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hS : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2)
    (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hS hD hc

macro "etab" : tactic => `(tactic| simp only [nab, low, dBL, dY, yanoU, epsS, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self, mul_one, mul_neg])

/-- **The derivative of the twistor's imaginary part is the volume of space**: `∇_m f_{kj} = Σ sin θ ε_{mkj}`, `m, k, j` among `r, θ, φ`. -/
theorem alg_dyano (m : Fin 4) : ∀ k j : Fin 4, nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) m k j = S * s * epsS m k j := by
  revert m
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    first | (etab; done) | (etab; ring1) | (etab; field_simp; grind) | (etab; grind)

end Real

variable {M a r s c S D R Q i : ℂ}

/-- `yano` with an index raised. -/
def uC (a r s c S D : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, a * c * (r ^ 2 + a ^ 2) / D, -(a * r * s), 0; a * c * D / S, 0, 0, -(a ^ 2 * c * D * s ^ 2 / S);
     -(a * r * s / S), 0, 0, r * s * (r ^ 2 + a ^ 2) / S; 0, a ^ 2 * c / D, -(r / s), 0]

/-- The eigenvalues of `yano` on the frame. -/
def phiC (a r c i : ℂ) : Fin 4 → ℂ := ![a * c, -(a * c), i * r, -(i * r)]

/-- The volume of three vectors of the frame. -/
def d3C (a s S D R Q i : ℂ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 0; 0, 0, -(2 * a * s / Q), -(2 * a * s / R); 0, 2 * a * s / Q, 0, -(2 * i); 0, 2 * a * s / R, 2 * i, 0],
    !![0, 0, 2 * a * s / Q, 2 * a * s / R; 0, 0, 0, 0; -(2 * a * s / Q), 0, 0, 2 * i * D / S; -(2 * a * s / R), 0, -(2 * i * D / S), 0],
    !![0, -(2 * a * s / Q), 0, 2 * i; 2 * a * s / Q, 0, 0, -(2 * i * D / S); 0, 0, 0, 0; -(2 * i), 2 * i * D / S, 0, 0],
    !![0, -(2 * a * s / R), -(2 * i), 0; 2 * a * s / R, 0, 2 * i * D / S, 0; 2 * i, -(2 * i * D / S), 0, 0; 0, 0, 0, 0]]

/-- The part of the operator without derivatives. -/
def kC (M a r s c S R Q i : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -(a * c * (r - M) / S), -(a * r * s / S) - i * r * c / (2 * s * R); 0, 0, i * r * c / (2 * s * Q), -(a * c / Q);
     a * c / R, -(i * r * c / (2 * s * R)), 0, 0; -(a * r * s / S) + i * r * c / (2 * s * Q), a * c * (r - M) / S, 0, 0]

/-- `γ⁵`, the sign of the hand. -/
def gam5 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

theorem gam5_anti : ∀ A, gam5 * gam4 A = -(gam4 A * gam5) := by
  refine all4 ?_ ?_ ?_ ?_ <;> ext x y <;> revert x y <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp [gam5, gam4, Matrix.mul_apply, Fin.sum_univ_four]

theorem gam5_sq : gam5 * gam5 = 1 := by
  ext x y; revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [gam5, Matrix.mul_apply, Fin.sum_univ_four]

macro "ktab" : tactic => `(tactic| simp only [uC, phiC, d3C, kC, epsS, eC, gam4, wC, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self, mul_one, one_mul, mul_neg,
    neg_mul, neg_neg])

variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

set_option hygiene false in
macro "redd" : tactic => `(tactic| (obtain ⟨i3, i4, i5, i6, i7, i8⟩ := i_pows hi; obtain ⟨s2, s3, s4, s5, s6⟩ := s_pows hc
                                    (try simp only [hD, hS, hR, hQ]); (try ring_nf); (try simp only [hi, i3, i4, i5, i6, i7, i8, s2, s3, s4, s5, s6]); (try ring1)))

set_option hygiene false in
macro "kfin" : tactic => `(tactic| first | (ktab; done) | (ktab; ring1) | (ktab; field_simp; done) | (ktab; field_simp; ring1) | (ktab; field_simp; rw [hS']; ring1) |
  (ktab; field_simp; linear_combination hS) | (ktab; field_simp; linear_combination (-1 : ℂ) * hS) | (ktab; field_simp; redd; done))

theorem alg_feigen : ∀ A k : Fin 4, ∑ j, uC a r s c S D k j * eC a r s S D R Q i A j = phiC a r c i A * eC a r s S D R Q i A k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> kfin

theorem alg_det (A B C : Fin 4) : S * s * (eC a r s S D R Q i A 1 * (eC a r s S D R Q i B 2 * eC a r s S D R Q i C 3 - eC a r s S D R Q i B 3 * eC a r s S D R Q i C 2) -
    eC a r s S D R Q i A 2 * (eC a r s S D R Q i B 1 * eC a r s S D R Q i C 3 - eC a r s S D R Q i B 3 * eC a r s S D R Q i C 1) +
    eC a r s S D R Q i A 3 * (eC a r s S D R Q i B 1 * eC a r s S D R Q i C 2 - eC a r s S D R Q i B 2 * eC a r s S D R Q i C 1)) = d3C a s S D R Q i A B C := by
  revert A B C
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> kfin

omit hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc in
theorem eps_sum (X : ℂ) (u v w : Fin 4 → ℂ) : ∑ m, ∑ k, ∑ j, X * epsS m k j * (u m * v k * w j) =
    X * (u 1 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 1 * w 3 - v 3 * w 1) + u 3 * (v 1 * w 2 - v 2 * w 1)) := by
  simp only [epsS, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
    Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, mul_one]
  ring

theorem alg_d3 (A B C : Fin 4) : ∑ m, ∑ k, ∑ j, S * s * epsS m k j * (eC a r s S D R Q i A m * eC a r s S D R Q i B k * eC a r s S D R Q i C j) = d3C a s S D R Q i A B C := by
  rw [eps_sum]; exact alg_det hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc A B C

end RH.DiracTwistor
