import Vendor.Whole.Dec26.DiracTwistor.CurvedTwistor

/-!
# The components of the twistor equation

For `WalkerPenrose.lean`: all `4 × 4 × 4` components of both halves, and the raising of an index, as identities between rational functions of `M, a, r, sin θ, cos θ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix

variable {M a r s c S D : ℝ}

/-- The entries of the metric in the letters of the tables. -/
def gBL (M a r s S D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - 2 * M * r / S), 0, 0, -(2 * M * r * a * s ^ 2 / S); 0, S / D, 0, 0; 0, 0, S, 0;
     -(2 * M * r * a * s ^ 2 / S), 0, 0, s ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * s ^ 2 / S)]

/-- `∇_m T_{kj}` from the tables. -/
def nab (d : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (dT : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) (m k j : Fin 4) : ℝ :=
  dT m k j - ∑ e, low d e m k * U e j + ∑ e, low d e m j * U e k

macro "tab" : tactic => `(tactic| simp only [nab, low, gBL, dBL, dY, dYD, yanoU, yanoDualU, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.empty_val', mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self])

/-- Closes one component: clear the denominators, and the rest is a polynomial identity modulo `s² + c² = 1` and the definitions of `S` and `D`. -/
macro "fin" : tactic => `(tactic| first | (tab; done) | (tab; ring1) | (tab; field_simp; grind) | (tab; grind))

theorem all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

section Tables

variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hS : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2)
    (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hS hD hc

theorem alg_yano0 : ∀ k j : Fin 4,
    nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) 0 k j + nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) j k 0 = 0 := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_yano1 : ∀ k j : Fin 4,
    nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) 1 k j + nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) j k 1 = 0 := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_yano2 : ∀ k j : Fin 4,
    nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) 2 k j + nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) j k 2 = 0 := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_yano3 : ∀ k j : Fin 4,
    nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) 3 k j + nab (dBL M a r s c S D) (dY a r s c) (yanoU a r s c S D) j k 3 = 0 := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_dual0 : ∀ k j : Fin 4, nab (dBL M a r s c S D) (dYD a r s c) (yanoDualU a r s c S D) 0 k j =
    gBL M a r s S D 0 k * gBL M a r s S D 0 j - gBL M a r s S D 0 j * gBL M a r s S D 0 k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_dual1 : ∀ k j : Fin 4, nab (dBL M a r s c S D) (dYD a r s c) (yanoDualU a r s c S D) 1 k j =
    gBL M a r s S D 1 k * gBL M a r s S D 0 j - gBL M a r s S D 1 j * gBL M a r s S D 0 k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_dual2 : ∀ k j : Fin 4, nab (dBL M a r s c S D) (dYD a r s c) (yanoDualU a r s c S D) 2 k j =
    gBL M a r s S D 2 k * gBL M a r s S D 0 j - gBL M a r s S D 2 j * gBL M a r s S D 0 k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_dual3 : ∀ k j : Fin 4, nab (dBL M a r s c S D) (dYD a r s c) (yanoDualU a r s c S D) 3 k j =
    gBL M a r s S D 3 k * gBL M a r s S D 0 j - gBL M a r s S D 3 j * gBL M a r s S D 0 k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_raise : ∀ i j : Fin 4, ∑ e, gBL M a r s S D i e * yanoU a r s c S D e j =
    (!![0, -(a * c), a * r * s, 0; a * c, 0, 0, -(a ^ 2 * c * s ^ 2); -(a * r * s), 0, 0, r * s * (r ^ 2 + a ^ 2);
      0, a ^ 2 * c * s ^ 2, -(r * s * (r ^ 2 + a ^ 2)), 0] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

theorem alg_raiseDual : ∀ i j : Fin 4, ∑ e, gBL M a r s S D i e * yanoDualU a r s c S D e j =
    (!![0, r, a ^ 2 * s * c, 0; -r, 0, 0, a * r * s ^ 2; -(a ^ 2 * s * c), 0, 0, a * c * s * (r ^ 2 + a ^ 2);
      0, -(a * r * s ^ 2), -(a * c * s * (r ^ 2 + a ^ 2)), 0] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> fin

end Tables

end RH.DiracTwistor
