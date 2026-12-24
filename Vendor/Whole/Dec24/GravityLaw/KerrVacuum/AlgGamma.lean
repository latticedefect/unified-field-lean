import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Rel
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Christoffel table from the metric tables

`½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`, evaluated on the tables of the inverse metric and of the partials of the metric, is
the Christoffel table `Gm`; and `giT` is the inverse of `gT`.

On the proof path: with `jet_gT` this gives the Christoffel symbols of the Kerr ansatz.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open Matrix

/-- A statement about every coordinate index, from its four instances. -/
theorem all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i <;> assumption

/-- The partials `∂_m g_{ij}` of the metric table, at `m i j`. -/
def dgT (a r c S D v h h1 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, gTr a r c S D v h h1, gTc a r c S D v h, 0]

/-- Reads the entries of the matrices of the tables and drops the zero terms. -/
macro "entries" : tactic => `(tactic|
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_fin_one, Matrix.zero_apply, Pi.zero_apply, Pi.neg_apply, Matrix.neg_apply, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, sub_self, neg_zero, Fin.isValue])

variable {a r c S D v h : ℝ}

theorem gT_mul_giT (R : Rel a r c S D v h) : gT a r c S D v h * giT a r c S D v h = 1 := by
  ext i j
  revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> rw [Matrix.mul_apply] <;> simp only [kerr_tab] <;> entries <;>
    simp only [Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne] <;> kfin R

/-- **The Christoffel table is the Christoffel formula on the metric tables.** -/
theorem alg_Gm (R : Rel a r c S D v h) (h1 : ℝ) : ∀ k i j : Fin 4,
    (1 / 2 : ℝ) * ∑ l, giT a r c S D v h k l *
      (dgT a r c S D v h h1 i j l + dgT a r c S D v h h1 j i l - dgT a r c S D v h h1 l i j) =
    Gm a r c S D v h h1 k i j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [dgT, kerr_tab] <;> entries <;> kfin R

end RH.GravityLaw.KerrVacuum
