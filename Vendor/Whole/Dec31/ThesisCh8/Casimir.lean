import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh8.Lie

/-!
# Thesis chapter 8 (September text), §8.1.7: the adjoint Casimir `C₂(adj) = 3`

Tom, 2027-01-01: "work on the open items of chapter 8". Work list item #29, second half.

**What is proved here.**
* **`fierz`**: the completeness relation of the Gell-Mann matrices,
  `∑_a (λ_a)_{ij}(λ_a)_{kl} = 2δ_{il}δ_{jk} − (2/3)δ_{ij}δ_{kl}`.
* **`sandwich`**: `∑_a λ_a X λ_a = 2 tr(X)·I − (2/3)X` for every `X`.
* **`casimir_adj`**: with `T_a = λ_a/2`, `∑_a [T_a, [T_a, X]] = 3X` for every traceless `X`: the quadratic Casimir of the
  adjoint is `C_A = N_c = 3`. With `casimir_fund` (`C_F = 4/3`): `C_F = (N_c² − 1)/(2N_c)`, `C_A = N_c`, both at `N_c = 3`.

**What it teaches.** The `11` of `β₀ = (11/3)C_A` is `C_A = 3` times `11/3`; the chapter's table "`N_c = 3` as adjoint
Casimir" is this theorem. The `−(2/3)` in Fierz is the trace part `1/N_c`: removing the ninth gluon (`Lie.trace_split`).

**Triviality check.** `fierz` is 81 entrywise identities with `(√3)² = 3`; the rest is linear algebra from it.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix Complex

noncomputable section

/-- **The Fierz identity** for the Gell-Mann matrices. -/
theorem fierz (i j k l : Fin 3) : ∑ a, gm a i j * gm a k l =
    2 * (if i = l ∧ j = k then 1 else 0) - 2 / 3 * (if i = j ∧ k = l then 1 else 0) := by
  simp only [Fin.sum_univ_eight, gm]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring_nf <;> simp [s3_sq] <;> norm_num

/-- **`∑ λ_a X λ_a = 2 tr X · I − (2/3) X`.** -/
theorem sandwich (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, gm a * X * gm a = (2 * X.trace) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 / 3 : ℂ) • X := by
  ext i l
  have e : ∀ a, (gm a * X * gm a) i l = ∑ j, ∑ k, X j k * (gm a i j * gm a k l) := by
    intro a
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.sum_apply]
  simp only [e]
  have e2 : ∑ a, ∑ j, ∑ k, X j k * (gm a i j * gm a k l) = ∑ j, ∑ k, X j k * ∑ a, gm a i j * gm a k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  rw [e2]
  simp only [fierz]
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three, Matrix.trace_fin_three] <;> ring

/-- **The adjoint Casimir**: `∑ [T_a, [T_a, X]] = 3X` on traceless `X`, `T_a = λ_a/2`. -/
theorem casimir_adj (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X.trace = 0) :
    ∑ a, ((1 / 2 : ℂ) • gm a * ((1 / 2 : ℂ) • gm a * X - X * ((1 / 2 : ℂ) • gm a))
      - ((1 / 2 : ℂ) • gm a * X - X * ((1 / 2 : ℂ) • gm a)) * ((1 / 2 : ℂ) • gm a)) = (3 : ℂ) • X := by
  have h1 : ∑ a, ((1 / 2 : ℂ) • gm a * ((1 / 2 : ℂ) • gm a * X - X * ((1 / 2 : ℂ) • gm a))
      - ((1 / 2 : ℂ) • gm a * X - X * ((1 / 2 : ℂ) • gm a)) * ((1 / 2 : ℂ) • gm a))
      = (1 / 4 : ℂ) • ((∑ a, gm a * gm a) * X - 2 • ∑ a, gm a * X * gm a + X * ∑ a, gm a * gm a) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      smul_sub, smul_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]
    module
  rw [h1, casimir_fund.1, sandwich, hX]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_zero, zero_smul, zero_sub]
  module

end

end RH.ThesisCh8.Sept
