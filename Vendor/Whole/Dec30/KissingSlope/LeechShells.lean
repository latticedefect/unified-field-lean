import Mathlib.NumberTheory.SumFourSquares
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Defs
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechConstructionAFourD24

/-!
# The Leech lattice has a vector of every norm `2k`, `k ≥ 2`

Tom, 2026-12-30: "Both / a's identity first, then the Leech-shell lemma and the τ(2) relation". The kissing law gives the
zeros of the magic function at the Leech vectors; to move them to every point of the radius `√(2k)` (the form the
`τ(2)` relation uses) each shell `‖v‖² = 2k`, `k ≥ 2`, has to be nonempty. Explicitly, in the port's scaled
coordinates (`vecOfScaledStd z = z/√8`, `‖·‖² = Σ zᵢ²/8`):

* `k` even, `k = 2j`, `j = a² + b² + c² + d²` (Lagrange, `Nat.sum_four_squares`): `4·(a, a, b, b, c, c, d, d, 0¹⁶)` lies in
  `4·D₂₄ ⊂ Λ` (the port's `mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8`) and has norm `4j = 2k`
  (**`evenVec_mem`**, **`evenVec_norm`**);
* `k` odd, `k = 2j + 1`, `j − 1 = a² + b² + c² + d²`: the octad generator row `(2⁸, 0¹⁶)` (`leechGeneratorMatrixInt 7`)
  plus `(−4, 0⁷, 4, 4a, 4a, 4b, 4b, 4c, 4c, 4d, 4d, 0⁷) ∈ 4·D₂₄` has norm `6 + 4(j − 1) = 2k` (**`oddVec_mem`**,
  **`oddVec_norm`**).

**`leech_shell_exists`**: `∃ v ∈ Λ, ‖v‖² = 2k` for every `k ≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KissingSlope

open SPPort.SpherePacking.Dim24
open SPPort.SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- `‖z/√8‖² = Σ zᵢ²/8`. -/
theorem norm_sq_vecOfScaledStd (z : Fin 24 → ℤ) :
    ‖Shell4IsometryLeechConstructionA.vecOfScaledStd z‖ ^ 2 = (∑ i, ((z i : ℤ) : ℝ) ^ 2) / 8 := by
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  simp only [Shell4IsometryLeechConstructionA.vecOfScaledStd, Shell4IsometryLeechD24.vecOfScaledStd,
    Shell4IsometryLeechD24.vecOfInt]
  rw [norm_smul, mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_pow, h8]
  simp [Real.norm_eq_abs, sq_abs, div_eq_inv_mul]

/-- The octad generator row `(2⁸, 0¹⁶)`. -/
def octadRow : Fin 24 → ℤ := ![2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem octadRow_mem : Shell4IsometryLeechConstructionA.vecOfScaledStd octadRow ∈ LeechLattice := by
  have h : leechGeneratorRows 7 ∈ LeechLattice := Submodule.subset_span ⟨7, rfl⟩
  have hrow : leechGeneratorMatrixInt 7 = octadRow := by
    funext j
    fin_cases j <;> rfl
  have he : leechGeneratorRows 7 = Shell4IsometryLeechConstructionA.vecOfScaledStd octadRow := by
    simp only [leechGeneratorRows, leechGeneratorRowsUnscaled, Shell4IsometryLeechConstructionA.vecOfScaledStd,
      Shell4IsometryLeechD24.vecOfScaledStd, Shell4IsometryLeechD24.vecOfInt, hrow]
  rw [← he]
  exact h

/-- `4·(a, a, b, b, c, c, d, d, 0¹⁶)`. -/
def evenVec (a b c d : ℤ) : Fin 24 → ℤ :=
  ![4 * a, 4 * a, 4 * b, 4 * b, 4 * c, 4 * c, 4 * d, 4 * d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem evenVec_mem (a b c d : ℤ) :
    Shell4IsometryLeechConstructionA.vecOfScaledStd (evenVec a b c d) ∈ LeechLattice := by
  refine SetLike.mem_coe.1
    (Shell4IsometryLeechConstructionA.mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8 _ ?_ ?_)
  · intro i
    fin_cases i <;> simp [evenVec]
  · refine ⟨a + b + c + d, ?_⟩
    simp only [evenVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring

theorem evenVec_norm (a b c d : ℤ) :
    ‖Shell4IsometryLeechConstructionA.vecOfScaledStd (evenVec a b c d)‖ ^ 2 =
      4 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
  rw [norm_sq_vecOfScaledStd]
  simp only [evenVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

/-- `(−4, 0⁷, 4, 4a, 4a, 4b, 4b, 4c, 4c, 4d, 4d, 0⁷)`, in `4·D₂₄` and off the octad's other coordinates. -/
def oddW (a b c d : ℤ) : Fin 24 → ℤ :=
  ![-4, 0, 0, 0, 0, 0, 0, 0, 4, 4 * a, 4 * a, 4 * b, 4 * b, 4 * c, 4 * c, 4 * d, 4 * d, 0, 0, 0, 0, 0, 0, 0]

theorem oddVec_mem (a b c d : ℤ) :
    Shell4IsometryLeechConstructionA.vecOfScaledStd (octadRow + oddW a b c d) ∈ LeechLattice := by
  rw [Shell4IsometryLeechConstructionA.vecOfScaledStd_add]
  refine LeechLattice.add_mem octadRow_mem (SetLike.mem_coe.1
    (Shell4IsometryLeechConstructionA.mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8 _ ?_ ?_))
  · intro i
    fin_cases i <;> simp [oddW]
  · refine ⟨a + b + c + d, ?_⟩
    simp only [oddW, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring

theorem oddVec_norm (a b c d : ℤ) :
    ‖Shell4IsometryLeechConstructionA.vecOfScaledStd (octadRow + oddW a b c d)‖ ^ 2 =
      6 + 4 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
  rw [norm_sq_vecOfScaledStd]
  simp only [Pi.add_apply, octadRow, oddW, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  push_cast
  ring

/-- **The Leech lattice has a vector of every norm `2k`, `k ≥ 2`.** -/
theorem leech_shell_exists {k : ℕ} (hk : 2 ≤ k) : ∃ v ∈ LeechLattice, ‖v‖ ^ 2 = 2 * (k : ℝ) := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares j
    refine ⟨_, evenVec_mem a b c d, ?_⟩
    rw [evenVec_norm]
    have h' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2 = (j : ℝ) := by exact_mod_cast h
    rw [hj]
    push_cast
    linear_combination 4 * h'
  · obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (j - 1)
    refine ⟨_, oddVec_mem a b c d, ?_⟩
    rw [oddVec_norm]
    have hj1 : 1 ≤ j := by omega
    have h' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2 = (j : ℝ) - 1 := by
      have h2 : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) := by rw [h]
      push_cast [Nat.cast_sub hj1] at h2
      linarith
    rw [hj]
    push_cast
    linear_combination 4 * h'

end RH.KissingSlope
