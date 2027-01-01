import Mathlib

/-!
# The rows at 3 and 5: the `L`-function sees an index, the rows decide each dimension

Mined from OpenAI's release of 31 December 2026, "The arithmetic tensor curve", paper XIII ("Mixed reciprocity and the
Bloch–Kato conjecture"), §1 and Proposition 8.1.

**Theirs.** Extend two trivial `ℓ`-adic lines by the Tate line, once by the Kummer classes of `(15, 1)` and once by those of
`(3, 5)`. In the local Kummer bases the valuations give the monodromy rows, zero away from `3` and `5`:

| | row at 3 | row at 5 | dim H⁰ | dim H¹_f |
|---|---|---|---|---|
| `(15, 1)` | `(1, 0)` | `(1, 0)` | 1 | 1 |
| `(3, 5)` | `(1, 0)` | `(0, 1)` | 0 | 0 |

The two primes together give the maps `(x, y) ↦ (x, x)` and `(x, y) ↦ (x, y)`; their kernels are `H⁰` and their cokernels
the Bloch–Kato Selmer groups. The Tate duals have identical `L`-functions, and the mixed order formula (their Theorem 1.1)
gives `ord = dim H¹_f − dim H⁰`, which is `0` in both.

**Proved here.**
* **`kummerRows`**: the matrix of valuations, row `i` the prime `ps i`, column `j` the class `a j`.
  **`rows_fifteen`**: for `(15, 1)` at `(3, 5)` it is `!![1, 0; 1, 0]`; **`rows_three_five`**: for `(3, 5)` it is `1`.
* **`index_zero`**: for every square matrix over `ℚ`, `dim ker = dim coker`: the difference the `L`-function sees is `0`.
* **`fifteen_dims`**: `dim ker = dim coker = 1` for `(15, 1)`; **`three_five_dims`**: both `0` for `(3, 5)`.

**What it teaches.** The order formula gives the difference `dim H¹_f − dim H⁰` and never either dimension: both examples
have index `0` and the same `L`-function. Which primes carry which rows decides the two dimensions separately: the class of
`15` puts the same row at both primes, so one combination of the two lines is invariant and one extension survives.

**Not proved here.** That the rows are the monodromy of the Kummer extension, and that kernel and cokernel are `H⁰` and `H¹_f`
(their Proposition 8.1), are OpenAI's; only the linear algebra and the valuations are here. Their pullback example (orders
`−1` and `0`) is not in this file.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KummerPhoton

open Module

/-- **The Kummer rows**: the valuation of the class `a j` at the prime `ps i`. -/
def kummerRows (ps a : Fin 2 → ℕ) : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => (padicValNat (ps i) (a j) : ℚ)

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem v3_15 : padicValNat 3 15 = 1 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat_primes (by norm_num)]

theorem v5_15 : padicValNat 5 15 = 1 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat_primes (by norm_num)]

theorem v3_5 : padicValNat 3 5 = 0 := padicValNat_primes (by norm_num)
theorem v5_3 : padicValNat 5 3 = 0 := padicValNat_primes (by norm_num)

/-- **The rows for `(15, 1)`**: `(1, 0)` at `3` and `(1, 0)` at `5`. -/
theorem rows_fifteen : kummerRows ![3, 5] ![15, 1] = !![1, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kummerRows, v3_15, v5_15]

/-- **The rows for `(3, 5)`**: `(1, 0)` at `3` and `(0, 1)` at `5`. -/
theorem rows_three_five : kummerRows ![3, 5] ![3, 5] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kummerRows, v3_5, v5_3, padicValNat_self]

/-- **The index is zero**: for every square matrix the kernel and the cokernel have the same dimension. -/
theorem index_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    finrank ℚ (LinearMap.ker A.mulVecLin) = finrank ℚ ((Fin n → ℚ) ⧸ LinearMap.range A.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A.mulVecLin)
  omega

/-- **`(15, 1)`: one invariant line and one extension.** -/
theorem fifteen_dims :
    finrank ℚ (LinearMap.ker (kummerRows ![3, 5] ![15, 1]).mulVecLin) = 1 ∧
      finrank ℚ ((Fin 2 → ℚ) ⧸ LinearMap.range (kummerRows ![3, 5] ![15, 1]).mulVecLin) = 1 := by
  rw [rows_fifteen]
  set A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 0]
  have hk : finrank ℚ (LinearMap.ker A.mulVecLin) = 1 := by
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro h
      rw [h, Submodule.mem_bot] at hmem
      have := congrFun hmem 1
      simp at this
    have hnt : LinearMap.ker A.mulVecLin ≠ ⊤ := by
      intro h
      have hm : (![1, 0] : Fin 2 → ℚ) ∈ LinearMap.ker A.mulVecLin := by rw [h]; trivial
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
      have := congrFun hm 0
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    have hpos : 0 < finrank ℚ (LinearMap.ker A.mulVecLin) := by
      rcases Nat.eq_zero_or_pos (finrank ℚ (LinearMap.ker A.mulVecLin)) with h | h
      · exact absurd (Submodule.finrank_eq_zero.1 h) hne
      · exact h
    have hle : finrank ℚ (LinearMap.ker A.mulVecLin) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.ker A.mulVecLin)
    have hne2 : finrank ℚ (LinearMap.ker A.mulVecLin) ≠ 2 := by
      intro h2
      apply hnt
      apply Submodule.eq_top_of_finrank_eq
      simpa using h2
    omega
  exact ⟨hk, (index_zero A) ▸ hk⟩

/-- **`(3, 5)`: no invariant line and no extension.** -/
theorem three_five_dims :
    finrank ℚ (LinearMap.ker (kummerRows ![3, 5] ![3, 5]).mulVecLin) = 0 ∧
      finrank ℚ ((Fin 2 → ℚ) ⧸ LinearMap.range (kummerRows ![3, 5] ![3, 5]).mulVecLin) = 0 := by
  rw [rows_three_five]
  have hk : finrank ℚ (LinearMap.ker (1 : Matrix (Fin 2) (Fin 2) ℚ).mulVecLin) = 0 := by
    rw [Matrix.mulVecLin_one, LinearMap.ker_id]
    simp
  exact ⟨hk, (index_zero _) ▸ hk⟩

end RH.KummerPhoton

#print axioms RH.KummerPhoton.rows_fifteen
#print axioms RH.KummerPhoton.rows_three_five
#print axioms RH.KummerPhoton.index_zero
#print axioms RH.KummerPhoton.fifteen_dims
#print axioms RH.KummerPhoton.three_five_dims
