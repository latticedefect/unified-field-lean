import Vendor.Whole.Jan01.EichlerTrace.Assembly
import Vendor.Whole.Jan01.EichlerTrace.PartE

/-!
# `tr B₅² = 124, 178, 200` at the lepton levels 197, 263, 349, and `136` at 167, from Eichler's trace formula

Thesis chapter 9 (September text) §9.3.8, work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md` item 148: the chapter says
the four-force trace-squared identities are 167-exclusive, because "at 197/263/349 the `Tr(B₅²)` values are `124/178/200`, none
giving `137` on the `+1` shift". The tree had only `B₂` at those levels; Eichler's trace formula (`brandt_trace_sq`, this folder)
gives the trace of the square of the Brandt matrix at `5` at every prime level, with no table.

* **`trace_B5_sq`**: for the definite quaternion algebra ramified exactly at `p` (any `a, b` with
  `IsDefiniteRamifiedExactlyAt a b p`), any maximal order, the Brandt matrix `B(5)` of FLT's class set has
  `tr B(5)² = T(25) + 5h`: `136` at 167, `124` at 197, `178` at 263, `200` at 349. The class numbers are `15, 17, 23, 29`.
* So `tr B₅² + 1 = 137` at 167 and `125, 179, 201` at the lepton levels, so the chapter's claim holds against them; over all prime
  levels it holds at 167 and 191 (`RH.E8Level.plus_one_137_iff`).

**Why things are.** `tr B(5)²` counts the pairs of 5-steps that return, i.e. the elements of norm 25 in the classes' left orders
(each weighted by `1/|O^×|`) plus the `5h` backtracking returns; Eichler's formula counts the first by the quadratic orders that
embed, `Σ_{s² ≤ 100} H_p(100 − s²)`, a sum of class numbers weighted by whether `p` is inert in them.
-/

set_option autoImplicit false

namespace RH.EichlerTrace

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

variable {a b : ℚ}

/-- `tr B(5)² = T(25) + 5h` at a prime level `p ≠ 5`. -/
theorem trace_B5_sq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hp5 : p ≠ 5) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) =
      eichlerSumP p 25 + 5 * eichlerSumP p 1 := by
  have := brandt_trace_sq p hp hdef Λ hΛ 5 Nat.prime_five (Ne.symm hp5)
  rw [this]; norm_num

/-- **The four levels.** -/
theorem trace_B5_sq_levels :
    (∀ (hdef : IsDefiniteRamifiedExactlyAt a b 167) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
        [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))],
        haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
        (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
          classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) = 136) ∧
      (∀ (hdef : IsDefiniteRamifiedExactlyAt a b 197) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
        [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))],
        haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
        (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
          classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) = 124) ∧
      (∀ (hdef : IsDefiniteRamifiedExactlyAt a b 263) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
        [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))],
        haveI : Fact (Nat.Prime 263) := ⟨by norm_num⟩
        (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
          classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) = 178) ∧
      (∀ (hdef : IsDefiniteRamifiedExactlyAt a b 349) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
        [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))],
        haveI : Fact (Nat.Prime 349) := ⟨by norm_num⟩
        (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
          classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) = 200) := by
  obtain ⟨v167, v197, v263, v349, h197, h263, h349⟩ := eichlerSumP_values
  have h167 : eichlerSumP 167 1 = 15 := by decide +kernel
  refine ⟨fun hdef Λ hΛ _ => ?_, fun hdef Λ hΛ _ => ?_, fun hdef Λ hΛ _ => ?_, fun hdef Λ hΛ _ => ?_⟩
  · haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
    rw [trace_B5_sq 167 (by norm_num) (by norm_num) hdef Λ hΛ, v167, h167]; norm_num
  · haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
    rw [trace_B5_sq 197 (by norm_num) (by norm_num) hdef Λ hΛ, v197, h197]; norm_num
  · haveI : Fact (Nat.Prime 263) := ⟨by norm_num⟩
    rw [trace_B5_sq 263 (by norm_num) (by norm_num) hdef Λ hΛ, v263, h263]; norm_num
  · haveI : Fact (Nat.Prime 349) := ⟨by norm_num⟩
    rw [trace_B5_sq 349 (by norm_num) (by norm_num) hdef Λ hΛ, v349, h349]; norm_num

/-- The `+1` shift: `137` only at 167 among the four. -/
theorem plus_one_shift : (136 + 1 : ℕ) = 137 ∧ (124 + 1 : ℕ) ≠ 137 ∧ (178 + 1 : ℕ) ≠ 137 ∧ (200 + 1 : ℕ) ≠ 137 := by decide

end RH.EichlerTrace
