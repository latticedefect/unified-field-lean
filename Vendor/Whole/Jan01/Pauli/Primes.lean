import Vendor.Whole.Jan01.Pauli.Exclusion
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Exclusion for the primes: the numbers without a square

**In plain words.** The integers are the gas of the primes (`RH.TwoWorlds.primes_are_a_gas`): a number is a list of primes, and a prime may come many times. Let the primes be particles of the second kind. Then a list of primes can be found exactly if no prime comes twice, which is that the number has no square in it (`prime_once`). This is the second gas of `RH.PrimonGas.fermion_gas`, whose sum is `ζ(s)/ζ(2s)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Finset Matrix

variable {X : Type*} {n : ℕ}

/-- A list of places has some wave of the second kind that is not zero there exactly if no place comes twice. -/
theorem found_iff (x : Fin n → X) : (∃ Ψ : (Fin n → X) → ℂ, Anti Ψ ∧ Ψ x ≠ 0) ↔ Function.Injective x := by
  classical
  refine ⟨fun ⟨Ψ, h, h0⟩ i j hij => by_contra fun hne => h0 (no_two_alike h hne hij), fun h => ⟨slater fun i a => if a = x i then 1 else 0, slater_anti _, ?_⟩⟩
  have e : (of fun i j => if x j = x i then (1 : ℂ) else 0) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp only [of_apply, Matrix.one_apply, h.eq_iff, eq_comm]
  rw [slater, e, det_one]; exact one_ne_zero

/-- **The primes under exclusion are the numbers without a square.** -/
theorem prime_once (x : Fin n → Nat.Primes) : (∃ Ψ : (Fin n → Nat.Primes) → ℂ, Anti Ψ ∧ Ψ x ≠ 0) ↔ Squarefree (∏ i, (x i : ℕ)) := by
  have hp : ∀ p ∈ List.ofFn fun i => (x i : ℕ), p.Prime := fun p hp => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact (x i).2
  have h0 : (∏ i, (x i : ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (x i).2.ne_zero
  rw [found_iff, Nat.squarefree_iff_nodup_primeFactorsList h0, ← (Nat.primeFactorsList_unique (List.prod_ofFn (f := fun i => (x i : ℕ))) hp).nodup_iff, List.nodup_ofFn]
  exact ⟨fun h => Nat.Primes.coe_nat_injective.comp h, fun h i j hij => h (congrArg _ hij)⟩

end RH.Pauli

#print axioms RH.Pauli.prime_once
