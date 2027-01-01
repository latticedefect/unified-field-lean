import Vendor.Whole.Jan01.CavityPrimes.Count
import Vendor.Whole.Jan01.EichlerTrace.Assembly
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime

/-!
# `Tr B(64) = 144` at 167 and 431 only, in the quaternion algebra; with the genus, 167 alone

Joins of `CavityPrimes.Count` to the tree:
* **`gross_trace_144`**: for every prime `p ≥ 5`, every definite quaternion algebra over `ℚ` ramified exactly at `p` and every
  maximal order, Gross's `Tr B(64) = Σ_{[x]} #{γ ∈ O_x : nrd γ = 64}/|O_x^×|` is 144 exactly at 167 and 431 (by
  `RH.EichlerTrace.eichler_trace_formula`).
* **`four_levels`**: Eichler's sum gives `144, 117, 159, 141` at 167, 163, 173, 181, the traces of the tree's Brandt matrices
  `Tr p₆(B₂)` in `RH.ThesisCh5.VacuumPrime.cavity_lock`: the class-number route and the matrices agree.
* **`cavity_and_genus`**: 431 has genus 36 (`genus_431`), so among all primes `p ≥ 5`, `Tr B(64) = 144` together with
  `g(X₀(p)) = 14` holds at 167 alone. The thesis's C5 and C6 (ch. 5 §5.4, `vacuum_prime_conditions`, stated there at four
  levels) single out 167 among every prime.
-/

set_option autoImplicit false

namespace RH.CavityPrimes

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.EichlerTrace

attribute [local instance 10000] Int.instDecidableEq instDecidableEqRat

variable {a b : ℚ}

/-- **Gross's `Tr B(64)` is 144 exactly at 167 and 431.** -/
theorem gross_trace_144 (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    grossTrace Λ 64 = 144 ↔ p = 167 ∨ p = 431 := by
  rw [eichler_trace_formula p h5 hdef Λ hΛ 64 (by norm_num)]
  exact cavity_primes hp.out h5

/-- `Tr B(64)` with Euler's criterion in `ℕ`. -/
theorem eichlerSumP_64_nat {p : ℕ} (hp : 1 < p) :
    eichlerSumP p 64 = ((p : ℚ) - 1) / 12 + (L64.map fun we => we.1 * ((1 - (eichlerNat p we.2 : ℚ)) / 2)).sum := by
  have hsym : ∀ e, eichlerSym p e = eichlerNat p e := fun e => by
    unfold eichlerSym eichlerNat; rw [eulerSym_eq_eulerNat hp]
  rw [eichlerSumP_64]
  simp only [hsym]

set_option maxRecDepth 100000 in
/-- **The class numbers and the tree's Brandt matrices agree** at the four levels of `cavity_lock`. -/
theorem four_levels :
    eichlerSumP 167 64 = 144 ∧ eichlerSumP 163 64 = 117 ∧ eichlerSumP 173 64 = 159 ∧ eichlerSumP 181 64 = 141 ∧
      ((RH.MeasurementFrobenius.heckePowM 2 (RH.ThesisCh4.Cascade.Bm RH.FillM8.c167) 6).trace = 144 ∧
        (RH.MeasurementFrobenius.heckePowM 2 (RH.ThesisCh4.Cascade.Bm RH.FillM8.c163) 6).trace = 117 ∧
        (RH.MeasurementFrobenius.heckePowM 2 (RH.ThesisCh4.Cascade.Bm RH.FillM8.c173) 6).trace = 159 ∧
        (RH.MeasurementFrobenius.heckePowM 2 (RH.ThesisCh4.Cascade.Bm RH.FillM8.c181) 6).trace = 141) := by
  refine ⟨?_, ?_, ?_, ?_, RH.ThesisCh5.VacuumPrime.cavity_lock⟩ <;>
    (rw [eichlerSumP_64_nat (by norm_num)]; decide +kernel)

open ModularCurve in
/-- **`g(X₀(431)) = 36`**: `431 ≡ 11 (mod 12)`, so `(431 + 1)/12`. -/
theorem genus_431 : genusFormula 431 = 36 := by
  have h2 : nuTwo 431 = 0 := by rw [nuTwo, RH.ThesisCh5.VacuumPrime.nu_card]; decide
  have h3 : nuThree 431 = 0 := by rw [nuThree, RH.ThesisCh5.VacuumPrime.nu_card]; decide
  rw [genusFormula, RH.ThesisCh5.VacuumPrime.psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]
  norm_num

open ModularCurve in
/-- **With the genus, 167 alone**: among all primes `p ≥ 5`, `Tr B(64) = 144` and `g(X₀(p)) = 14` hold together only at 167. -/
theorem cavity_and_genus {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (eichlerSumP p 64 = 144 ∧ genusFormula p = 14) ↔ p = 167 := by
  rw [cavity_primes hp h5]
  constructor
  · rintro ⟨h | h, hg⟩
    · exact h
    · subst h
      rw [genus_431] at hg
      norm_num at hg
  · rintro rfl
    exact ⟨Or.inl rfl, RH.ThesisCh5.VacuumPrime.genus_167⟩

end RH.CavityPrimes
