import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime

/-!
# `g(X₀(p)) = 14` exactly at `p = 167, 173, 181`, over every prime

new-physics `fresh_start` 01:44, 00:932, 04:27 ("genus 14 gives 167, 173, 181"); the second reading, item 10. The tree had the
three values (`RH.ThesisCh5.VacuumPrime.genus_167`, `genus_shortlist`) and the thesis's list stops at 2000.

* `roots_quad_le_two`: a monic quadratic over `𝔽_p` has at most two roots, so `ν₂(p), ν₃(p) ≤ 2`.
* **`genus_fourteen`**: for every prime `p ≥ 5`, `g(X₀(p)) = 14` iff `p ∈ {167, 173, 181}`. At a prime the genus is
  `(p + 1)/12 − ν₂/4 − ν₃/3`, so genus 14 is `p + 1 = 168 + 3ν₂ + 4ν₃`; with `ν ≤ 2` that leaves nine numbers, and the primes
  among them are 167, 173, 181.
* With `CavityPrimes.cavity_and_genus`: 167 is the one among them with `Tr B(64) = 144`.
-/

set_option autoImplicit false

namespace RH.GenusFourteen

open ModularCurve Polynomial

/-- **A monic quadratic over `𝔽_p` has at most two roots.** -/
theorem roots_quad_le_two (p : ℕ) [Fact p.Prime] (b c : ZMod p) :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 + b * x + c = 0).card ≤ 2 := by
  classical
  set f : (ZMod p)[X] := C 1 * X ^ 2 + C b * X + C c with hf
  have hdeg : f.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hf0 : f ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact absurd hdeg (by norm_num)
  have h := card_le_degree_of_subset_roots (p := f) (Z := Finset.univ.filter fun x : ZMod p => x ^ 2 + b * x + c = 0)
    (by
      intro x hx
      rw [Finset.mem_val, Finset.mem_filter] at hx
      rw [mem_roots hf0, IsRoot, hf]
      simp [hx.2])
  omega

theorem nuTwo_le (p : ℕ) [Fact p.Prime] : nuTwo p ≤ 2 := by
  have h := roots_quad_le_two p 0 1
  simp only [zero_mul, add_zero] at h
  rw [nuTwo, RH.ThesisCh5.VacuumPrime.nu_card]
  exact h

theorem nuThree_le (p : ℕ) [Fact p.Prime] : nuThree p ≤ 2 := by
  have h := roots_quad_le_two p 1 1
  simp only [one_mul] at h
  rw [nuThree, RH.ThesisCh5.VacuumPrime.nu_card]
  exact h

/-- **Genus 14 at a prime is exactly 167, 173, 181.** -/
theorem genus_fourteen {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : genusFormula p = 14 ↔ p = 167 ∨ p = 173 ∨ p = 181 := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hg
    have h2 := nuTwo_le p
    have h3 := nuThree_le p
    rw [genusFormula, RH.ThesisCh5.VacuumPrime.psi_prime hp, cuspCount_prime hp] at hg
    have hq : ((p : ℚ) + 1) = 168 + 3 * (nuTwo p : ℚ) + 4 * (nuThree p : ℚ) := by push_cast at hg; linarith
    have hn : p + 1 = 168 + 3 * nuTwo p + 4 * nuThree p := by exact_mod_cast hq
    have hp' : p ∈ ({167, 170, 171, 173, 174, 175, 177, 178, 181} : Finset ℕ) := by
      interval_cases h : nuTwo p <;> interval_cases h' : nuThree p <;> simp <;> (try omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · norm_num at hp
    · norm_num at hp
    · simp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · simp
  · rintro (rfl | rfl | rfl)
    · exact RH.ThesisCh5.VacuumPrime.genus_167
    · exact RH.ThesisCh5.VacuumPrime.genus_shortlist.1
    · exact RH.ThesisCh5.VacuumPrime.genus_shortlist.2

end RH.GenusFourteen
