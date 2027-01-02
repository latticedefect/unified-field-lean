import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicFE

/-!
# The class number formula of a cyclotomic field is a product over its characters

For a number field `K` the number `Res_{s=1} ζ_K(s)` holds the class number, the regulator, the discriminant and the roots of unity: `2^{r₁}(2π)^{r₂} R h/(w √|D|)` (Mathlib's `dedekindZeta_residue`). Each character `χ ≠ 1` has the one number `L(1, χ)`.

* **`residue_prime`**: for `ℚ(ζ_p)`, `p` prime, the residue is `∏_{χ ≠ 1} L(1, χ)`, over the `p − 2` characters modulo `p` that are not trivial.
* **`residue_every`**: for `ℚ(ζ_N)`, every `N`, the same with the places over `N` taken out on both sides: `Res · ∏_{v ∣ N}(1 − 1/Nv) = ∏_{p ∣ N}(1 − 1/p) · ∏_{χ ≠ 1} L(1, χ)`.

**What was there**, used by name: `RH.CyclotomicStitch.dedekindZeta_mul_omitDen`, `RH.CyclotomicStitch.FE.omitDen_eq` (the zeta functions, right of 1), and the formula for a field with one character, `RH.GasCharge.field_charge_char`. Item 4 of `dag/plans/2027-01-01_gas_charge_number_field_latches_todo.md`.

**What it teaches.** In the gas of the primes of a cyclotomic field each character is one charge, and at the temperature where the gas of the numbers breaks down each charge gives one finite factor. The class number is in the product of them and in no single one.

**Triviality check.** Both sides are continuous at 1, and the zeta functions were known to agree right of it. The depth is the class number formula, which is Mathlib's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.CyclotomicResidue

open NumberField Filter Topology RH.CyclotomicStitch

theorem to_one : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rwa [Complex.ofReal_one] at h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s ≠ 1 := ne_of_gt hs
    exact Complex.ofReal_ne_one.2 h

/-- **The class number formula of `ℚ(ζ_N)` as a product over the characters modulo `N`**, the places over `N` taken out on both sides. -/
theorem residue_every (N : ℕ) [NeZero N] :
    ((dedekindZeta_residue (CyclotomicField N ℚ) : ℝ) : ℂ) * omitDen (CyclotomicField N ℚ) N 1 =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), χ.LFunction 1 := by
  have l : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta (CyclotomicField N ℚ) s * omitDen (CyclotomicField N ℚ) N s) (𝓝[>] 1)
      (𝓝 (((dedekindZeta_residue (CyclotomicField N ℚ) : ℝ) : ℂ) * omitDen (CyclotomicField N ℚ) N 1)) :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT (CyclotomicField N ℚ)).mul
      (((differentiable_omitDen (K := CyclotomicField N ℚ) (N := N)).continuous.tendsto 1).comp (to_one.mono_right nhdsWithin_le_nhds))
  have r : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * DirichletCharacter.LFunctionTrivChar N s) * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), χ.LFunction s) (𝓝[>] 1)
      (𝓝 ((∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), χ.LFunction 1)) := by
    refine (DirichletCharacter.LFunctionTrivChar_residue_one.comp to_one).mul (tendsto_finsetProd _ fun χ hχ => ?_)
    exact ((DirichletCharacter.differentiable_LFunction (Finset.ne_of_mem_erase hχ)).continuous.tendsto 1).comp (to_one.mono_right nhdsWithin_le_nhds)
  refine tendsto_nhds_unique l (r.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 : 1 < (s : ℂ).re := by rw [Complex.ofReal_re]; exact hs
  rw [mul_assoc, mul_assoc, dedekindZeta_mul_omitDen h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N))]

/-- **The class number formula of `ℚ(ζ_p)`**: the residue of its zeta function is the product of `L(1, χ)` over the characters that are not trivial. -/
theorem residue_prime (p : ℕ) [hp : Fact p.Prime] [NeZero p] :
    ((dedekindZeta_residue (CyclotomicField p ℚ) : ℝ) : ℂ) = ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction 1 := by
  have h := residue_every p
  have o : omitDen (CyclotomicField p ℚ) p 1 = 1 - (p : ℂ)⁻¹ := by rw [FE.omitDen_eq p 1, Complex.cpow_neg_one]
  have n0 : 1 - (p : ℂ)⁻¹ ≠ 0 := by rw [← o]; exact omitDen_ne_zero (by norm_num)
  rw [o, Nat.Prime.primeFactors hp.out, Finset.prod_singleton, mul_comm] at h
  exact mul_left_cancel₀ n0 h

end RH.NightQuantum.CyclotomicResidue

#print axioms RH.NightQuantum.CyclotomicResidue.residue_every
#print axioms RH.NightQuantum.CyclotomicResidue.residue_prime
