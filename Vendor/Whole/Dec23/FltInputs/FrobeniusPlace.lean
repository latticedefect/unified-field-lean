import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Lib.ClassField.Places.DecompositionLocal

open IsLocalRing NumberField

namespace RH.FltInputs

/-- Over each prime `p` there is a valuation subring `A` of grh-compact's `Ω = ℚ̄` with `p` in its maximal ideal and a
`σ ∈ Gal(Ω/ℚ)` stabilising `A` that acts on the residue field of `A` as `x ↦ x ^ p`: `A` is grh-compact's chosen place
over the place of `ℚ` of norm `p`, `σ` its Frobenius `IsFrob`, and `σ x − x ^ p` in the maximal ideal for `x ∈ A` is
the residue identity. On the proof path: it is the input
`ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` read on `Ω`, which supplies the place over `q`
and the Frobenius at `ℓ` of the Eichler–Shimura and Brandt doors. -/
theorem exists_liesOverPrime_isFrobeniusAt_Ω (p : Nat.Primes) :
    ∃ (A : ValuationSubring Ω) (σ : Ω ≃ₐ[ℚ] Ω), A.LiesOverPrime (p : ℕ) ∧ A.IsFrobeniusAt σ (p : ℕ) := by
  obtain ⟨v, ⟨hvq, -⟩, -, -⟩ := exists_rat_place_of_prime p.2
  have hA := FinPlace.isPlaceOver_placeOver (K := ℚ) v
  obtain ⟨φ, hφ⟩ := hA.exists_isFrob Gal(Ω/ℚ)
  refine ⟨placeOver v, φ, ?_, hφ.1, ?_⟩
  · have hmem : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
      have := Ideal.absNorm_mem v.asIdeal
      rw [show Ideal.absNorm v.asIdeal = (p : ℕ) from hvq] at this
      exact this
    have := (hA ((p : ℕ) : 𝓞 ℚ)).2 hmem
    unfold ValuationSubring.LiesOverPrime
    rw [ValuationSubring.mem_nonunits_iff]
    simpa using this
  · intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [← IsLocalRing.ResidueField.residue_smul, ← map_pow]
    apply Ideal.Quotient.eq.2
    rw [ValuationSubring.valuation_lt_one_iff]
    have h2 := hφ.2 (a : Ω) ((placeOver v).valuation_le_one a)
    rw [show v.q = (p : ℕ) from hvq] at h2
    exact h2

/-- For every prime `p`, a valuation subring of `AlgebraicClosure ℚ` lying over `p` and a Frobenius at `p` for it:
`exists_liesOverPrime_isFrobeniusAt_Ω`, as `Ω` is `AlgebraicClosure ℚ`. On the proof path: it is the input
`ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` of the Brandt Ramanujan and Eichler–Shimura doors. -/
theorem valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure :
    RHIntake.FLTInputs.ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure :=
  exists_liesOverPrime_isFrobeniusAt_Ω

end RH.FltInputs
