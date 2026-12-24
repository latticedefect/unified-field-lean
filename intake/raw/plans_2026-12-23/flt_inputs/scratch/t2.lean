import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Lib.ClassField.Places.DecompositionLocal

open IsLocalRing NumberField

theorem frob_exists_Ω (p : Nat.Primes) :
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

theorem frob_exists :
    RHIntake.FLTInputs.ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure :=
  frob_exists_Ω

#print axioms frob_exists
