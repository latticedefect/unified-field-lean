import Vendor.Whole.Jan01.BoundedGaps.BV

/-!
# Infinitely many pairs of primes at most 246 apart

AxiomMath's `bombieriVinogradov_implies_prime_gap_le_246` (named `AxiomGap246`) with the tree's `bombieriVinogradov`; the same
for Maynard's 600.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundedGaps

/-- **Bounded gaps between primes: 246.** Past every `n₀` there are primes `p < q ≤ p + 246`. -/
theorem prime_gap_le_246 (hAx : AxiomGap246) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246 :=
  hAx bombieriVinogradov

/-- **Maynard's bound: 600.** -/
theorem prime_gap_le_600 (hAx : AxiomGap600) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 600 :=
  hAx bombieriVinogradov

/-- **Infinitely many primes `p` with another prime in `(p, p + 246]`.** -/
theorem infinite_prime_gap_le_246 (hAx : AxiomGap246) :
    {p : ℕ | p.Prime ∧ ∃ q, p < q ∧ q.Prime ∧ q ≤ p + 246}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
  obtain ⟨p, q, hp, hpq, hpP, hqP, hq⟩ := prime_gap_le_246 hAx (M + 1)
  have := hM ⟨hpP, q, hpq, hqP, hq⟩
  omega

#print axioms RH.BoundedGaps.prime_gap_le_246
#print axioms RH.BoundedGaps.prime_gap_le_600
#print axioms RH.BoundedGaps.infinite_prime_gap_le_246

end RH.BoundedGaps
