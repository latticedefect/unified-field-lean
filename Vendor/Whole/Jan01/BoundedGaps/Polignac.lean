import Vendor.Whole.Jan01.BoundedGaps.Gaps
import Vendor.Whole.Dec30.TwinPrime.TwinPrime

/-!
# Some even `h ≤ 246` is a Polignac number

Tom, 2027-01-01: "solve the twin primes".

`prime_gap_le_246` gives, past every bound, primes `p < q ≤ p + 246`. There are only 246 differences, so one difference occurs
infinitely often:

* **`exists_polignac_le_246`**: there is an even `h` with `2 ≤ h ≤ 246` and infinitely many primes `p` with `p + h` prime.
* `twinPrimeStatement_iff_polignac_two`: `RH.TwinPrime.TwinPrimeStatement` is the case `h = 2`.

What this does not say: which `h`. The proof is the pigeonhole principle on `prime_gap_le_246` and names no difference; `h = 2` is the
twin prime statement and is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundedGaps

/-- `h` is a Polignac number: infinitely many primes `p` have `p + h` prime. -/
def IsPolignac (h : ℕ) : Prop := {p : ℕ | p.Prime ∧ (p + h).Prime}.Infinite

/-- **Some even `h` with `2 ≤ h ≤ 246` is a Polignac number.** -/
theorem exists_polignac_le_246 (hAx : AxiomGap246) : ∃ h : ℕ, Even h ∧ 2 ≤ h ∧ h ≤ 246 ∧ IsPolignac h := by
  by_contra hne
  have hfin : ∀ h ∈ Set.Icc 1 246, ({p : ℕ | p.Prime ∧ (p + h).Prime} ∩ {p | Even h ∧ 2 ≤ h}).Finite := by
    intro h hh
    by_cases he : Even h ∧ 2 ≤ h
    · by_contra hinf
      exact hne ⟨h, he.1, he.2, hh.2, fun hf => hinf (hf.subset Set.inter_subset_left)⟩
    · have : ({p : ℕ | p.Prime ∧ (p + h).Prime} ∩ {p | Even h ∧ 2 ≤ h}) = ∅ := by
        ext p
        simp [he]
      rw [this]
      exact Set.finite_empty
  have hU : (⋃ h ∈ Set.Icc 1 246, ({p : ℕ | p.Prime ∧ (p + h).Prime} ∩ {p | Even h ∧ 2 ≤ h})).Finite :=
    (Set.finite_Icc 1 246).biUnion hfin
  have hA := (infinite_prime_gap_le_246 hAx).sdiff (Set.finite_singleton 2)
  refine hA (hU.subset ?_)
  rintro p ⟨⟨hp, q, hpq, hq, hle⟩, hp2⟩
  have hp2' : p ≠ 2 := hp2
  have hpo : Odd p := hp.odd_of_ne_two hp2'
  have hqo : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
  have hev : Even (q - p) := Nat.Odd.sub_odd hqo hpo
  have h2 : 2 ≤ q - p := by
    rcases hev with ⟨k, hk⟩
    omega
  refine Set.mem_iUnion₂.2 ⟨q - p, ⟨by omega, by omega⟩, ⟨hp, ?_⟩, hev, h2⟩
  rw [Nat.add_sub_cancel' hpq.le]
  exact hq

/-- **The twin prime statement is the case `h = 2`.** -/
theorem twinPrimeStatement_iff_polignac_two : RH.TwinPrime.TwinPrimeStatement ↔ IsPolignac 2 :=
  RH.TwinPrime.twinPrimeStatement_iff_infinite

#print axioms RH.BoundedGaps.exists_polignac_le_246
#print axioms RH.BoundedGaps.twinPrimeStatement_iff_polignac_two

end RH.BoundedGaps
