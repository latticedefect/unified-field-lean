import Vendor.Whole.Jan02.PrimeClusters.Consequences
import Vendor.Whole.Jan02.PrimeClusters.ThetaBV
import Vendor.Whole.Jan01.BoundedGaps.Polignac

/-!
# Maynard–Tao, with no hypothesis

Tom, 2027-01-02: "do both please". DeepMind's sieve (`ProgressionClusters.lean`, ported) asks for one input, Bombieri–Vinogradov, and the tree has it
from its GRH (`ThetaBV.lean`).

* **`maynard_tao`**: for every `m` there is `k` such that every admissible set of `k` or more numbers, moved by infinitely many `n`, holds `m` primes;
  `maynard_tao_class`: with `n` in a given class.
* **`primes_together`**: for every `m`, every `q` and every class `a` prime to `q`, bounded intervals hold `m` primes `≡ a mod q`, past every bound.
* **`bounded_gaps`**, `bounded_gaps_class`: two primes at a bounded distance, past every bound. `RH.BoundedGaps.prime_gap_le_246` names the number 246,
  from AxiomMath's theorem as a named statement; here no number is named and nothing is assumed.
* **`polignac_multiple`**: for every `q` there is a Polignac number divisible by `q`; **`polignac_infinite`**: there are infinitely many.

What this does not say: that `2` is one of them. A tuple of two members is too short for the theorem, and `k` is not computed.
-/

set_option autoImplicit false

namespace RH.PrimeClusters

open Finset RH.BoundedGaps

/-- **Maynard–Tao.** -/
theorem maynard_tao (m : ℕ) : ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S ⊆ H, m ≤ S.card ∧ ∀ h ∈ S, (n + h).Prime := by
  obtain ⟨k, -, hk⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq_ge thetaBombieriVinogradov m
  refine ⟨k, fun H hc hadm N => ?_⟩
  obtain ⟨n, hN, -, hm⟩ := hk H hc hadm (W₀ := 1) (b₀ := 0) le_rfl (fun _ _ => Nat.coprime_one_right _) N
  exact ⟨n, hN, _, filter_subset _ _, hm, fun h hh => (mem_filter.1 hh).2⟩

/-- **Maynard–Tao in a progression.** -/
theorem maynard_tao_class (m : ℕ) : ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
    ∀ q a : ℕ, 1 ≤ q → (∀ h ∈ H, (a + h).Coprime q) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ a [MOD q] ∧ ∃ S ⊆ H, m ≤ S.card ∧ ∀ h ∈ S, (n + h).Prime := by
  obtain ⟨k, -, hk⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq_ge thetaBombieriVinogradov m
  refine ⟨k, fun H hc hadm q a hq hcop N => ?_⟩
  obtain ⟨n, hN, hna, hm⟩ := hk H hc hadm hq hcop N
  exact ⟨n, hN, hna, _, filter_subset _ _, hm, fun h hh => (mem_filter.1 hh).2⟩

/-- **`m` primes in one class in a bounded interval, past every bound.** -/
theorem primes_together {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (m : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S ⊆ Icc n (n + B), m ≤ S.card ∧ ∀ p ∈ S, p.Prime ∧ p ≡ a [MOD q] := by
  obtain ⟨B, hB⟩ := clusters_in_class thetaBombieriVinogradov hq ha m
  refine ⟨B, fun N => ?_⟩
  obtain ⟨n, hN, hm⟩ := hB N
  exact ⟨n, hN, _, filter_subset _ _, hm, fun p hp => (mem_filter.1 hp).2⟩

/-- **Bounded gaps between primes in any class.** -/
theorem bounded_gaps_class {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ p p' : ℕ, N ≤ p ∧ p < p' ∧ p' ≤ p + B ∧ p.Prime ∧ p'.Prime ∧ p ≡ a [MOD q] ∧ p' ≡ a [MOD q] :=
  pair_in_class thetaBombieriVinogradov hq ha

/-- **Bounded gaps between primes**, with no hypothesis and no number named. -/
theorem bounded_gaps : ∃ B : ℕ, ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + B := by
  obtain ⟨B, hB⟩ := bounded_gaps_class (q := 1) (a := 1) le_rfl (Nat.coprime_one_right _)
  refine ⟨B, fun n₀ => ?_⟩
  obtain ⟨p, q, h1, h2, h3, h4, h5, -⟩ := hB n₀
  exact ⟨p, q, h1, h2, h4, h5, h3⟩

/-- **Every admissible set with enough members has two whose difference is a Polignac number.** -/
theorem polignac_in_admissible : ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ IsPolignac (b - a) :=
  recurring_difference thetaBombieriVinogradov

/-- **A Polignac number divisible by any given `q`.** -/
theorem polignac_multiple {q : ℕ} (hq : 1 ≤ q) : ∃ h : ℕ, 0 < h ∧ q ∣ h ∧ IsPolignac h :=
  recurring_multiple thetaBombieriVinogradov hq

/-- **There are infinitely many Polignac numbers.** -/
theorem polignac_infinite : {h : ℕ | 0 < h ∧ IsPolignac h}.Infinite :=
  recurring_infinite thetaBombieriVinogradov

end RH.PrimeClusters

#print axioms RH.PrimeClusters.thetaBombieriVinogradov
#print axioms RH.PrimeClusters.maynard_tao
#print axioms RH.PrimeClusters.maynard_tao_class
#print axioms RH.PrimeClusters.primes_together
#print axioms RH.PrimeClusters.bounded_gaps_class
#print axioms RH.PrimeClusters.bounded_gaps
#print axioms RH.PrimeClusters.polignac_in_admissible
#print axioms RH.PrimeClusters.polignac_multiple
#print axioms RH.PrimeClusters.polignac_infinite
