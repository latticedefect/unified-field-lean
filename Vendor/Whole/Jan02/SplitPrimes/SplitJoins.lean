import Vendor.Whole.Jan02.SplitPrimes.SplitPrimes
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev

/-!
# The split-prime count gives OpenAI's auxiliary split prime

OpenAI's qualitative Chebotarev (`OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev`, composed in the tree as
`RH.InputJoins.RestD9.openai_chebotarev`) has two fields: a lower bound for each Frobenius class, and `auxPrime`, a prime
that splits completely in every window `m² ≤ log p ≤ 2m²`. Their proof of the second goes through Hecke characters and a
Tauberian theorem, for fields inside `ℂ`.

* **`splits_iff`**: their `Primes.Splits K p` (every place over `p` has degree `e f = 1`) is `RH.SplitPrimes.Splits K p`.
* **`aux_prime`**: their `auxPrime` condition, for every Galois number field `K`, from `RH.SplitPrimes.split_window`,
  whose window `(t, t + A (1 + t)² e^{−t/2}]` is much shorter than `[m², 2m²]`.
* `split_primes_unbounded`: for every `N` a prime above `N` splits completely, for every Galois `K` (in the tree before
  only for `K ⊂ ℂ`, `RH.InputJoins.RestD9.split_primes_unbounded`).

**What it teaches.** The one thing about the split primes that OpenAI needed from Chebotarev is a consequence of
counting them as the primes are counted.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SplitPrimes

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta OAI.NumberTheory.RankCircuits.PNT
open OAI.NumberTheory.Transcendence.Arith NumberField Filter

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem liesOver_of_resPrime {p : Nat.Primes} (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) (hv : v.resPrime = p) : v.asIdeal.LiesOver (bp p) :=
  ⟨by rw [FinPlace.under_int, hv]; rfl⟩

/-- **OpenAI's splitting is this file's.** -/
theorem splits_iff (p : Nat.Primes) : Splits K p ↔ OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits K p := by
  constructor
  · rintro ⟨he, hf⟩ v hv
    haveI := liesOver_of_resPrime K v hv
    have e1 : v.e = 1 := by
      rw [FinPlace.e, ← Ideal.ramificationIdxIn_eq_ramificationIdx (bp p) v.asIdeal Gal(K/ℚ)]; exact he
    have f1 : v.f = 1 := by
      rw [FinPlace.f, ← Ideal.inertiaDegIn_eq_inertiaDeg (bp p) v.asIdeal Gal(K/ℚ)]; exact hf
    rw [FinPlace.deg, e1, f1]
  · intro h
    obtain ⟨P, hP⟩ : ((bp p).primesOver (𝓞 K)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (gfac_pos K p).ne'
    have hPp : P.IsPrime := hP.1
    have hlies : P.LiesOver (bp p) := hP.2
    let v : OAI.NumberTheory.Transcendence.Arith.FinPlace K := ⟨P, hPp, Ideal.ne_bot_of_mem_primesOver (bp_nonzero p) hP⟩
    have hv : v.resPrime = p := by
      have k := FinPlace.under_int v
      have k2 : v.asIdeal.under ℤ = bp p := hlies.over.symm
      rw [k2, bp, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at k
      exact Subtype.ext (by simpa using k.symm)
    have hd := h v hv
    rw [FinPlace.deg, mul_eq_one] at hd
    refine ⟨?_, ?_⟩
    · rw [efac, Ideal.ramificationIdxIn_eq_ramificationIdx (bp p) P Gal(K/ℚ)]; exact hd.1
    · rw [ffac, Ideal.inertiaDegIn_eq_inertiaDeg (bp p) P Gal(K/ℚ)]; exact hd.2

/-- **OpenAI's `auxPrime`, from the count of the split primes**, for every Galois number field. -/
theorem aux_prime : ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
    m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits K p := by
  obtain ⟨A, T, -, hw⟩ := split_window K
  filter_upwards [eventually_ge_atTop (max T 1)] with m hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmm : m ≤ m ^ 2 := by nlinarith
  obtain ⟨hsmall, p, hs, h1, h2⟩ := hw (m ^ 2) (le_trans (le_max_left _ _) (hm.trans hmm))
  refine ⟨p, h1.le, ?_, (splits_iff K p).1 hs⟩
  have : (1 : ℝ) ≤ m ^ 2 := by nlinarith
  change logp p ≤ 2 * m ^ 2
  linarith

/-- **Infinitely many primes split completely**, in every Galois number field. -/
theorem split_primes_unbounded (N : ℕ) : ∃ p : Nat.Primes, N < p.val ∧ Splits K p := by
  obtain ⟨A, T, -, hw⟩ := split_window K
  obtain ⟨-, p, hs, h1, -⟩ := hw (max T (Real.log (N + 1))) (le_max_left _ _)
  refine ⟨p, ?_, hs⟩
  have h : Real.log (N + 1) < Real.log p.val := (le_max_right _ _).trans_lt h1
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have := (Real.log_lt_log_iff (by positivity) hp).1 h
  exact_mod_cast (show (N : ℝ) < p.val by linarith)

end RH.SplitPrimes

#print axioms RH.SplitPrimes.splits_iff
#print axioms RH.SplitPrimes.aux_prime
#print axioms RH.SplitPrimes.split_primes_unbounded
