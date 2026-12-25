import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof

/-!
# D9: Chebotarev twice, OpenAI's side made unconditional

`dag/plans/2026-12-25_big_picture.md` §5 D9: OpenAI's band form against grh-compact's `chebotarev`; only `auxPrime` is used.

**The two statements, as they are on disk.**
* OpenAI (`Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Chebotarev.lean`): the structure
  `Primes.Chebotarev K` for `K` Galois over `ℚ`, with a `band` field (a lower bound for the Frobenius prime weight of every
  `g ∈ Gal(K/ℚ)` on every band of scales) and an `auxPrime` field (eventually in `m` a prime with `m² ≤ log p ≤ 2m²` that
  splits completely in `K`, `Primes.Splits K p`: every place over `p` has degree 1). Proved as
  `Primes.chebotarev K : FrobAnalytic K → Chebotarev K` (`ChebotarevProof.lean`), and `FrobAnalytic K` is proved for every
  Galois number field `K ⊂ ℂ` as `Primes.frobAnalytic` (`FrobHecke.lean`, from OpenAI's class field theory and Hecke
  `L`-functions).
* grh-compact (`Ports/GrhCompact/Lib/ClassField/Chebotarev/FrobeniusFilter.lean`): `chebotarev`, the existence form: for a
  nonempty open `W ⊂ Gal(Ω/K)` and a finite set `S` of places there is `v ∉ S` of prime norm with a place `A` over it all of
  whose arithmetic Frobenius elements lie in `W`. No density, no window.
* Already joined in the tree: `RH.CyclotomicStitch.Primes.auxPrime_cyclotomic_of_grhCompact`
  (`Vendor/Whole/Dec24/CyclotomicStitch/PrimeWindows.lean`) supplies the `auxPrime` field at every cyclotomic field from
  grh-compact's prime in a log-window (`exists_prime_modEq_one_log_mem`, not from its `chebotarev`). `RH.GluedGenus.chebotarev_frob`
  (`Vendor/Dec12/FrobBridge.lean`) carries grh-compact's `chebotarev` to Mathlib's `IsArithFrobAt` on the algebraic integers.

**New here.**
* **`openai_chebotarev`**: `Primes.Chebotarev K` with no hypothesis, for every Galois number field `K ⊂ ℂ`: OpenAI's two
  theorems composed (no tree file did this; the tree used only `auxPrime` at cyclotomic fields, from grh-compact).
* **`split_primes_unbounded`**: from its `auxPrime` field, for every `N` a prime `p > N` splits completely in `K`. This is the
  statement where the two Chebotarevs meet: grh-compact's `chebotarev` at `W` the open subgroup fixing `K` gives it too.

**Where the two do not yet meet, exactly.** grh-compact's output is a Frobenius element in its valuation-ring form
(`IsFrob A q σ` on `Ω = AlgebraicClosure ℚ`), or, through `FrobBridge`, Mathlib's `IsArithFrobAt` at a prime of `ℤ̄`;
OpenAI's `Splits K p` speaks of the `FinPlace`s of a field `K` that is an `IntermediateField ℚ ℂ`. The map missing is: a
Frobenius element at `p` (in either form) that fixes `K`, at a prime unramified in `K`, gives `v.deg = 1` at every place `v` of
`K` over `p`. It needs an embedding of `K` into `AlgebraicClosure ℚ` and the comparison of OpenAI's `FinPlace.deg` with Mathlib's
inertia degree; neither is in the tree. The band field has no counterpart on grh-compact's side, which proves no density.

**Triviality check.** `openai_chebotarev` is a composition of two imported theorems, proved for every `K` (not an instance
check). `split_primes_unbounded` is not vacuous: its conclusion is an existence statement drawn from a field of the structure.
-/

set_option autoImplicit false

namespace RH.InputJoins.Rest

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Filter

/-- **OpenAI's Chebotarev with no hypothesis**, for every Galois number field `K ⊂ ℂ`: their `chebotarev` on their
`frobAnalytic`. -/
theorem openai_chebotarev (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] : Chebotarev K :=
  chebotarev K (frobAnalytic K)

/-- **Split primes are unbounded**, from the `auxPrime` field: for every `N` there is a prime `p > N` that splits completely
in `K`. -/
theorem split_primes_unbounded (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] (N : ℕ) :
    ∃ p : Nat.Primes, N < (p : ℕ) ∧ Splits K p := by
  have h := ((openai_chebotarev K).auxPrime.and (eventually_ge_atTop (max 1 (Real.log N + 1)))).exists
  obtain ⟨m, ⟨p, hp1, -, hsplit⟩, hm⟩ := h
  refine ⟨p, ?_, hsplit⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : Real.log N + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hlog : Real.log N < Real.log (p : ℕ) := by nlinarith
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · rw [h0]; exact p.prop.pos
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact_mod_cast (Real.log_lt_log_iff hNr (by exact_mod_cast p.prop.pos)).mp hlog

end RH.InputJoins.Rest

#print axioms RH.InputJoins.Rest.openai_chebotarev
#print axioms RH.InputJoins.Rest.split_primes_unbounded
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobAnalytic
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.chebotarev
