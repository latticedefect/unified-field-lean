module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M39212.lean`, readable `P/Framework/ArakelovDegreeBounds/MapDegreeDefects/HasSumLogMulPadicValInt.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import Mathlib

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w357961

theorem w000981 (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  have h : HasSum (fun p : ℕ => (q.natAbs.factorization p : ℝ) * Real.log p) (Real.log |(q : ℝ)|) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by rw [Finsupp.notMem_support_iff.1 hp]; simp
  have h' := (hasSum_subtype_iff_of_support_subset (s := {p | p.Prime}) fun p hp => by
    by_contra hpr
    exact hp (by simp [Nat.factorization_eq_zero_of_not_prime _ hpr])).2 h
  refine HasSum.congr_fun h' fun ℓ => ?_
  rw [padicValInt, ← Nat.factorization_def _ ℓ.2, mul_comm]
  rfl

end w357961

end AlpogeP05  -- PORT: see the namespace line
