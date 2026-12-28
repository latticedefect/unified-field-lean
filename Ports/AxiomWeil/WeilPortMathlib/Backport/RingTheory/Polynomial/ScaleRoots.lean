-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Polynomial.ScaleRoots` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

@[expose] public section

variable {R : Type*}

namespace Polynomial

section CommSemiring

variable [CommSemiring R]

-- PORT: 16edf57 (copied)
lemma scaleRoots_aeval_smul {S} [CommSemiring S] [Algebra S R] {p : S[X]} (r : R) (s : S) :
    (p.scaleRoots s).aeval (s • r) = s ^ p.natDegree • p.aeval r := by
  simp_rw [Algebra.smul_def, map_pow]
  exact scaleRoots_eval₂_mul _ _ _

end CommSemiring

end Polynomial
