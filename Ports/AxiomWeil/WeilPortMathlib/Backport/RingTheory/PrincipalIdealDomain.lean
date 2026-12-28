-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.PrincipalIdealDomain` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

universe u

variable {R : Type u}

open Set Function

open Submodule

namespace PrincipalIdealRing

open IsPrincipalIdealRing

-- PORT: 16edf57 (copied)
theorem _root_.Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
    [CommSemiring R] [IsPrincipalIdealRing R] [IsDomain R] (h : ¬IsField R) {p : R} :
    Irreducible p ↔ Ideal.IsMaximal (span R ({p} : Set R)) := by
  by_cases hp : p = 0
  · simp [hp, ← Ring.isField_iff_maximal_bot, h]
  · exact Ideal.irreducible_iff_isMaximal_span_singleton hp

end PrincipalIdealRing
