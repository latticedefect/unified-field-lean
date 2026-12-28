-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Localization.Ideal` that our pin (0df444a) lacks. Our pin's `IsLocalization.isMaximal_of_isMaximal_disjoint` is a different lemma (localization away from an element of a Jacobson ring, in `Mathlib.RingTheory.Jacobson.Ring`), so 16edf57's general lemma carries a new name (suffix `_general`).
module

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace IsLocalization

section CommSemiring

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (S : Type*) [CommSemiring S]
variable [Algebra R S] [IsLocalization M S]

-- PORT: 16edf57 `IsLocalization.isMaximal_of_isMaximal_disjoint`, under a new name; its 16edf57 proof
-- goes through `isMaximal_of_isMaximal_under`, which is our pin's `Ideal.IsMaximal.of_isLocalization_of_disjoint`
theorem isMaximal_of_isMaximal_disjoint_general (I : Ideal R) [hI : I.IsMaximal]
    (h : Disjoint (M : Set R) (I : Set R)) : (I.map (algebraMap R S)).IsMaximal := by
  have : ((I.map (algebraMap R S)).under R).IsMaximal := by
    rw [IsLocalization.under_map_of_isPrime_disjoint M S hI.isPrime h]
    infer_instance
  exact Ideal.IsMaximal.of_isLocalization_of_disjoint M

end CommSemiring

end IsLocalization
