-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]

-- PORT: 16edf57 (copied)
instance [IsIso φ] : IsIso (homologyMap φ i) where
  out := ⟨homologyMap (inv φ) i, by simp [← homologyMap_comp]⟩

-- PORT: 16edf57 (copied)
instance [IsIso φ] : IsIso (cyclesMap φ i) where
  out := ⟨cyclesMap (inv φ) i, by simp [← cyclesMap_comp]⟩

-- PORT: 16edf57 (copied)
instance [IsIso φ] : IsIso (opcyclesMap φ i) where
  out := ⟨opcyclesMap (inv φ) i, by simp [← opcyclesMap_comp]⟩

-- PORT: 16edf57 (copied)
@[simp ←, push]
lemma homologyMap_inv [IsIso φ] : inv (homologyMap φ i) = homologyMap (inv φ) i := by
  simp [← cancel_epi (homologyMap φ i), ← homologyMap_comp]

-- PORT: 16edf57 (copied)
@[simp ←, push]
lemma cyclesMap_inv [IsIso φ] : inv (cyclesMap φ i) = cyclesMap (inv φ) i := by
  simp [← cancel_epi (cyclesMap φ i), ← cyclesMap_comp]

-- PORT: 16edf57 (copied)
@[simp ←, push]
lemma opcyclesMap_inv [IsIso φ] : inv (opcyclesMap φ i) = opcyclesMap (inv φ) i := by
  simp [← cancel_epi (opcyclesMap φ i), ← opcyclesMap_comp]

end HomologicalComplex
