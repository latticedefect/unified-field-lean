-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Shift.Localization` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Shift.Localization
-- PORT-NAMES: shiftLocalizerMorphism
-- PORT: the backported declaration is an anonymous instance on `W.shiftLocalizerMorphism g`; files naming
-- `shiftLocalizerMorphism` get this import.

@[expose] public section

universe v₁ u₁ w

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] (W : MorphismProperty C)
  (G : Type w) [AddGroup G] [HasShift C G]

namespace MorphismProperty

variable [W.IsCompatibleWithShift G]

-- PORT: 16edf57 (copied)
instance (g : G) : (W.shiftLocalizerMorphism g).IsLocalizedEquivalence :=
  LocalizerMorphism.IsLocalizedEquivalence.of_equivalence _
    (fun _ _ f hf ↦ ⟨_, _, f⟦-g⟧', (IsCompatibleWithShift.iff W f _).2 hf,
      ⟨Arrow.isoOfNatIso (shiftEquiv C g).counitIso (Arrow.mk f)⟩⟩)

end MorphismProperty

end CategoryTheory
