-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Discrete.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility

@[expose] public section

namespace CategoryTheory

universe u₁

namespace Discrete

variable {α : Type u₁}

-- PORT: 16edf57 (copied; proof repaired)
-- PORT: at 16edf57 `X ⟶ Y` is the structure `Discrete.Hom X.as Y.as` and the proof is
-- `congrArg Discrete.Hom.mk rfl`; at our pin it is `ULift (PLift (X.as = Y.as))`, a subsingleton.
theorem hom_eq {X Y : Discrete α} {f g : X ⟶ Y} : f = g := Subsingleton.elim f g

end Discrete

-- PORT: 16edf57 (copied)
instance {C : Type*} [Category C] [Subsingleton C] [Quiver.IsThin C] : IsDiscrete C where
  eq_of_hom _ := by subsingleton

end CategoryTheory
