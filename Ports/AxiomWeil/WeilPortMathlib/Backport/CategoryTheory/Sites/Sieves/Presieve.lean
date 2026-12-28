-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Sites.Sieves.Presieve` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: that module is new at 16edf57; at our pin presieves are in `Mathlib.CategoryTheory.Sites.Sieves`.
module

public import Mathlib.CategoryTheory.Sites.Sieves
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {X Y : C} (f : Y ⟶ X)

namespace Presieve

-- PORT: 16edf57 (copied)
@[simp]
lemma singleton_le_iff {R : Presieve X} :
    singleton f ≤ R ↔ R f :=
  ⟨fun hf ↦ hf _ _ ⟨⟩, by rintro hf _ _ ⟨⟩; exact hf⟩

end Presieve

end CategoryTheory
