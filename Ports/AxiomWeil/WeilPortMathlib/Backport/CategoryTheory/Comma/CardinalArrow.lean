-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Comma.CardinalArrow` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

universe w w' v u

namespace CategoryTheory

-- PORT: 16edf57 (copied)
lemma hasCardinalLT_arrow_iff_of_isThin (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) :
    HasCardinalLT (Arrow C) κ ↔ HasCardinalLT C κ :=
  ⟨hasCardinalLT_of_hasCardinalLT_arrow, fun h ↦
    (hasCardinalLT_prod hκ h h).of_injective (fun f ↦ (f.left, f.right))
      (fun f g h ↦
        Arrow.ext (congr_arg _root_.Prod.fst h) (congr_arg _root_.Prod.snd h)
          (by subsingleton))⟩

end CategoryTheory
