module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic  -- PORT: visible at 16edf57
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup  -- PORT: visible at 16edf57
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.AlgebraicGeometry.StructureSheaf  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Functor.KanExtension.Pointwise  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# Direct images over an open the morphism misses

Let `f : X ⟶ Y` be a morphism of schemes and `V` an open of `Y` disjoint from the set-theoretic
image of `f`. Then `f ⁻¹ V` is empty, so the direct image `f_* M` of an `𝒪_X`-module has only
the zero section over `V`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.preimage_eq_bot_of_disjoint_range`: the preimage of such an open
  is the empty open.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_pushforward_sections_of_disjoint_range`: the
  direct image has a single section over such an open.
* `AlgebraicGeometry.Scheme.Modules.pushforward_app_eq_zero_of_disjoint_range`: every morphism
  into the direct image vanishes on sections over such an open.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The preimage of an open disjoint from the set-theoretic image of a morphism of schemes is
the empty open. -/
public theorem Scheme.Hom.preimage_eq_bot_of_disjoint_range (f : X ⟶ Y) (V : Y.Opens)
    (hV : (V : Set Y) ∩ Set.range f.base = ∅) : f ⁻¹ᵁ V = ⊥ := by
  ext x
  exact ⟨fun hx => False.elim (hV.subset ⟨hx, x, rfl⟩), fun hx => hx.elim⟩

/-- Over an open of the target disjoint from the set-theoretic image of `f`, the direct image of
an `𝒪_X`-module has a single section: its sections there are those over the empty open, where
the ring of functions is the zero ring. -/
public theorem Scheme.Modules.subsingleton_pushforward_sections_of_disjoint_range (f : X ⟶ Y)
    (M : X.Modules) (V : Y.Opens) (hV : (V : Set Y) ∩ Set.range f.base = ∅) :
    Subsingleton Γ((Scheme.Modules.pushforward f).obj M, V) := by
  show Subsingleton Γ(M, f ⁻¹ᵁ V)
  rw [Scheme.Hom.preimage_eq_bot_of_disjoint_range f V hV]
  exact Module.subsingleton Γ(X, ⊥) _

/-- A morphism of `𝒪_Y`-modules into a direct image along `f` kills every section over an open
disjoint from the set-theoretic image of `f`. -/
public theorem Scheme.Modules.pushforward_app_eq_zero_of_disjoint_range (f : X ⟶ Y)
    {M : X.Modules} {N : Y.Modules} (φ : N ⟶ (Scheme.Modules.pushforward f).obj M)
    (V : Y.Opens) (hV : (V : Set Y) ∩ Set.range f.base = ∅) (a : Γ(N, V)) : φ.app V a = 0 :=
  @Subsingleton.elim _
    (Scheme.Modules.subsingleton_pushforward_sections_of_disjoint_range f M V hV) _ _

end AlgebraicGeometry

end
