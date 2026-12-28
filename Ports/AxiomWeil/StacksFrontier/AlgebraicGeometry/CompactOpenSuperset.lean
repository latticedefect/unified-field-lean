module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup  -- PORT: visible at 16edf57
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.AlgebraicGeometry.StructureSheaf  -- PORT: 16edf57 reducibility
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
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# Compact subsets of a scheme sit inside quasi-compact opens

A compact subset of a scheme is contained in a quasi-compact open subset:
`AlgebraicGeometry.exists_opens_superset_isCompact`.
-/


universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- A compact subset of a scheme is contained in a quasi-compact open subset. -/
public theorem exists_opens_superset_isCompact {X : Scheme.{u}} {K : Set X} (hK : IsCompact K) :
    ∃ W : X.Opens, K ⊆ (W : Set X) ∧ IsCompact (W : Set X) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun A : X.affineOpens => ((A : X.Opens) : Set X))
    (fun A => (A : X.Opens).isOpen) fun x _ => by
      obtain ⟨A, hA⟩ := Opens.mem_iSup.mp
        (show x ∈ (⨆ A : X.affineOpens, (A : X.Opens)) by
          rw [iSup_affineOpens_eq_top X]; trivial)
      exact Set.mem_iUnion.mpr ⟨A, hA⟩
  refine ⟨⨆ A ∈ t, (A : X.Opens), ?_, ?_⟩
  · simpa only [Opens.coe_iSup] using ht
  · simp only [Opens.coe_iSup]
    exact t.finite_toSet.isCompact_biUnion fun A _ => A.2.isCompact

end AlgebraicGeometry
