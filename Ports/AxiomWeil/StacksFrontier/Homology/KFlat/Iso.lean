module

public import StacksFrontier.Algebra.Homology.KFlat
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomologicalComplex  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.GradedObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

/-!
# K-flatness transports along an isomorphism of complexes

A cochain complex of `R`-modules isomorphic to a K-flat one is K-flat.

## Main results

* `CochainComplex.KFlat.of_iso`: K-flatness transports along an isomorphism of complexes.

## References

* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
-/
open CategoryTheory

@[expose] public section

universe u v

/-- If `K ≅ L` is an isomorphism of cochain complexes of `R`-modules and `K` is K-flat, then `L`
is K-flat. -/
theorem CochainComplex.KFlat.of_iso {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{max u v} R) ℤ} (e : K ≅ L)
    (hK : CochainComplex.KFlat.{u, v} K) : CochainComplex.KFlat.{u, v} L := by
  let _ := ModuleCat.liftedModuleMonoidalStruct.{u, v} (R := R)
  let _ := ModuleCat.liftedModuleMonoidal.{u, v} (R := R)
  exact fun M hM ↦ HomologicalComplex.Acyclic.of_iso
    (((((MonoidalCategory.curriedTensor (ModuleCat.{max u v} R)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M) ⋙
      HomologicalComplex₂.totalFunctor (ModuleCat.{max u v} R) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).mapIso e) (hK M hM)

end
