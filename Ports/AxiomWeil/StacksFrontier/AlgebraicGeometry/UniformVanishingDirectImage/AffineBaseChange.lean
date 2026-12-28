module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Restrict
public import StacksFrontier.AlgebraicGeometry.Size.Pullback
public import Mathlib.NumberTheory.RamificationInertia.Valuation  -- PORT: visible at 16edf57
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral  -- PORT: visible at 16edf57
public import Mathlib.RingTheory.Algebraic.Denominator  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearMapCompletion  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearTopology  -- PORT: visible at 16edf57
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Shift  -- PORT: visible at 16edf57
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic  -- PORT: visible at 16edf57
public import Mathlib.Combinatorics.Enumerative.Stirling  -- PORT: visible at 16edf57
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
public import WeilPortMathlib.Reducible.RingTheory.Valuation.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.ValuationSubring  -- PORT: 16edf57 reducibility

/-!
# Affine opens over an affine open stay affine when cut down by the base

Let `f : X ⟶ S` be a morphism of schemes and let `S₀ ⊆ S` be an affine open. If `A ⊆ f⁻¹(S₀)` is
an affine open of `X` and `V ⊆ S₀` is an affine open of `S`, then `A ∩ f⁻¹(V)` is again affine:
it is `A ×_{S₀} V`, a fibre product of affine schemes.

## Main results

* `AlgebraicGeometry.isAffineOpen_inf_preimage_of_le`: the affineness above.
* `AlgebraicGeometry.Scheme.Hom.finsetInf_preimage`: taking preimages commutes with nonempty
  finite intersections of opens.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Taking preimages of opens commutes with nonempty finite intersections. -/
theorem Scheme.Hom.finsetInf_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (U : ι → Y.Opens) {s : Finset ι} (hs : s.Nonempty) :
    s.inf (fun i ↦ f ⁻¹ᵁ U i) = f ⁻¹ᵁ s.inf U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
      rw [Finset.inf_cons, Finset.inf_cons, ih, Scheme.Hom.preimage_inf]

/-- **An affine open lying over an affine open of the base meets the preimage of an affine open
of that base in an affine open.** If `S₀` and `V ≤ S₀` are affine opens of `S` and `A` is an
affine open of `X` with `A ≤ f⁻¹(S₀)`, then `A ⊓ f⁻¹(V)` is an affine open of `X`. -/
theorem isAffineOpen_inf_preimage_of_le {X S : Scheme.{u}} (f : X ⟶ S) {S₀ V : S.Opens}
    {A : X.Opens} (hS₀ : IsAffineOpen S₀) (hV : IsAffineOpen V) (hA : IsAffineOpen A)
    (hVS₀ : V ≤ S₀) (hAS₀ : A ≤ f ⁻¹ᵁ S₀) :
    IsAffineOpen (A ⊓ f ⁻¹ᵁ V) := by
  have : IsAffine A.toScheme := hA
  have : IsAffine S₀.toScheme := hS₀
  have hV' : IsAffineOpen (S₀.ι ⁻¹ᵁ V) :=
    hV.preimage_of_isOpenImmersion S₀.ι (by simpa using hVS₀)
  have heq : f.resLE S₀ A hAS₀ ⁻¹ᵁ (S₀.ι ⁻¹ᵁ V) = A.ι ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage]
  have hpre : IsAffineOpen (A.ι ⁻¹ᵁ (f ⁻¹ᵁ V)) := heq ▸ hV'.preimage (f.resLE S₀ A hAS₀)
  rw [← Scheme.Opens.opensRange_ι A, ← Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact hpre.image_of_isOpenImmersion A.ι

end AlgebraicGeometry
