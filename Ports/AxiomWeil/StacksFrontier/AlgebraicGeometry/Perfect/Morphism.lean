module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import StacksFrontier.RingTheory.PseudoCoherentMap.Defs
public import Mathlib.NumberTheory.RamificationInertia.Valuation  -- PORT: visible at 16edf57
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral  -- PORT: visible at 16edf57
public import Mathlib.RingTheory.Algebraic.Denominator  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearMapCompletion  -- PORT: visible at 16edf57
public import Mathlib.Topology.Algebra.LinearTopology  -- PORT: visible at 16edf57
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Shift  -- PORT: visible at 16edf57
public import Mathlib.Data.Finite.Perm  -- PORT: visible at 16edf57
public import Mathlib.Combinatorics.Enumerative.Stirling  -- PORT: visible at 16edf57
public import Mathlib.Order.Shrink  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.DerivedCategory.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomologicalComplex  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomotopyCategory.Shift  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomotopyCategory.SingleFunctors  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.AlgebraicGeometry.StructureSheaf  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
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
public import WeilPortMathlib.Reducible.CategoryTheory.Shift.SingleFunctors  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Triangulated.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.ValuationSubring  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57

/-!
# Perfect morphisms of schemes

A morphism of schemes is *perfect* when it is locally of finite type and the map on sections
over every compatible pair of affine opens is a perfect ring map (Stacks 0687, through condition
(2) of Stacks 0686).

## Main definitions

* `AlgebraicGeometry.Perfect`: a morphism of schemes is perfect if it is locally of finite type
  and the map on sections over every compatible pair of affine opens is a perfect ring map.

## Implementation notes

Perfectness is a class extending `AlgebraicGeometry.LocallyOfFiniteType`, in keeping with
Mathlib's treatment of properties of morphisms of schemes, so a perfect morphism can be used
wherever a morphism locally of finite type is required. The shape of the binders follows
`AlgebraicGeometry.PseudoCoherent`, which is Stacks 067Z and is the companion notion.

Stacks 0687 defines perfectness by the equivalent conditions of Stacks 0686, of which condition
(2) — the condition on *every* compatible pair of affine opens — is the defining field here.
Condition (1), the existence of affine open coverings with the same property, and hence the
equivalence itself, is not covered: unlike `RingHom.PseudoCoherent` there is no
`RingHom.PropertyIsLocal` instance for perfectness of a ring map in this library, because the
notion carries a derived tensor product as data (see below) and the locality arguments of Stacks
0680 have not been run for it.

`RingHom.IsPerfectRingMap` takes the derived tensor product it reads Tor amplitude off as an
argument rather than using a canonical one, because the library has no canonical derived tensor
product of modules; `StacksDraft.TorAmplitude.CertifiedDerivedTensoring` bundles the bifunctor,
the comparison with termwise tensoring and the `IsLeftDerivedFunctor` certificate. The defining
field below therefore quantifies over every such certificate on `Γ(S, V)`. That quantification
is not vacuous: `StacksDraft.TorAmplitude.canonicalCertifiedDerivedTensoring` produces one for
every commutative ring, and any two of them compute the same Tor amplitude, so the condition
does not depend on the choice.

The derived categories of modules come from `HasDerivedCategory.standard`, which
`StacksFrontier/Homology/TorAmplitude/Defs.lean` makes a local instance only, so it has to be
re-declared here.

## References

* [The Stacks Project, Lemma 36.61.1 (0686)](https://stacks.math.columbia.edu/tag/0686)
* [The Stacks Project, Definition 36.61.2 (0687)](https://stacks.math.columbia.edu/tag/0687)
* [The Stacks Project, Definition 15.83.1 (067H)](https://stacks.math.columbia.edu/tag/067H)
-/

@[expose] public noncomputable section

open CategoryTheory StacksDraft.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u

/-- **Stacks 0687.** A morphism of schemes `f : X ⟶ S` is perfect if it is locally of finite
type and, for every affine open `U ⊆ X` and every affine open `V ⊆ S` with `U ⊆ f ⁻¹ᵁ V`, the
induced map on sections `Γ(S, V) ⟶ Γ(X, U)` is a perfect ring map, with respect to every
certified derived tensor product on `Γ(S, V)`.

This is condition (2) of Stacks 0686, which is the condition Stacks 0687 defines perfectness by. -/
@[mk_iff, stacks 0687]
public class Perfect {X S : Scheme.{u}} (f : X ⟶ S) : Prop extends LocallyOfFiniteType f where
  /-- The map on sections induced by any compatible pair of affine opens is a perfect ring
  map. -/
  perfect_appLE (f) :
    ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
      (hUV : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
        ∀ D : CertifiedDerivedTensoring.{u, u} Γ(S, V),
          RingHom.IsPerfectRingMap Γ(S, V) Γ(X, U) D.tensor D.comparison D.isLeftDerived

end AlgebraicGeometry

end
