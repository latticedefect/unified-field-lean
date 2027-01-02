import Vendor.Whole.Jan02.ClassComparison.FamilyDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineHigherDirectImageSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType

/-!
# (I), part 5b: Artin vanishing on the family, `R^q f_* 𝓕 = 0` for `q > D + 1`

Tom, 2027-01-02: "Go on".

The family of ordered-root covers along `a(t) = (1 − t)a + tb` is the affine morphism `f : X → 𝔸¹_F`, `X = Spec(familyRing)` (`familyMap`).
Lichtman's Prop. 1 uses `R^i f_* ℚ₂ = 0` for `i > D + 1`. Here, for every torsion abelian sheaf `𝓕` on `X_ét` (so `ℤ/ℓⁿ`, every `n`):

  `R^q f_* 𝓕 = 0` for `q > D + 1`   (**`isZero_rightDerived_family`**),

from the AxiomWeil port's Stacks 0F0X (`AlgebraicGeometry.isZero_rightDerived_etaleAbelianDirectImage_of_lt`: higher direct images along an
affine morphism vanish above the transcendence degree of the support), with every point of `X` of transcendence degree at most
`dim X ≤ D + 1` (`Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le`, and `ringKrullDim_family_le`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.EtaleCohomology

namespace RH.ClassComparison

variable {F : Type} [Field F]

/-- The family `f : X → 𝔸¹_F` of ordered-root covers. -/
abbrev familyMap (n : ℕ) (g a b : F[X]) : Spec (.of (familyRing n g a b)) ⟶ Spec (.of F[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap F[X] (familyRing n g a b)))

/-- The line `𝔸¹_F` over `F`. -/
abbrev lineStruct (F : Type) [Field F] : Spec (.of F[X]) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F F[X]))

instance lineStruct_locallyOfFiniteType : LocallyOfFiniteType (lineStruct F) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

instance familyMap_locallyOfFiniteType (n : ℕ) (g a b : F[X]) : LocallyOfFiniteType (familyMap n g a b) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The topological dimension of `X` is at most `D + 1`. -/
theorem topologicalKrullDim_family_le (n : ℕ) {g : F[X]} (hg : g.Monic) (hm : g.natDegree ≤ n + 1) (a b : F[X])
    [Nontrivial (familyRing n g a b)] :
    topologicalKrullDim (Spec (.of (familyRing n g a b))) ≤ ((1 + (n + 1 - g.natDegree) : ℕ) : WithBot ℕ∞) := by
  have h := ringKrullDim_family_le n hg hm a b
  show topologicalKrullDim (PrimeSpectrum (familyRing n g a b)) ≤ _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine h.trans (le_of_eq ?_)
  push_cast
  rfl

/-- **Artin vanishing on the family**: `R^q f_* 𝓕 = 0` for every torsion sheaf `𝓕` on `X_ét` and `q > D + 1`. -/
theorem isZero_rightDerived_family (n : ℕ) {g : F[X]} (hg : g.Monic) (hm : g.natDegree ≤ n + 1) (a b : F[X])
    [Nontrivial (familyRing n g a b)]
    (𝓕 : Sheaf (Spec (.of (familyRing n g a b))).smallEtaleTopology AddCommGrpCat.{1})
    (h𝓕 : Stacks.Torsion.torsionSheafProperty (Spec (.of (familyRing n g a b))).smallEtaleTopology 𝓕)
    (q : ℕ) (hq : 1 + (n + 1 - g.natDegree) < q) :
    IsZero (((etaleAbelianDirectImage.{0, 1} (familyMap n g a b)).rightDerived q).obj 𝓕) := by
  refine isZero_rightDerived_etaleAbelianDirectImage_of_lt F (familyMap n g a b ≫ lineStruct F) (lineStruct F)
    (familyMap n g a b) rfl (1 + (n + 1 - g.natDegree)) 𝓕 h𝓕 ?_ q hq
  rw [Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le F (familyMap n g a b ≫ lineStruct F)
    (topologicalKrullDim_family_le n hg hm a b)]
  exact Set.subset_univ _

end RH.ClassComparison

#print axioms RH.ClassComparison.topologicalKrullDim_family_le
#print axioms RH.ClassComparison.isZero_rightDerived_family
