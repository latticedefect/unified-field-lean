-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems` that our pin (0df444a) lacks, copied with their proofs. Our pin has the same names with the morphism universe only, so the universe-general versions carry new names (suffix `_univ`).
module

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

@[expose] public section

universe w v v₁ u u₁ u'

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace CostructuredArrow

variable {D : Type u₁} [Category.{v₁} D] {S : C ⥤ D} {T : D}

-- PORT: 16edf57 (copied) `CostructuredArrow.small_inverseImage_proj_of_locallySmall` from
-- `Mathlib.CategoryTheory.Comma.StructuredArrow.Small`, under a new name: ours has the same name
-- at the morphism universe only
instance small_inverseImage_proj_of_locallySmall_univ
    {P : ObjectProperty C} [ObjectProperty.Small.{w} P] [LocallySmall.{w} D] :
    ObjectProperty.Small.{w} (P.inverseImage (proj S T)) := by
  suffices P.inverseImage (proj S T) = .ofObj fun f : Σ (G : Subtype P), S.obj G ⟶ T => mk f.2 by
    rw [this]
    infer_instance
  ext X
  simp only [ObjectProperty.prop_inverseImage_iff, proj_obj, ObjectProperty.ofObj_iff,
    Sigma.exists, Subtype.exists, exists_prop]
  exact ⟨fun h ↦ ⟨_, h, _, rfl⟩, by rintro ⟨_, h, _, rfl⟩; exact h⟩

end CostructuredArrow

section SpecialAdjointFunctorTheorem

variable {D : Type u₁} [Category.{v₁} D]

-- PORT: 16edf57 (copied) `isLeftAdjoint_of_preservesColimits_of_isSeparating`, under a new name
/-- The special adjoint functor theorem: if `F : C ⥤ D` preserves colimits and `C` is cocomplete,
well-copowered and has a small separating set, then `F` has a right adjoint.
-/
lemma isLeftAdjoint_of_preservesColimits_of_isSeparating_univ [HasColimitsOfSize.{w, w} C]
    [LocallySmall.{w} C] [LocallySmall.{w} D] [WellPowered.{w} Cᵒᵖ]
    {P : ObjectProperty C} [ObjectProperty.Small.{w} P]
    (h𝒢 : P.IsSeparating) (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F] :
    F.IsLeftAdjoint :=
  have := hasFiniteColimits_of_hasColimitsOfSize C
  have := PreservesColimitsOfSize.preservesFiniteColimits F
  have (A : D) : HasTerminal (CostructuredArrow F A) :=
    hasTerminal_of_isSeparating.{w} (CostructuredArrow.isSeparating_inverseImage_proj F A h𝒢)
  isLeftAdjoint_of_costructuredArrowTerminals _

end SpecialAdjointFunctorTheorem

end CategoryTheory
