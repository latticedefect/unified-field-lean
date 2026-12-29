module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.AbelianBaseChangeResolution
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedBaseChangeResolutionConverse

/-!
# The abelian base change map is invertible where its degreewise comparison is a quasi-isomorphism

This is the converse of
`Stacks.EtaleCohomology.isIso_Q_map_etaleAbelianBaseChange_comp_of_quasiIso`
(`StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/AbelianBaseChangeQuasiIso.lean`): for a bounded below complex `K` of
abelian sheaves on `X_étale` with `f_*`-acyclic terms and a quasi-isomorphism
`q : (g')^{-1} K ⟶ K'` onto a bounded below complex with `f'_*`-acyclic terms, the base change map
`g^{-1} Rf_* K ⟶ Rf'_* (g')^{-1} K` is invertible as soon as the morphism of complexes
`g^{-1} f_* K ⟶ f'_* (g')^{-1} K ⟶ f'_* K'` is a quasi-isomorphism. It is
`Stacks.Cohomology.DerivedBaseChangeResolution.isIso_derivedBaseChange_of_isIso_Q_map_comp` for
the étale direct and inverse images.

## Implementation notes

As for the original, the statement carries the spelling of
`StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/BaseChangeMap.lean` and the module has few imports, so that the kernel checks
the instantiation within its budget.

## Main results

* `Stacks.EtaleCohomology.isIso_etaleAbelianDerivedBaseChange_of_isIso_Q_map_comp`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Stacks.EtaleCohomology

section Abelian

variable {X X' Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
  (h : g' ≫ f = f' ≫ g)

/- The base change map and its characterization (`StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/BaseChangeMap.lean`) are
stated with `CategoryTheory.Abelian.toPreadditive` as the preferred `Preadditive` structure on
categories of abelian sheaves; the statement below carries the same spelling, so that the
abstract lemma is instantiated by them without conversions the kernel cannot afford. -/
attribute [local instance 10000] CategoryTheory.Abelian.toPreadditive
  Preadditive.preadditiveHasZeroMorphisms

set_option maxHeartbeats 4000000 in  -- PORT: heartbeats (slower elaboration at our pin)
/-- **The abelian base change map is invertible where the degreewise comparison through an
acyclic resolution is a quasi-isomorphism.** For a bounded below complex `K` with `f_*`-acyclic
terms and a quasi-isomorphism `q : (g')^{-1} K ⟶ K'` onto a bounded below complex with
`f'_*`-acyclic terms, if `g^{-1} f_* K ⟶ f'_* (g')^{-1} K ⟶ f'_* K'` is an isomorphism of the
derived category, then so is the base change map at `K`. -/
theorem isIso_etaleAbelianDerivedBaseChange_of_isIso_Q_map_comp
    (K : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) ℤ)
    (hK : CochainComplex.plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) K)
    (hac : ∀ n : ℤ, (etaleAbelianDirectImage.{u, v} f).rightAcyclic (K.X n))
    (K' : CochainComplex (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) ℤ)
    (hK' : CochainComplex.plus (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) K')
    (hac' : ∀ n : ℤ, (etaleAbelianDirectImage.{u, v} f').rightAcyclic (K'.X n))
    (q : ((etaleAbelianInverseImage.{u, v} g').mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      K') [QuasiIso q]
    (hq : IsIso (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex (etaleAbelianBaseChange.{u, v} f g g' f' h)
          (ComplexShape.up ℤ)).app K ≫
        ((etaleAbelianDirectImage.{u, v} f').mapHomologicalComplex (ComplexShape.up ℤ)).map q))) :
    IsIso ((etaleAbelianDerivedBaseChange.{u, v} f g g' f' h).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) :=
by
  -- PORT: the instantiation of the abstract lemma `isIso_derivedBaseChange_of_isIso_Q_map_comp` ran
  -- PORT: out of kernel budget on our pin; its argument is run here on the étale functors themselves,
  -- PORT: as `isIso_Qh_map_etaleAbelianHomotopyBaseChange_comp_of_quasiIso` does for the forward direction
  have h₂ := isIso_etaleAbelianDerivedDirectImageUnit_app_of_plus_of_rightAcyclic.{u, v} f' K' hK' -- PORT: (same)
    hac' -- PORT: (same)
  have hfac := etaleAbelianDerivedBaseChange_fac.{u, v} f g g' f' h ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K) -- PORT: (same)
  -- PORT: the localized degreewise comparison followed by `f'_*(q)` is invertible
  have hC : IsIso (DerivedCategory.Qh.map ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app -- PORT: (same)
      ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K) ≫ -- PORT: (same)
      ((etaleAbelianDirectImage.{u, v} f').mapHomotopyCategory (ComplexShape.up ℤ)).map -- PORT: (same)
        ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q))) := by -- PORT: (same)
    have h := hq -- PORT: (same)
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, ← HomologicalComplex.mem_quasiIso_iff, -- PORT: (same)
      ← HomotopyCategory.quotient_map_mem_quasiIso_iff, ← DerivedCategory.isIso_Qh_map_iff, -- PORT: (same)
      Functor.map_comp, ← etaleAbelianHomotopyBaseChange_app_quotient_obj] at h -- PORT: (same)
    exact h -- PORT: (same)
  have hq' : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q)) := by -- PORT: (same)
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff] -- PORT: (same)
    exact inferInstanceAs (QuasiIso q) -- PORT: (same)
  have hnat := (etaleAbelianDerivedDirectImageUnit.{u, v} f').naturality ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q) -- PORT: (same)
  -- PORT: the localized degreewise comparison followed by the unit of `Rf'_*` at `(g')^{-1} K` is invertible
  have hA : IsIso (DerivedCategory.Qh.map -- PORT: (same)
      ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
      (etaleAbelianDerivedDirectImageUnit.{u, v} f').app -- PORT: (same)
        (((etaleAbelianInverseImage.{u, v} g').mapHomotopyCategory (ComplexShape.up ℤ)).obj -- PORT: (same)
          ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) := by -- PORT: (same)
    have hB : IsIso ((DerivedCategory.Qh.map -- PORT: (same)
        ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
        (etaleAbelianDerivedDirectImageUnit.{u, v} f').app -- PORT: (same)
          (((etaleAbelianInverseImage.{u, v} g').mapHomotopyCategory (ComplexShape.up ℤ)).obj -- PORT: (same)
            ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) ≫ -- PORT: (same)
        (etaleAbelianDerivedDirectImage.{u, v} f').map -- PORT: (same)
          (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q))) := by -- PORT: (same)
      have e : DerivedCategory.Qh.map -- PORT: (same)
          ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
          DerivedCategory.Qh.map (((etaleAbelianDirectImage.{u, v} f').mapHomotopyCategory -- PORT: (same)
            (ComplexShape.up ℤ)).map ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q)) ≫ -- PORT: (same)
          (etaleAbelianDerivedDirectImageUnit.{u, v} f').app ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K') = -- PORT: (same)
          (DerivedCategory.Qh.map -- PORT: (same)
            ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
          (etaleAbelianDerivedDirectImageUnit.{u, v} f').app -- PORT: (same)
            (((etaleAbelianInverseImage.{u, v} g').mapHomotopyCategory (ComplexShape.up ℤ)).obj -- PORT: (same)
              ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) ≫ -- PORT: (same)
          (etaleAbelianDerivedDirectImage.{u, v} f').map -- PORT: (same)
            (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q)) := by -- PORT: (same)
        rw [Category.assoc] -- PORT: (same)
        exact congrArg (DerivedCategory.Qh.map -- PORT: (same)
          ((etaleAbelianHomotopyBaseChange.{u, v} f g g' f' h).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ ·) hnat -- PORT: (same)
      rw [← e, ← Category.assoc, ← Functor.map_comp] -- PORT: (same)
      exact IsIso.comp_isIso' hC h₂ -- PORT: (same)
    have : IsIso ((etaleAbelianDerivedDirectImage.{u, v} f').map -- PORT: (same)
        (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).map q))) := by -- PORT: (same)
      have := hq' -- PORT: (same)
      infer_instance -- PORT: (same)
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this hB -- PORT: (same)
  have hR : IsIso ((etaleAbelianInverseImage.{u, v} g).mapDerivedCategoryFactorsh.inv.app -- PORT: (same)
        (((etaleAbelianDirectImage.{u, v} f).mapHomotopyCategory (ComplexShape.up ℤ)).obj -- PORT: (same)
          ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
      (etaleAbelianDerivedInverseImage.{u, v} g).map -- PORT: (same)
        ((etaleAbelianDerivedDirectImageUnit.{u, v} f).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
      (etaleAbelianDerivedBaseChange.{u, v} f g g' f' h).app -- PORT: (same)
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) := by -- PORT: (same)
    rw [hfac, ← Category.assoc] -- PORT: (same)
    exact IsIso.comp_isIso' hA inferInstance -- PORT: (same)
  have h₁ := isIso_etaleAbelianDerivedDirectImageUnit_app_of_plus_of_rightAcyclic.{u, v} f K hK -- PORT: (same)
    hac -- PORT: (same)
  rw [← Category.assoc] at hR -- PORT: (same)
  exact IsIso.of_isIso_comp_left ((etaleAbelianInverseImage.{u, v} g).mapDerivedCategoryFactorsh.inv.app -- PORT: (same)
      (((etaleAbelianDirectImage.{u, v} f).mapHomotopyCategory (ComplexShape.up ℤ)).obj -- PORT: (same)
        ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K)) ≫ -- PORT: (same)
    (etaleAbelianDerivedInverseImage.{u, v} g).map -- PORT: (same)
      ((etaleAbelianDerivedDirectImageUnit.{u, v} f).app ((HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (ComplexShape.up ℤ)).obj K))) _ -- PORT: (same)

end Abelian

end Stacks.EtaleCohomology

end
