-- PORT: an instance Mathlib 16edf57 has in `Mathlib.AlgebraicGeometry.Modules.Tilde` in a form our pin (0df444a)
-- lacks. At 16edf57 `tilde.functor R : ModuleCat R ⥤ (Spec R).Modules`, so its instance
-- `((tilde.functor R).obj M).IsQuasicoherent` is a statement over `Spec R`; on our pin the functor lands in
-- `(Spec (.of ↑R)).Modules` and the instance is not found for a module over `Spec R`. It is restated here over
-- `(Spec R).ringCatSheaf`, with the same proof.
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

-- PORT: 16edf57 (restated over `Spec R`)
instance : SheafOfModules.IsQuasicoherent (R := (Spec R).ringCatSheaf) ((tilde.functor R).obj M) :=
  inferInstanceAs <| (tilde M).IsQuasicoherent

-- PORT: at 16edf57 `moduleSpecΓFunctor : (Spec R).Modules ⥤ ModuleCat R`, and the port's additivity
-- instances for it give zero-morphism preservation for short complexes of `(Spec R).Modules`. On our
-- pin the functor starts at `(Spec (.of ↑R)).Modules`, whose zero morphisms are not those of
-- `(Spec R).Modules` at instance transparency; the instance is restated for the latter. Zero maps to
-- zero sectionwise, by `rfl`.
instance : Functor.PreservesZeroMorphisms (C := (Spec R).Modules) (moduleSpecΓFunctor (R := R)) :=
  ⟨fun _ _ => by ext; rfl⟩

-- PORT: the same for additivity (`AlgebraicGeometry.moduleSpecΓFunctor_additive` of the port, whose
-- proof is copied, is found only on `(Spec (.of ↑R)).Modules` here).
instance : Functor.Additive (C := (Spec R).Modules) (moduleSpecΓFunctor (R := R)) where
  map_add := rfl

end AlgebraicGeometry
