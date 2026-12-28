-- PORT: the additivity instance of `AlgebraicGeometry.tilde.functor` over `Spec R`, in the form Mathlib 16edf57
-- has it. At 16edf57 `tilde.functor R : ModuleCat R ⥤ (Spec R).Modules`, so its `Additive` instance is a statement
-- about a functor into `(Spec R).Modules`. On our pin (0df444a) the functor lands in `(Spec (.of ↑R)).Modules`, and
-- the instance is not found for `(Spec R).Modules` at instance transparency. It is restated here, proved by the
-- instance of our pin. (A separate module from `WeilPortMathlib.Instances.AlgebraicGeometry.Modules.Tilde` so that
-- adding it rebuilds nothing while a build is running.)
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

-- PORT: 16edf57 (restated over `Spec R`)
instance : Functor.Additive (D := (Spec R).Modules) (tilde.functor R) :=
  (inferInstance : (tilde.functor R).Additive)

end AlgebraicGeometry
