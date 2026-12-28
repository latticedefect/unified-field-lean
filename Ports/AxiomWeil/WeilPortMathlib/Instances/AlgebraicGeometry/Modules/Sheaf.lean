-- PORT: an instance Mathlib 16edf57 has in `Mathlib.AlgebraicGeometry.Modules.Sheaf` and our pin (0df444a) lacks; it rests
-- on the 16edf57 module `CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules` (here the shim of the same name).
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import WeilPortMathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

-- PORT: 16edf57 (copied)
instance : IsGrothendieckAbelian.{u} X.Modules :=
  inferInstanceAs (IsGrothendieckAbelian (SheafOfModules _))

end AlgebraicGeometry.Scheme.Modules
