import Vendor.Whole.Dec30.FreeString.Theory
import Vendor.Whole.Dec29.GLnWaves.Roots
import Vendor.Whole.Dec25.RootIILimit.Existence

/-!
# What is left of Root I's inputs, and of Root II

`RootIInputs` (`Dec26/RootInputs/Now.lean`) has four fields. The continuum of points is a theorem (`continuumCore`), so three are left, and on constantterm/gln's two statements one:
`LimitsAreArea`, Lindenstrauss's published theorem. 
`RootII` and its repaired form `RootIIRen` each ask two things of every basis of waves: `CircleExistence`, which is a theorem (`circleExistence`), and the quantised Gowdy wave map. So each is
equivalent to its Gowdy half (`rootII_iff`, `rootIIRen_iff`), which is open.

Kept apart from `Core.lean` because `RootInputs.Now` has a large cone.
-/

set_option autoImplicit false

namespace RH.GravityLaw.FreeString

open RH.GravityLaw.Root RH.GravityLaw.ManyPoints RH.GLnWaves
open RH.GravityLaw.RootIILimit
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson WaveZerosOnLine)

/-- **The field `continuum_core` of Root I's inputs, proved.** -/
theorem continuum_core : ∀ T : WaveSystem ℕ, ContinuumCore T := fun T => continuumCore T

/-- **Root I's four inputs are three.** No hypothesis. -/
theorem rootIInputs_iff : RootIInputs ↔ RamanujanPetersson ∧ WaveZerosOnLine ∧ RH.GravityLaw.ClassicalLimit.LimitsAreArea :=
  ⟨fun h => ⟨h.ramanujan, h.zeros_on_line, h.limits_are_area⟩, fun h => ⟨h.1, h.2.1, h.2.2, continuum_core⟩⟩

/-- **On constantterm/gln's two statements Root I's inputs are one**: the limits of the densities of the waves are the area (Lindenstrauss). -/
theorem rootIInputs_iff_area (hE : EigenformSource) (hC : MaassCoefficients) : RootIInputs ↔ RH.GravityLaw.ClassicalLimit.LimitsAreArea :=
  (rootIInputs_iff_of_gln hE hC).trans (and_iff_left continuum_core)

/-- **Root II is its Gowdy half**: the circle of tables at a coupling that does not depend on the time is a theorem. -/
theorem rootII_iff : RootII ↔ ∀ T : WaveSystem ℕ, GowdyExistence T := ⟨fun h T => (h T).2, fun h T => ⟨circleExistence T, h T⟩⟩

/-- **The repaired form of Root II is its Gowdy half.** -/
theorem rootIIRen_iff : RootIIRen ↔ ∀ T : WaveSystem ℕ, GowdyExistenceWith Renormalised' T := ⟨fun h T => (h T).2, fun h T => ⟨circleExistence T, h T⟩⟩

/-- What is left of the core of Root II: the Gowdy lattices alone (`rootIIRen_of_core` with its first hypothesis proved). -/
theorem rootIIRen_of_gowdyCore (H : ∀ T : WaveSystem ℕ, GowdyCore' T Renormalised') : RootIIRen := rootIIRen_of_core (fun T => circleExistence T) H

end RH.GravityLaw.FreeString
