import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec26.RootInputs.Now

/-!
# What is left of Root I's inputs on constantterm/gln's theorem

Tom, 2026-12-29: `https://github.com/constantterm/gln`.

`RootIInputs` has four open fields. On `EigenformSource` and `MaassCoefficients` (hypotheses, `Statement.lean`) two of them hold
(`Join.lean`), and the structure is equivalent to the other two. Kept apart from `Join.lean` because `RootInputs.Now` has a large cone.
-/

set_option autoImplicit false

namespace RH.GLnWaves

open RH.GravityLaw.Root RH.GravityLaw.ManyPoints

/-- **On constantterm/gln's two statements, Root I's four inputs are two**: the limits are area (Lindenstrauss) and the continuum of
points. -/
theorem rootIInputs_iff_of_gln (hE : EigenformSource) (hC : MaassCoefficients) :
    RootIInputs ↔ RH.GravityLaw.ClassicalLimit.LimitsAreArea ∧ ∀ T : WaveSystem ℕ, ContinuumCore T :=
  ⟨fun h => ⟨h.limits_are_area, h.continuum_core⟩,
    fun h => ⟨ramanujan_of_gln hE hC, waveZerosOnLine_of_gln hE, h.1, h.2⟩⟩

end RH.GLnWaves
