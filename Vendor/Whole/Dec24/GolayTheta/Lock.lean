import Mathlib
import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Dec24.GolayTheta.GolayTheta

/-!
# The Golay lock holds

`RH.TwoSheets.GolayLockSumOnLine Θ` says that the zeros of `L(Θ, s) + (65520/691) L(Δ, s)` with `0 < Re s < 1` have
`Re s = ½`. `RH.GolayTheta.riemannHypothesis_iff_golayLock_thetaLeech` makes it equivalent to `RiemannHypothesis` for the
theta series `ThetaLeech` of the Golay sheet pair, with nothing cited. Here the root `RH.riemann_hypothesis` is put in.

* **`golayLock`**: `GolayLockSumOnLine ThetaLeech`.
* `golayLock_of_shells`: the same for any level-one form of weight 12 whose `q`-coefficients are the pair's shells.
* `golayLock_theorem`: in one statement, the form, its coefficients (the shells of the pair) and its lock.
-/

set_option autoImplicit false

namespace RH.GolayTheta

open UpperHalfPlane ModularForm
open RH.TwoSheets (golayShell GolayLockSumOnLine)
open scoped MatrixGroups

/-- **The Golay lock**: every zero of `L(ThetaLeech, s) + (65520/691) L(Δ, s)` with `0 < Re s < 1` has `Re s = ½`, where
`ThetaLeech` is the theta series of the Golay sheet pair. From the root `RH.riemann_hypothesis`. -/
theorem golayLock : GolayLockSumOnLine RH.LeechLock.ThetaLeech :=
  riemannHypothesis_iff_golayLock_thetaLeech.1 RH.riemann_hypothesis

/-- The lock for any level-one form of weight 12 with the pair's shells as `q`-coefficients. -/
theorem golayLock_of_shells (Θ : ModularForm 𝒮ℒ 12) (hΘ : ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) :
    GolayLockSumOnLine Θ :=
  (RH.TwoSheets.riemannHypothesis_iff_golayLock Θ hΘ).1 RH.riemann_hypothesis

/-- **The Golay sheet pair has a modular theta series and its lock is on the line.** -/
theorem golayLock_theorem :
    ∃ Θ : ModularForm 𝒮ℒ 12, (∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) ∧ GolayLockSumOnLine Θ :=
  ⟨RH.LeechLock.ThetaLeech, golayShell_coeff, golayLock⟩

end RH.GolayTheta

#print axioms RH.GolayTheta.golayLock
#print axioms RH.GolayTheta.golayLock_of_shells
#print axioms RH.GolayTheta.golayLock_theorem
