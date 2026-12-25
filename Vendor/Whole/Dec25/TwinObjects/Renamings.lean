import Vendor.Nov02.CascadeBridge
import Vendor.Whole.Nov16.BrandtSeries
import Vendor.Whole.Nov12.WeilCriterionK.WeilCriterionK
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov21.ClosedPolynomial.ClosedPolynomial
import Vendor.Whole.Dec14.DeltaStep.DeltaStep
import Vendor.Whole.Dec14.ShtukaThree.ShtukaThree
import Vendor.Whole.Dec23.QueensKerr.IcosianHecke
import Definitions.Def_RH_Thesis_LevyEnergy
import Theorems.Thm_RH_Bet_Sx_le
import Theorems.Thm_RH_FoldOrbits_zetaOrbit_zero
import Theorems.Thm_RH_Counting_C_Zr_eq_amp_mul_hardyZ
import Theorems.Thm_RH_Counting_C_Zr_even

/-!
# Eight more objects written twice: the identities, and what one side had that the other lacked

Pairs of the scan of 2026-12-25 whose two names no file had together. Each identity is a renaming (`rfl`, or both sides equal
`Nat.choose`). What is carried across is stated on the other side's name; nothing here is new mathematics.

* `onMult_eq` : `RH.BrandtSeries.onMult` and `RH.CascadeBridge.multId`; `LSeries_multId_all`.
* `orbit4_eq` : `RH.WCK.orbit4` (Weil's criterion) and `RH.FoldOrbits.zetaOrbit` (the triangle's folds); **`orbit4_zero`** : on the orbit
  of a zero in the strip `ζ` vanishes and the real part of a window's transform is constant (one from each side).
* `coin_eq_Zr` : `RH.CoinDoor.coin` and `RH.Counting.C.Zr`; `coin_even`, `coin_eq_hardy` (the coin is Hardy's function times the
  counting side's amplitude `gammaAmp`).
* `combMass_eq_Sx` : `RH.Thesis.LevyEnergy.combMass` and `RH.Bet.Sx`; `combMass_le`.
* `chooseF_eq_binom`, `tauVals_eq_LTau`, `leechVals_eq_LT24`, `cnj_eq_conj`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

theorem onMult_eq : RH.BrandtSeries.onMult = RH.CascadeBridge.multId := rfl

/-- The series of the multiples of `q`, for every `q ≥ 1`: `RH.CascadeBridge.LSeries_multId` has it for `q` prime, the Brandt side
(`hasSum_term_onMult`) for every `q`. -/
theorem LSeries_multId_all {q : ℕ} (hq : 0 < q) {s : ℂ} (hs : 2 < s.re) :
    LSeries (RH.CascadeBridge.multId q) s = (q : ℂ) ^ (1 - s) * riemannZeta (s - 1) :=
  (RH.BrandtSeries.hasSum_term_onMult hq hs).tsum_eq

theorem orbit4_eq : RH.WCK.orbit4 = RH.FoldOrbits.zetaOrbit := rfl

/-- **On the orbit of a zero**: `ζ` vanishes on the four points (`RH.FoldOrbits`), and the real part of every window's transform is
the same there (`RH.WCK`). -/
theorem orbit4_zero {ρ w : ℂ} (hρ : RH.FoldOrbits.StripZero ρ) (hw : w ∈ RH.WCK.orbit4 ρ) (G : ℝ → ℝ) :
    riemannZeta w = 0 ∧ (RiemannHypothesis.ExplicitFormulaWindows.zeroTransform G w).re = (RiemannHypothesis.ExplicitFormulaWindows.zeroTransform G ρ).re :=
  ⟨RH.FoldOrbits.zetaOrbit_zero hρ hw, RH.WCK.zeroTransform_re_eq_of_mem_orbit4 G hw⟩

theorem coin_eq_Zr : RH.CoinDoor.coin = RH.Counting.C.Zr := rfl

theorem coin_even (t : ℝ) : RH.CoinDoor.coin (-t) = RH.CoinDoor.coin t := RH.Counting.C.Zr_even t

theorem coin_eq_hardy (t : ℝ) : RH.CoinDoor.coin t = RH.Counting.C.gammaAmp t * RH.Counting.C.hardyZ t :=
  RH.Counting.C.Zr_eq_amp_mul_hardyZ t

theorem combMass_eq_Sx : RH.Thesis.LevyEnergy.combMass = RH.Bet.Sx := rfl

theorem combMass_le {x : ℝ} (hx : 1 ≤ x) : RH.Thesis.LevyEnergy.combMass x ≤ 2 * Real.sqrt x * Real.log x :=
  RH.Bet.Sx_le hx

theorem chooseF_eq_binom : RH.ClosedPolynomial.chooseF = RH.CodeLadder.binom := rfl

theorem tauVals_eq_LTau : RH.ShtukaThree.tauVals = RH.CodeDescent.LTau := rfl

theorem leechVals_eq_LT24 : RH.ShtukaThree.leechVals = RH.DeltaStep.LT24 := rfl

theorem cnj_eq_conj : RH.QueensKerr.cnj = GoldenIcosian.Q8.conj := rfl

end RH.TwinObjects

#print axioms RH.TwinObjects.onMult_eq
#print axioms RH.TwinObjects.LSeries_multId_all
#print axioms RH.TwinObjects.orbit4_eq
#print axioms RH.TwinObjects.orbit4_zero
#print axioms RH.TwinObjects.coin_eq_Zr
#print axioms RH.TwinObjects.coin_even
#print axioms RH.TwinObjects.coin_eq_hardy
#print axioms RH.TwinObjects.combMass_eq_Sx
#print axioms RH.TwinObjects.combMass_le
#print axioms RH.TwinObjects.chooseF_eq_binom
#print axioms RH.TwinObjects.tauVals_eq_LTau
#print axioms RH.TwinObjects.leechVals_eq_LT24
#print axioms RH.TwinObjects.cnj_eq_conj
