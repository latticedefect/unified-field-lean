import Mathlib
import Vendor.Whole.Nov18.TwoSheets
import Vendor.Whole.Dec24.GolayTheta.LeechForm

/-!
# The theta series of the Golay sheet pair is a modular form: `GolayThetaModular` proved

`RH.TwoSheets.GolayThetaModular` was the cited input of the Golay lock: some level-one form of weight 12 has the shell
counts `golayShell n` of the pair `sheet0 ∪ sheetB` as its `q`-coefficients. It is proved here, and the form is named.

* **`golayShell_coeff`**: `golayShell n` is the `n`-th `q`-coefficient of `RH.LeechLock.ThetaLeech = E₁₂ − (65520/691) Δ`,
  for every `n`. It is the join of `RH.GolayTheta.exists_thetaForm` (the theta series of the ported Leech lattice is a
  form with these coefficients) with `RH.TwoSheets.golay_theta_eq_leech` (such a form is `ThetaLeech`, by the two
  coefficients `golayShell 0 = 1`, `golayShell 1 = 0` and `RH.LeechLock.leech_theta_unique`).
* **`golayThetaModular`**: `GolayThetaModular`; `golayThetaModular_unique`: the form is unique.
* `thetaSeries_leech`: the theta series of the ported Leech lattice `Λ` is `ThetaLeech`, as a function; `leechQ_coeff`: the
  shells of `leechQ ⊂ ℚ²⁴` are its coefficients.
* **The door with nothing cited**: `riemannHypothesis_iff_golayLock_thetaLeech` (`RiemannHypothesis ↔ GolayLockSumOnLine
  ThetaLeech`) and `golayLock_door` (the conclusion of `RH.TwoSheets.riemannHypothesis_iff_golayLock_of_modular`).
* **The shells** (from `RH.TwoSheets.golay_theta_eq_leech`): `golayShell_sigma`: `golayShell n = (65520/691)(σ₁₁(n) − τ(n))`
  for `n ≠ 0`; `golayShell_two_eq`: `golayShell 2 = 196560`; `golayShell_three_four`: `16773120`, `398034000`;
  `golayShell_leechc`: the record's `RH.LadderRing.leechc n` for `n < 12`.
* `hasSum_golayShell`: for `Re s > 13` the lock's `ZLeech s` is the sum `Σ golayShell n · n^{−s}` over the pair's shells.

The lock itself, from the root `RH.riemann_hypothesis`, is in `Vendor.Whole.Dec24.GolayTheta.Lock`.
-/

set_option autoImplicit false

namespace RH.GolayTheta

open UpperHalfPlane ModularForm RH.PlaneJoins
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify (thetaSeriesUHP)
open RH.TwoSheets (golayShell GolayThetaModular GolayLockSumOnLine)
open scoped MatrixGroups ArithmeticFunction.sigma

/-- **`GolayThetaModular` holds**: the theta series of the Golay sheet pair is a level-one modular form of weight 12. -/
theorem golayThetaModular : GolayThetaModular := by
  obtain ⟨F, -, hF⟩ := exists_thetaForm
  exact ⟨F, hF⟩

/-- **The shells of the Golay sheet pair are the coefficients of `ThetaLeech = E₁₂ − (65520/691) Δ`.** -/
theorem golayShell_coeff (n : ℕ) :
    (qExpansion 1 RH.LeechLock.ThetaLeech).coeff n = (golayShell n : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := golayThetaModular
  rw [← (RH.TwoSheets.golay_theta_eq_leech Θ hΘ).1, hΘ]

/-- **The theta series of the ported Leech lattice is `ThetaLeech`**, at every point of the upper half plane. -/
theorem thetaSeries_leech (τ : UpperHalfPlane) :
    thetaSeriesUHP RH.LeechLattice.Λ τ = RH.LeechLock.ThetaLeech τ := by
  obtain ⟨F, hF, hc⟩ := exists_thetaForm
  rw [← hF, (RH.TwoSheets.golay_theta_eq_leech F hc).1]

/-- The shells of the Leech lattice `leechQ ⊂ ℚ²⁴` are the coefficients of `ThetaLeech`. -/
theorem leechQ_coeff (n : ℕ) : (qExpansion 1 RH.LeechLock.ThetaLeech).coeff n = (rL leechQ n : ℂ) := by
  rw [golayShell_coeff, golayShell_eq_rL]

/-- **The form is unique**, and it is `ThetaLeech`. -/
theorem golayThetaModular_unique :
    ∃! Θ : ModularForm 𝒮ℒ 12, ∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ) :=
  ⟨RH.LeechLock.ThetaLeech, golayShell_coeff, fun Θ hΘ => (RH.TwoSheets.golay_theta_eq_leech Θ hΘ).1⟩

/-! ## The door, with nothing cited -/

/-- **RH is the Golay lock, no hypothesis**: `RiemannHypothesis ↔ GolayLockSumOnLine ThetaLeech`, where `ThetaLeech` is the
theta series of the Golay sheet pair (`golayShell_coeff`). -/
theorem riemannHypothesis_iff_golayLock_thetaLeech :
    RiemannHypothesis ↔ GolayLockSumOnLine RH.LeechLock.ThetaLeech :=
  RH.TwoSheets.riemannHypothesis_iff_golayLock _ golayShell_coeff

/-- **`RH.TwoSheets.riemannHypothesis_iff_golayLock_of_modular`, filled**, with the form named. -/
theorem golayLock_door :
    ∃ Θ : ModularForm 𝒮ℒ 12, Θ = RH.LeechLock.ThetaLeech ∧
      (∀ n, (qExpansion 1 Θ).coeff n = (golayShell n : ℂ)) ∧ (RiemannHypothesis ↔ GolayLockSumOnLine Θ) := by
  obtain ⟨Θ, hΘ, h⟩ := RH.TwoSheets.riemannHypothesis_iff_golayLock_of_modular golayThetaModular
  exact ⟨Θ, (RH.TwoSheets.golay_theta_eq_leech Θ hΘ).1, hΘ, h⟩

/-! ## The shells -/

/-- **Every shell of the Golay sheet pair**: `golayShell n = (65520/691)(σ₁₁(n) − τ(n))` for `n ≠ 0`. -/
theorem golayShell_sigma {n : ℕ} (hn : n ≠ 0) :
    (golayShell n : ℂ) = 65520 / 691 * ((σ 11 n : ℂ) - RH.LeechLock.tau n) :=
  (RH.TwoSheets.golay_theta_eq_leech _ golayShell_coeff).2.2 n hn

/-- **The Golay sheet pair has 196560 vectors of norm 4.** -/
theorem golayShell_two_eq : golayShell 2 = 196560 := RH.TwoSheets.golayShell_two _ golayShell_coeff

/-- The next two shells. -/
theorem golayShell_three_four : golayShell 3 = 16773120 ∧ golayShell 4 = 398034000 := by
  obtain ⟨-, -, h3, h4⟩ := RH.LeechLock.leech_coeff_thermo47
  rw [golayShell_coeff] at h3 h4
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- Below degree 12 the shells are the record's list `RH.LadderRing.leechc`. -/
theorem golayShell_leechc {n : ℕ} (hn : n < 12) : (golayShell n : ℤ) = RH.LadderRing.leechc n := by
  have h := RH.LeechLock.leech_coeff_leechc hn
  rw [golayShell_coeff] at h
  exact_mod_cast h

/-- **The lock's function is the zeta function of the Golay sheet pair**: `ZLeech s = Σ golayShell n · n^{−s}` for
`Re s > 13` (the term `n = 0` is `0`). -/
theorem hasSum_golayShell {s : ℂ} (hs : 13 < s.re) :
    HasSum (fun n : ℕ => (golayShell n : ℂ) / (n : ℂ) ^ s) (RH.LeechLock.ZLeech s) := by
  have h := RH.LeechLock.hasSum_L_levelOne (k := 12) (by norm_num) RH.LeechLock.ThetaLeech (s := s)
    (by norm_num; linarith)
  exact h.congr_fun fun n => congrArg (fun c : ℂ => c / (n : ℂ) ^ s) (golayShell_coeff n).symm

end RH.GolayTheta

#print axioms RH.GolayTheta.golayThetaModular
#print axioms RH.GolayTheta.golayShell_coeff
#print axioms RH.GolayTheta.thetaSeries_leech
#print axioms RH.GolayTheta.leechQ_coeff
#print axioms RH.GolayTheta.golayThetaModular_unique
#print axioms RH.GolayTheta.riemannHypothesis_iff_golayLock_thetaLeech
#print axioms RH.GolayTheta.golayLock_door
#print axioms RH.GolayTheta.golayShell_sigma
#print axioms RH.GolayTheta.golayShell_two_eq
#print axioms RH.GolayTheta.golayShell_three_four
#print axioms RH.GolayTheta.golayShell_leechc
#print axioms RH.GolayTheta.hasSum_golayShell
