import Vendor.Whole.Jan01.PrimeSpeeds.Network
import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.Whole.Dec31.LateHorizon.LateHorizon
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec29.ThroatLattice.ThroatDuality
import Vendor.Whole.Dec31.LatticeWork.HeckeForced
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral

/-!
# The speed of a prime at the hole, the Wick angle, the duality of the cells, the universes and the supersingular networks

Tom, 2027-01-01: "are you making the lean joines". The places where the speed `spd q = (q − 1)/(q + 1)` was named in words and not joined in Lean.

* **`kerr_speed`**: the Kerr hole of the prime, mass `(q + 1)/4` and spin `√q/2`: its right temperature over its left is the speed of `q` (`RH.KerrCFT.photon_velocity`).
  **`horizon_speed`**: the hole with the horizons `p` and `1`: `2p` times its surface gravity is the speed of `p` (`RH.LateHorizon.prime_kappa`).
* **`wick_speed`**: the sine of the Wick angle of `q` is the speed of `q` (`WickAngle.sin_wickAngle`); the angle is the Gudermannian of the rapidity.
* **`duality_speed`**: Kramers and Wannier's duality of the cells (`RH.ThroatLattice.kramers_wannier`): the odds of an odd cell at the dual width are the speed of the odds of an even cell at the width.
* **`universe_step`**: on a Gowdy universe the mean of any function of the shape over its `p + 1` covers is one step of Hecke's walk (`Network.heckeStep`) at the universe `log p` later (`RH.LatticeWork.shape_way`, `RH.BilliardBound.heckeOp_eq_sum`). So Hecke's walk is a walk of universes: each step to one of the covers at random, which are again solutions of Einstein's equations (`RH.LatticeWork.way_isGowdySolution`).
* **`family_dilation`**: on a family of lattice classes with the bound of Ramanujan and Deligne (`YangMills.HalfStepFamily.Ramanujan`), one step of its walk leaves a function of weighted mean zero at most `1 − v²` of its weighted square, `v` the speed of `q`.
  **`supersingular_dilation`**: this holds on the supersingular curves at every prime level `p` and every prime `ℓ ≠ p`, with no hypothesis (`RH.FltInputs.ramanujan_every_level`).

**What it teaches.** The four readings of the one number are four theorems of the tree, and now one statement each with the speed. The networks' theorem is the one with content: at every prime level the walk of the supersingular curves contracts every observable of mean zero by the time dilation of the speed of `ℓ`.

**Triviality check.** The first four are rewriting. `family_dilation` is the Ramanujan bound divided by `(q + 1)²` with `1 − v² = 4q/(q + 1)²`. The content of `supersingular_dilation` is `ramanujan_every_level`.

**What it is not.** The same for the Hecke waves of the modular surface, whose Ramanujan bound is open (`RH.PastExtremal`, "Open: the waves of the billiard").
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Joins

open Finset RH.PrimeSpeeds

/-- **The hole of the prime has the prime's speed**: `T_R/T_L = (q − 1)/(q + 1)`. -/
theorem kerr_speed {q : ℝ} (hq : 1 < q) : RH.KerrCFT.tR ((q + 1) / 4) (√q / 2) / RH.KerrCFT.tL ((q + 1) / 4) (√q / 2) = spd q := by
  rw [RH.KerrCFT.photon_velocity hq, spd_eq_tanh (by linarith)]

/-- **`2p κ₊ = spd p`** for the hole with the horizons `p` and `1`. -/
theorem horizon_speed {p : ℝ} (hp : 1 < p) : 2 * p * RH.KerrComplexTime.kp ((p + 1) / 2) √p = spd p := by
  rw [RH.LateHorizon.prime_kappa hp, spd_eq_tanh (by linarith), RH.BoostRotation.rapidity]

/-- **The sine of the Wick angle is the speed.** -/
theorem wick_speed {q : ℝ} (hq : 0 < q) : Real.sin (WickAngle.wickAngle q) = spd q := WickAngle.sin_wickAngle hq

/-- **Kramers–Wannier is the speed map**: the dual odds are the speed of the inverse odds. -/
theorem duality_speed {s : ℝ} (hs : 0 < s) :
    RH.ThroatLattice.cellO (1 / s) / RH.ThroatLattice.cellE (1 / s) = spd (RH.ThroatLattice.cellE s / RH.ThroatLattice.cellO s) := by
  rw [RH.ThroatLattice.kramers_wannier hs, spd]
  have hE := RH.ThroatLattice.cellE_pos hs
  have hO := RH.ThroatLattice.cellO_pos hs
  field_simp

/-- **Hecke's walk is a walk of universes.** On a Gowdy universe `(P, Q)` the mean of `F` over the shapes of its `p + 1` covers is one step of Hecke's walk at the shape of the universe `log p` later. -/
theorem universe_step (p : ℕ) [Fact p.Prime] (F : ℂ → ℂ) (P Q : RH.GravityLaw.Coord 2 → ℝ) (r : RH.GravityLaw.Coord 2) :
    (∑ k ∈ range (p + 1), F (RH.GravityLaw.Root.gowdyPt (RH.LatticeWork.wayP p P k) (RH.LatticeWork.wayQ p Q k) r)) / (p + 1) =
      Network.heckeStep p F (RH.GravityLaw.Root.gowdyPt P Q (RH.GravityLaw.HoleLattice.zoom (Real.log p) r)) := by
  simp only [RH.LatticeWork.shape_way]
  rw [Network.heckeStep, RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp, RH.BilliardBound.heckeOp_eq_sum]

theorem one_sub_spd_sq {q : ℝ} (hq : 0 ≤ q) : 1 - spd q ^ 2 = 4 * q / (q + 1) ^ 2 := by
  have h : q + 1 ≠ 0 := by linarith
  rw [spd, div_pow]; field_simp; ring

/-- **The time dilation on a family of lattice classes.** With Ramanujan's bound, one averaged half-step leaves a function of weighted mean zero at most `1 − v²` of its weighted square, `v = (q − 1)/(q + 1)`. -/
theorem family_dilation {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (h : F.Ramanujan) (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1)) ^ 2 ≤ (1 - spd (F.q : ℝ) ^ 2) * ∑ i, F.mass i * u i ^ 2 := by
  have h1 : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  rw [one_sub_spd_sq (Nat.cast_nonneg _)]
  have e : ∑ i, F.mass i * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1)) ^ 2 = (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_; rw [div_pow]; ring
  rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact h u hu

open ModularCurve in
/-- **At every prime level the walk of the supersingular curves has the time dilation of the speed of `ℓ`.** No hypothesis. -/
theorem supersingular_dilation (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧
      (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      ∀ u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, ∑ i, F.mass i * u i = 0 →
        ∑ i, F.mass i * ((∑ j, (F.count i j : ℝ) * u j) / ((ℓ : ℕ) + 1 : ℝ)) ^ 2 ≤ (1 - spd ((ℓ : ℕ) : ℝ) ^ 2) * ∑ i, F.mass i * u i ^ 2 := by
  obtain ⟨F, h1, h2, -, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  refine ⟨F, h1, h2, fun u hu => ?_⟩
  have := family_dilation F h4 u hu
  rwa [h1] at this

end RH.PrimeSpeeds.Joins
