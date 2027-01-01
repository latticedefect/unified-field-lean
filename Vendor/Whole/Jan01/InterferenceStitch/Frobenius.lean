import Vendor.Whole.Jan01.InterferenceStitch.Readout
import Vendor.Whole.Dec30.MeasurementFrobenius.MeasurementFrobenius

/-!
# Frobenius as a clock: time takes some fringe away exactly off the Monster primes

`RH.MeasurementFrobenius.readout_trivial_iff_monster` (Ogg's theorem on the readout) with `kept_iff` (`Readout.lean`).

* **`frobenius_keeps_iff_monster`**: at level 1, let the two outcomes of Frobenius on the supersingular curves in characteristic `p` turn against each other. Every state is its own mean over time exactly when `p` divides the order of the Monster.

**Triviality check.** The content is Ogg's theorem; new is that the readout in it is a mean over time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InterferenceStitch

open Filter Topology RH.OggShtuka RH.GluedGenus ModularCurve CerednikDrinfeld RH.MeasurementFrobenius

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
  [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)]
  (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1)

/-- **With Frobenius for its clock, every state is its own mean over time exactly at the Monster primes.** -/
theorem frobenius_keeps_iff_monster :
    (∀ ρ i j, Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, turned (Tp p K 1 data hKr hlegs hw) ρ t i j) atTop (𝓝 (toC ρ i j))) ↔
      p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  rw [← readout_trivial_iff_monster data hKr hlegs hw]
  exact forall_congr' fun ρ => kept_iff _ ρ

end RH.InterferenceStitch
