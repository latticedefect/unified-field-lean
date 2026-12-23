import Vendor.Whole.Dec18.TurokCmHartnollMp.SpinHalf
import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Vendor.Whole.Dec12.OpenaiErh.DoublingChain

/-!
# The half is the zero-temperature rung

Rung `D` of the ladder is the Kerr hole of mass `D/4` and spin `√(D − 1)/2` (`RH.OpenAIERH.Tensor.rungMass`, `rungSpin`),
with horizons `r₋ = ½` and `r₊ = (D − 1)/2` (`rung_horizons`) and surface gravity `κ(D) = (D − 2)/(D(D − 1))`
(`RH.HawkingRungs.kap`). A weight or dimension `k` has spin axis `(k − 1)/2`, the planes `(k − 2)/2` plus `½`
(`RH.SpinHalf.spinAxis_half`).

* `rung_horizons_spinAxis`: the outer horizon of rung `D` is its spin axis, `r₊ = spinAxis D`, and the inner horizon is the
  half, `r₋ = spinAxis 2 = ½`, at every rung.
* `half_cold_rung_iff`: for `D ≥ 2` these are one condition: the rung has zero temperature (`κ(D) = 0`), its two horizons
  meet (`r₊ = r₋`), its spin axis is `½`, `D = 2`. That rung has no planes, only the half.
* `swap_eq_time_iff_horizon`: at every rung the Frobenius swap `s ↦ (D − 1) − s` is time reversal `s ↦ s̄` exactly on
  `Re s = r₊`.
* `half_is_cold_rung`: so at the cold rung `D = 2` both horizons are `½`, `κ = 0`, and the swap `s ↦ 1 − s` is time
  reversal exactly on `Re s = ½`; the half is the inner horizon of every rung.

On the proof path: the left-over `½` of every dimension (`(D − 1)/2 = planes + ½`) is the cold rung, the extremal hole at
zero Hawking temperature, and there the Frobenius pair acts as reversal of time on the critical line `Re s = ½`.
-/

set_option autoImplicit false

namespace RH.HawkingRungs

open RH.FoldOrbits (spinAxis)
open RH.OpenAIERH.Tensor (kerrRm kerrRp rungMass rungSpin rung_horizons)

/-- **The horizons of rung `D` are spin axes**: for `D ≥ 2`, `r₊ = spinAxis D = (D − 1)/2` and `r₋ = spinAxis 2 = ½`. -/
theorem rung_horizons_spinAxis {D : ℝ} (hD : 2 ≤ D) :
    kerrRp (rungMass D) (rungSpin D) = spinAxis D ∧ kerrRm (rungMass D) (rungSpin D) = spinAxis 2 := by
  obtain ⟨hm, hp⟩ := rung_horizons hD
  refine ⟨by rw [hp]; unfold spinAxis; ring, by rw [hm, (RH.SpinHalf.spinAxis_half 2).2.2]⟩

/-- **Zero temperature, meeting horizons and spin axis `½` are one condition, `D = 2`**, for `D ≥ 2`. -/
theorem half_cold_rung_iff {D : ℝ} (hD : 2 ≤ D) :
    (kap D = 0 ↔ D = 2) ∧
      (kerrRp (rungMass D) (rungSpin D) = kerrRm (rungMass D) (rungSpin D) ↔ D = 2) ∧
      (spinAxis D = 1 / 2 ↔ D = 2) := by
  obtain ⟨hm, hp⟩ := rung_horizons hD
  have hden : 0 < D * (D - 1) := by nlinarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold kap at h
    rcases div_eq_zero_iff.1 h with h | h
    · linarith
    · linarith
  · subst h; unfold kap; norm_num
  · rw [hm, hp] at h; linarith
  · rw [hm, hp, h]; norm_num
  · unfold spinAxis at h; linarith
  · subst h; unfold spinAxis; norm_num

/-- **At every rung the Frobenius swap is time reversal exactly on the outer horizon**: for `D ≥ 2`,
`(D − 1) − s = s̄` iff `Re s = r₊(D)`. -/
theorem swap_eq_time_iff_horizon {D : ℝ} (hD : 2 ≤ D) (s : ℂ) :
    ((D - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s ↔ s.re = kerrRp (rungMass D) (rungSpin D) := by
  rw [RH.SpinHalf.reflect_eq_conj_iff, (rung_horizons_spinAxis hD).1]

/-- **The half is the zero-temperature rung**: at `D = 2` the surface gravity is `0`, both horizons are `½ = spinAxis 2`,
the Frobenius swap `s ↦ 1 − s` is time reversal exactly on `Re s = ½`, and `½` is the inner horizon of every rung
`D ≥ 2`; for `D ≥ 2`, `κ(D) = 0`, `r₊ = r₋` and `spinAxis D = ½` each hold exactly at `D = 2`. -/
theorem half_is_cold_rung :
    kap 2 = 0 ∧ kerrRm (rungMass 2) (rungSpin 2) = 1 / 2 ∧ kerrRp (rungMass 2) (rungSpin 2) = 1 / 2 ∧
      spinAxis 2 = 1 / 2 ∧ (∀ s : ℂ, 1 - s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) ∧
      ∀ {D : ℝ}, 2 ≤ D →
        kerrRm (rungMass D) (rungSpin D) = kerrRm (rungMass 2) (rungSpin 2) ∧
        (kap D = 0 ↔ D = 2) ∧
        (kerrRp (rungMass D) (rungSpin D) = kerrRm (rungMass D) (rungSpin D) ↔ D = 2) ∧
        (spinAxis D = 1 / 2 ↔ D = 2) := by
  obtain ⟨hm2, hp2⟩ := rung_horizons (le_refl (2 : ℝ))
  have hs2 : spinAxis 2 = 1 / 2 := (RH.SpinHalf.spinAxis_half 2).2.2
  refine ⟨((half_cold_rung_iff (le_refl 2)).1).2 rfl, hm2, by rw [hp2]; norm_num, hs2, fun s => ?_,
    fun {D} hD => ⟨by rw [(rung_horizons hD).1, hm2], half_cold_rung_iff hD⟩⟩
  have h := RH.SpinHalf.reflect_eq_conj_iff 2 s
  rw [hs2, show ((2 - 1 : ℝ) : ℂ) = 1 by norm_num] at h
  exact h

end RH.HawkingRungs
