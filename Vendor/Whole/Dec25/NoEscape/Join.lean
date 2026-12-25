import Vendor.Whole.Dec25.NoEscape.Cusp
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit

/-!
# `NoEscape` is a theorem

* `cusp_integral_le`: for a Hilbert basis of Hecke waves and `Y ≥ 1`, `∫_{tile, y > Y} |ψ_j|² ≤ 2³² Y^{−1/4}` for every `j`.
* **`noEscape : RH.GravityLaw.ClassicalLimit.NoEscape`**, with no hypothesis: Soundararajan's theorem, the field `no_escape` of
  `RH.GravityLaw.Root.OpenInputs` (`Vendor/Whole/Dec24/GravityLaw/Root/OpenInputs.lean`).
* `que_of_limitsAreArea`: quantum unique ergodicity on the table follows from Lindenstrauss's statement `LimitsAreArea` alone
  (`que_of_lindenstrauss_soundararajan`, `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean`).
* `waveLimits_of_limitsAreArea`: the same for `WaveLimitsExist` (`que_iff_limits`).

Used by name: `NoEscape`, `LimitsAreArea`, `integrableOn_sq`, `integral_sq` (`ClassicalLimit/QueLimits.lean`);
`QuantumUniqueErgodicity`, `WaveLimitsExist`, `que_of_lindenstrauss_soundararajan`, `que_iff_limits` (`ClassicalLimit.lean`);
`IsWaveBasis`, `IsWaveClass.wave` (`WaveBasis/Basis.lean`); `cusp_le` (`Cusp.lean`, this folder).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit UpperHalfPlane

open scoped ENNReal

/-- **The cusp of a basis wave**: `∫_{tile, y > Y} |ψ_j|² dμ ≤ 2³² Y^{−1/4}` for `Y ≥ 1`, uniformly in `j`. -/
theorem cusp_integral_le {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) (j : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ j z‖ ^ 2 ≤ 2 ^ 32 * Y ^ (-(1 / 4 : ℝ)) := by
  have hint := integrableOn_sq hb j
  have hc : 0 ≤ 2 ^ 32 * Y ^ (-(1 / 4 : ℝ)) := by positivity
  have hcusp := cusp_le (hb j).wave hY
  have htile : ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 = 1 := by
    have e := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by positivity)
    rw [integral_sq hb j, ENNReal.ofReal_one] at e
    rw [e]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [htile, mul_one] at hcusp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity)
    ((hint.mono_set inter_subset_left).aestronglyMeasurable)]
  have e2 : ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ENNReal.ofReal (‖ψ j z‖ ^ 2) =
      ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ j z‖ₑ ^ 2 :=
    lintegral_congr fun z => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e2]
  calc (∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ j z‖ₑ ^ 2).toReal
      ≤ (ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ)))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcusp
    _ = 2 ^ 32 * Y ^ (-(1 / 4 : ℝ)) := ENNReal.toReal_ofReal hc

/-- **Soundararajan's theorem, `NoEscape`**: no mass of the Hecke waves escapes into the cusp, uniformly in `j`. No hypothesis. -/
theorem noEscape : NoEscape := by
  intro b ψ s lam hb ε hε
  set Y : ℝ := max 1 ((2 ^ 32 / ε) ^ 4) with hYdef
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hY0 : 0 < Y := by linarith
  refine ⟨Y, fun j => (cusp_integral_le hb j hY1).trans ?_⟩
  set r := Y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hY0 _
  have hr4 : r ^ 4 = Y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hrε : 2 ^ 32 / ε ≤ r := by
    have h1 : (2 ^ 32 / ε) ^ 4 ≤ r ^ 4 := by rw [hr4]; exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (by positivity) hr0.le (by norm_num)).1 h1
  rw [Real.rpow_neg hY0.le, ← hr, ← div_eq_mul_inv, div_le_iff₀ hr0]
  rw [div_le_iff₀ hε] at hrε
  linarith

/-- **Quantum unique ergodicity from Lindenstrauss's statement alone.** -/
theorem que_of_limitsAreArea (hL : LimitsAreArea) : QuantumUniqueErgodicity :=
  que_of_lindenstrauss_soundararajan hL noEscape

/-- **The wave densities converge, from Lindenstrauss's statement alone.** -/
theorem waveLimits_of_limitsAreArea (hL : LimitsAreArea) : WaveLimitsExist :=
  que_iff_limits.1 (que_of_limitsAreArea hL)

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.cusp_integral_le
#print axioms RH.GravityLaw.NoEscapeProof.noEscape
#print axioms RH.GravityLaw.NoEscapeProof.que_of_limitsAreArea
#print axioms RH.GravityLaw.NoEscapeProof.waveLimits_of_limitsAreArea
