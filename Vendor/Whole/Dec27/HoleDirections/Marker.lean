import Vendor.Whole.Dec27.HoleDirections.Plaquette
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Vendor.Whole.Dec18.SethWilsonNotes.WilsonEdgeODE

/-!
# The marker: the mean of `½tr(U²)` over one plaquette changes sign exactly once

Tom, 2026-12-27: "Prove the marker. Prove the average of ½tr(U²) changes sign exactly once in β; doesn't move the gap".

`Plaquette.lean` reads a plane of a Myers–Perry hole as an SU(2) plaquette `U`: equal spins hold while `½tr(U²) > 0`. Here `U` is a random plaquette with Wilson's weight `e^{β ½tr U}` on SU(2), `β ≥ 0`, and `meanTwice β` the mean of `½tr(U²)`.

* **`meanTwice_eq`**: for `β > 0` it is `1 - 6 m/β`, `m = I₂(β)/I₁(β)` the mean of `½tr U` (`RH.WilsonBessel.mR`). `meanTwice_zero`: it is `-½` at `β = 0`.
* **`meanTwice_strictMonoOn`**: it increases strictly for `β ≥ 0`. Its slope is `6 (4m - β (1 - m²))/β²`, positive by `RH.WilsonBessel.gW_pos`.
* **`marker`**: there is one coupling `β₀` with `72/5 < β₀² ≤ 18`, so between `3.79` and `4.25`; the mean is negative below it, zero at it and positive above it. **`marker_unique`**: it is the only zero for `β ≥ 0`. `mean_at_marker`: there the mean of `½tr U` is `β₀/6`.
* `meanTwice_neg`: the mean is even in `β`, so for all real `β` there is also `-β₀`.

**Triviality check.** The formula is a recurrence of Bessel functions. The content is that `m/β` decreases, and that is `gW_pos`, the comparison at spin 1 of the one-link ratio with the Hecke edge.

**What is not here.** The plaquette of the four-dimensional lattice, whose neighbours are not integrated out here. And the marker says nothing on a mass gap: `½tr(U²)` is a function of the angle of `U` alone, so a U(1) plaquette has the same question, and U(1) has no gap at weak coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.WilsonBessel
open YMCentre.Compactified (halfReTr)
open RH.ClassGaugeBridge (decayRatio r1)
open RH.WilsonEdgeODE (pX pX_nonneg)
open Set

/-- **The mean of `½tr(U²)`** over one SU(2) plaquette with the weight `e^{β ½tr U}`. -/
def meanTwice (β : ℝ) : ℝ := (∫ U, plaqWeight β U * halfReTr (U * U) ∂sunHaar 2) / Zβ β

theorem twice_chi (U : SUN 2) : halfReTr (U * U) = (chiK 2 U - 1) / 2 := by
  rw [twice, chiK_two, ← RH.SharedLink.halfReTr_eq]; ring

/-- It is `(3 ĉ₂ - 1)/2`, `ĉ₂` the normalised character of spin 1. -/
theorem meanTwice_cHat (β : ℝ) : meanTwice β = (3 * cHat β 2 - 1) / 2 := by
  have hZ := (Zβ_pos β).ne'
  have i1 : Integrable (fun U => plaqWeight β U * chiK 2 U) (sunHaar 2) := integrable_sunHaar ((continuous_plaqWeight β).mul (continuous_chiK 2))
  have i2 : Integrable (plaqWeight β) (sunHaar 2) := integrable_sunHaar (continuous_plaqWeight β)
  have e : ∫ U, plaqWeight β U * halfReTr (U * U) ∂sunHaar 2 = (aW β 2 - Zβ β) / 2 := by
    rw [aW, Zβ, ← integral_sub i1 i2, ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only; rw [twice_chi]; ring)
  rw [meanTwice, e, aW_eq]
  push_cast; field_simp; ring

/-- **In the mean plaquette `m`**: `1 - 6 m/β`. -/
theorem meanTwice_eq {β : ℝ} (hβ : 0 < β) : meanTwice β = 1 - 6 * mR β / β := by
  have h1 := bJ_pos 1 hβ
  have h2 := bJ_rec 1 β
  push_cast at h2
  rw [meanTwice_cHat, RH.MigdalJoin.cHat_eq_decayRatio hβ, decayRatio_eq 2 (half_pos hβ), show 2 * (β / 2) = β by ring, mR]
  have h3 : bJ (2 + 1) β = bJ 1 β - 4 * bJ 2 β / β := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hβ.ne']; linarith
  rw [h3]; field_simp; ring

/-- At `β = 0` every plaquette has the same weight, and the mean is `-½`. -/
theorem meanTwice_zero : meanTwice 0 = -1 / 2 := by
  have h1 : aW 0 2 = 0 := by
    have h := char_orthonormal openSU2CharacterStatements 2 0
    simp only [chiK_zero, mul_one] at h
    rw [if_neg (by norm_num)] at h
    have e : ∀ U : SUN 2, plaqWeight 0 U * chiK 2 U = chiK 2 U := fun U => by simp [plaqWeight]
    simp only [aW, e]; exact h
  have h : cHat 0 2 = 0 := by
    rw [aW_eq] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by norm_num) (Zβ_pos 0).ne')
  rw [meanTwice_cHat, h]; norm_num

/-! ### It increases -/

/-- `m < β/4`. -/
theorem mR_lt {β : ℝ} (hβ : 0 < β) : mR β < β / 4 := by
  have h1 := cHat_pos hβ 2
  have h2 := meanTwice_cHat β
  rw [meanTwice_eq hβ] at h2
  have h3 : 4 * (mR β / β) < 1 := by have : 6 * mR β / β = 6 * (mR β / β) := by ring
                                     linarith
  have h4 : mR β / β < 1 / 4 := by linarith
  rw [div_lt_iff₀ hβ] at h4; linarith

theorem meanTwice_hasDerivAt {β : ℝ} (hβ : 0 < β) : HasDerivAt meanTwice (6 * (4 * mR β - β * (1 - mR β ^ 2)) / β ^ 2) β := by
  have h := (((hasDerivAt_mR hβ).const_mul 6).fun_div (hasDerivAt_id' β) hβ.ne').const_sub 1
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hβ] with y hy using meanTwice_eq hy
  · field_simp; ring

/-- **The mean of `½tr(U²)` increases strictly with the coupling.** -/
theorem meanTwice_strictMonoOn : StrictMonoOn meanTwice (Ici 0) := by
  have pos : StrictMonoOn meanTwice (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun β hβ => (meanTwice_hasDerivAt hβ).continuousAt.continuousWithinAt) fun β hβ => ?_
    rw [interior_Ioi] at hβ
    have hβ' : 0 < β := hβ
    rw [(meanTwice_hasDerivAt hβ').deriv]
    have h1 := gW_pos hβ'
    have h2 := pow_pos (mR_pos hβ') 3
    unfold gW at h1
    exact div_pos (by nlinarith) (by positivity)
  intro x hx y hy hxy
  rcases (mem_Ici.1 hx).eq_or_lt with h | h
  · subst h
    have h1 := mR_lt hxy
    have h2 : 6 * mR y / y < 3 / 2 := by rw [div_lt_iff₀ hxy]; linarith
    rw [meanTwice_zero, meanTwice_eq hxy]; linarith
  · exact pos h (h.trans hxy) hxy

/-! ### The sign change -/

/-- Below `β² = 72/5` the mean is negative. -/
theorem meanTwice_low {β : ℝ} (hβ : 0 < β) (h : β ^ 2 ≤ 72 / 5) : meanTwice β < 0 := by
  rw [meanTwice_eq hβ, sub_neg, lt_div_iff₀ hβ, one_mul]
  by_contra hno
  have h1 := gW_pos hβ
  have h0 := mR_pos hβ
  have h2 : mR β ≤ β / 6 := by linarith
  unfold gW at h1
  -- `m (4 - m²) + β m²` increases with `m`
  have h3 : mR β * (4 - mR β ^ 2) + β * mR β ^ 2 ≤ β / 6 * (4 - (β / 6) ^ 2) + β * (β / 6) ^ 2 := by
    have h4 : 0 ≤ 4 - (mR β ^ 2 + mR β * (β / 6) + (β / 6) ^ 2) + β * (mR β + β / 6) := by
      have h5 : mR β < 1 := mR_lt_one hβ
      nlinarith [mul_pos hβ h0, sq_nonneg (β / 6)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h4]
  nlinarith

/-- From `β² = 18` on it is not negative. -/
theorem meanTwice_high {β : ℝ} (hβ : 0 < β) (h : 18 ≤ β ^ 2) : 0 ≤ meanTwice β := by
  rw [meanTwice_eq hβ, sub_nonneg, div_le_iff₀ hβ, one_mul]
  by_contra hno
  have h1 := pX_nonneg hβ
  unfold pX at h1
  have h2 : β / 6 < mR β := by linarith
  have h3 : 1 / 2 < 3 * mR β / β := by rw [lt_div_iff₀ hβ]; linarith
  nlinarith

/-- **The mean of `½tr(U²)` changes sign exactly once**, at a coupling `β₀` with `72/5 < β₀² ≤ 18`: the planes come apart below it and hold together above it. -/
theorem marker : ∃ β₀ : ℝ, 0 < β₀ ∧ 72 / 5 < β₀ ^ 2 ∧ β₀ ^ 2 ≤ 18 ∧ meanTwice β₀ = 0 ∧ (∀ β, 0 ≤ β → β < β₀ → meanTwice β < 0) ∧ ∀ β, β₀ < β → 0 < meanTwice β := by
  have a0 : (0 : ℝ) < √(72 / 5) := Real.sqrt_pos.2 (by norm_num)
  have a1 : √(72 / 5) ^ 2 = (72 / 5 : ℝ) := Real.sq_sqrt (by norm_num)
  have b1 : √18 ^ 2 = (18 : ℝ) := Real.sq_sqrt (by norm_num)
  have hab : √(72 / 5) ≤ √(18 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
  have hc : ContinuousOn meanTwice (Icc √(72 / 5) √18) := fun β hβ => (meanTwice_hasDerivAt (a0.trans_le hβ.1)).continuousAt.continuousWithinAt
  obtain ⟨β₀, hβ₀, hz⟩ := intermediate_value_Icc hab hc ⟨(meanTwice_low a0 a1.le).le, meanTwice_high (a0.trans_le hab) b1.ge⟩
  have h0 : 0 < β₀ := a0.trans_le hβ₀.1
  refine ⟨β₀, h0, ?_, ?_, hz, fun β h1 h2 => ?_, fun β h1 => ?_⟩
  · by_contra h
    exact (meanTwice_low h0 (not_lt.1 h)).ne hz
  · rw [← b1]; exact pow_le_pow_left₀ h0.le hβ₀.2 2
  · rw [← hz]; exact meanTwice_strictMonoOn h1 h0.le h2
  · rw [← hz]; exact meanTwice_strictMonoOn h0.le (h0.trans h1).le h1

/-- **There is one such coupling**, and no other zero for `β ≥ 0`. -/
theorem marker_unique : ∃! β : ℝ, 0 ≤ β ∧ meanTwice β = 0 := by
  obtain ⟨β₀, h0, -, -, hz, -, -⟩ := marker
  exact ⟨β₀, ⟨h0.le, hz⟩, fun β hβ => meanTwice_strictMonoOn.injOn hβ.1 h0.le (hβ.2.trans hz.symm)⟩

/-- **At the marker the mean of `½tr U` is `β/6`.** -/
theorem mean_at_marker {β : ℝ} (hβ : 0 < β) : meanTwice β = 0 ↔ cHat β 1 = β / 6 := by
  have h : cHat β 1 = mR β := by rw [RH.MigdalJoin.cHat_eq_decayRatio hβ, decayRatio_eq 1 (half_pos hβ), show 2 * (β / 2) = β by ring]; rfl
  rw [h, meanTwice_eq hβ, sub_eq_zero, eq_comm, div_eq_iff hβ.ne', one_mul]
  constructor <;> intro h1 <;> linarith

/-- The mean is even in `β`: `U ↦ -U` changes the sign of `½tr U` and keeps `U²`. -/
theorem meanTwice_neg (β : ℝ) : meanTwice (-β) = meanTwice β := by
  have hn : ∀ U : SUN 2, halfReTr (YMIRBasin.ConcreteHaar.negOne * U) = -halfReTr U := halfReTr_negOne_mul
  have hw : ∀ U : SUN 2, plaqWeight (-β) (YMIRBasin.ConcreteHaar.negOne * U) = plaqWeight β U := fun U => by unfold plaqWeight; rw [hn]; congr 1; ring
  have h2 : ∀ U : SUN 2, halfReTr (YMIRBasin.ConcreteHaar.negOne * U * (YMIRBasin.ConcreteHaar.negOne * U)) = halfReTr (U * U) := fun U => by
    rw [twice, twice, ← RH.SharedLink.halfReTr_eq, ← RH.SharedLink.halfReTr_eq, hn]; ring
  have e1 : ∫ U, plaqWeight (-β) U * halfReTr (U * U) ∂sunHaar 2 = ∫ U, plaqWeight β U * halfReTr (U * U) ∂sunHaar 2 := by
    rw [← integral_mul_left_eq_self (μ := sunHaar 2) _ YMIRBasin.ConcreteHaar.negOne]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only; rw [hw, h2])
  have e2 : Zβ (-β) = Zβ β := by
    unfold Zβ
    rw [← integral_mul_left_eq_self (μ := sunHaar 2) _ YMIRBasin.ConcreteHaar.negOne]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => hw U)
  rw [meanTwice, meanTwice, e1, e2]

end RH.HoleDirections

end

#print axioms RH.HoleDirections.twice_chi
#print axioms RH.HoleDirections.meanTwice_cHat
#print axioms RH.HoleDirections.meanTwice_eq
#print axioms RH.HoleDirections.meanTwice_zero
#print axioms RH.HoleDirections.mR_lt
#print axioms RH.HoleDirections.meanTwice_hasDerivAt
#print axioms RH.HoleDirections.meanTwice_strictMonoOn
#print axioms RH.HoleDirections.meanTwice_low
#print axioms RH.HoleDirections.meanTwice_high
#print axioms RH.HoleDirections.marker
#print axioms RH.HoleDirections.marker_unique
#print axioms RH.HoleDirections.mean_at_marker
#print axioms RH.HoleDirections.meanTwice_neg
