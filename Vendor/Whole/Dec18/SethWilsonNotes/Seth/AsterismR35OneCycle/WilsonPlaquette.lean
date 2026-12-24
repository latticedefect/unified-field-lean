import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCharacters
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCoefficient
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharComplete

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35

noncomputable section

/-- True normalized coefficient of the unnormalized character χₖ. -/
def wilsonMode (β : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * cHat β k

/-- The index n = 0 starts at doubled spin 3. -/
def wilsonPolyEnergy (β : ℝ) : ℝ :=
  ∑' n : ℕ, polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2

/-- This is the two-mode budget alone. No exponential weight is used on the tail. -/
def lowEnergy (s a b : ℝ) : ℝ :=
  Real.exp (3 / 2 * s) * a ^ 2 + Real.exp (4 * s) * b ^ 2

/-- The lp1c formula with the full joint budget for a single normalized Wilson face. -/
def wilsonLp1c (β p : ℝ) : ℝ :=
  lp1c p (sGross p) 0 (wilsonMode β 1 ^ 2) (wilsonMode β 2 ^ 2)
    (lowEnergy (sGross p) (wilsonMode β 1) (wilsonMode β 2) + wilsonPolyEnergy β)

private def lowMagnitude (a b : ℝ) (U : SUN 2) : ℝ :=
  |a * chiK 1 U + b * chiK 2 U|

variable {β p : ℝ}

private theorem low_bound (a b s : ℝ) (hp : p = 3 ∨ p = 4) :
    Integrable (fun U => lowMagnitude a b U ^ p) (sunHaar 2) ∧
      moment (sunHaar 2) p (lowMagnitude a b) ≤ lp1c p s 0 (a^2) (b^2) (lowEnergy s a b) := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hi := chiK_even_moments 2 b 3 chiK_fourth_low.2
  refine oneCycle_le (hp := hp) {
    v0_nonneg := le_rfl
    v12_nonneg := sq_nonneg _
    v2_nonneg := sq_nonneg _
    low := fun U => |a * chiK 1 U|
    spin := fun U => |b * chiK 2 U|
    tail := fun _ => 0
    low_moments := by simpa using chiK_even_moments 1 a 2 chiK_fourth_low.1
    spin_moments := { hi with
      fourth := hi.fourth.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) }
    tail_data := {
      mass := fun _ => 0
      mass_nonneg := fun _ => le_rfl
      energy := 0
      series := by simp
      gross := by simp [moment, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
      budget := by simp [lowEnergy]
      nonneg := ae_of_all _ fun _ => le_rfl
      integrable := integrable_const _ }
    nonneg := ae_of_all _ fun _ => abs_nonneg _
    meas := ((continuous_const.mul (continuous_chiK 1)).add
      (continuous_const.mul (continuous_chiK 2))).abs.aestronglyMeasurable
    dom := ae_of_all _ fun U => by simpa [lowMagnitude] using
      (abs_add_le (a * chiK 1 U) (b * chiK 2 U)) }

theorem wilson_normalized_hasSum (hβ : 0 < β) (U : SUN 2) :
    HasSum (fun k => wilsonMode β k * chiK k U) (plaqWeight β U / Zβ β) := by
  have he (k : ℕ) : aW β k * chiK k U / Zβ β = wilsonMode β k * chiK k U := by
    rw [aW_eq, wilsonMode]
    field_simp [(Zβ_pos β).ne']
  simpa only [he] using (hasSum_plaqWeight hβ U).div_const (Zβ β)

theorem wilson_residual_bound (hβ : 0 < β) (U : SUN 2) :
    |plaqWeight β U / Zβ β - 1 -
      (wilsonMode β 1 * chiK 1 U + wilsonMode β 2 * chiK 2 U)| ≤
        Real.sqrt (wilsonPolyEnergy β) := by
  have hs := (hasSum_nat_add_iff' 3).mpr (wilson_normalized_hasSum hβ U)
  have hn (n : ℕ) :
      ‖wilsonMode β (n + 3) * chiK (n + 3) U‖ ≤ ((n : ℝ) + 4) ^ 2 * cHat β (n + 3) := by
    have hc := cHat_pos hβ (n + 3)
    rw [Real.norm_eq_abs, abs_mul, wilsonMode, abs_of_pos (mul_pos (by positivity) hc)]
    apply (mul_le_mul_of_nonneg_left (abs_chiK_dimension (n+3) U)
      (mul_pos (by positivity) hc).le).trans
    exact le_of_eq (by push_cast; ring)
  have he := wilson_poly_evaluation hβ
  have hr := (hs.norm_le_of_bounded he.1.hasSum hn).trans he.2
  have hz : wilsonMode β 0 * chiK 0 U = 1 := by simp [wilsonMode, chiK_zero, cHat_zero hβ]
  rw [Real.norm_eq_abs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hz] at hr
  rwa [show plaqWeight β U / Zβ β - 1 -
      (wilsonMode β 1 * chiK 1 U + wilsonMode β 2 * chiK 2 U) = plaqWeight β U / Zβ β -
      (1 + wilsonMode β 1 * chiK 1 U + wilsonMode β 2 * chiK 2 U) by ring]

private theorem lp1c_add_poly (p s a b e : ℝ) (he : 0 ≤ e) :
    lp1c p s 0 (a^2) (b^2) (lowEnergy s a b) + Real.sqrt e =
      lp1c p s 0 (a^2) (b^2) (lowEnergy s a b + e) := by
  have hz : lowEnergy s a b - 0 - Real.exp (3 / 2 * s) * a ^ 2 -
      Real.exp (4 * s) * b ^ 2 = 0 := by unfold lowEnergy; ring
  have hr : lowEnergy s a b + e - 0 - Real.exp (3 / 2 * s) * a ^ 2 -
      Real.exp (4 * s) * b ^ 2 = e := by unfold lowEnergy; ring
  simp only [lp1c, hz, hr, max_self, max_eq_right he, Real.sqrt_zero, add_zero]

/-- Single SU(2) Wilson plaquette under normalized Haar. The coefficient of χ₀
is exactly one and is subtracted. Every higher coefficient is retained. -/
theorem wilson_plaquette_lp1c (hβ : 0 < β) (hp : p = 3 ∨ p = 4) :
    Integrable (fun U => |plaqWeight β U / Zβ β - 1| ^ p) (sunHaar 2) ∧
      (∫ U, |plaqWeight β U / Zβ β - 1| ^ p ∂(sunHaar 2)) ^ (1 / p) ≤
        wilsonLp1c β p := by
  let a := wilsonMode β 1
  let b := wilsonMode β 2
  let B := Real.sqrt (wilsonPolyEnergy β)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp0 := zero_lt_one.trans_le hp1
  have hL : ∀ᵐ U ∂(sunHaar 2), 0 ≤ lowMagnitude a b U := ae_of_all _ fun _ => abs_nonneg _
  obtain ⟨il, hl⟩ := low_bound a b (sGross p) hp
  obtain ⟨iall, hall⟩ := moment_add_le (b := fun _ => B) hp1 hL (ae_of_all _ fun _ => hB)
    il (integrable_const _)
  have hc : Continuous (fun U => |plaqWeight β U / Zβ β - 1|) :=
    (((continuous_plaqWeight β).div_const _).sub continuous_const).abs
  have hdom (U : SUN 2) : |plaqWeight β U / Zβ β - 1| ≤ lowMagnitude a b U + B := by
    let y := a * chiK 1 U + b * chiK 2 U
    let z := plaqWeight β U / Zβ β - 1
    calc
      |z| = |y + (z - y)| := by rw [add_sub_cancel]
      _ ≤ |y| + B := (abs_add_le _ _).trans
        (add_le_add le_rfl (wilson_residual_bound hβ U))
  obtain ⟨ia, ha⟩ := moment_mono hp0 (ae_of_all _ fun U => abs_nonneg _)
    hc.aestronglyMeasurable (ae_of_all _ hdom) iall
  have hconst : moment (sunHaar 2) p (fun _ => B) = B := by
    rw [moment, integral_const, probReal_univ, one_smul, one_div,
      Real.rpow_rpow_inv hB hp0.ne']
  have hE : 0 ≤ wilsonPolyEnergy β :=
    tsum_nonneg fun n => mul_nonneg (polyTailWeights.nonneg n) (sq_nonneg _)
  exact ⟨ia, ((ha.trans hall).trans (add_le_add hl hconst.le)).trans
    (lp1c_add_poly p (sGross p) a b _ hE).le⟩

end

end R35
