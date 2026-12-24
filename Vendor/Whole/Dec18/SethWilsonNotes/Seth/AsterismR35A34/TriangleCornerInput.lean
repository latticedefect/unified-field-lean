import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WeightedTail

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMCentre.Toy2D

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- Feed an actual polynomial energy sum to the one-cycle interface.
The auxiliary sequence divides each term by the exponential interface weight. -/
def polyConstantTail {p s a b v e : ℝ} {m : ℕ → ℝ}
    (hp : 0 < p) (hn : ∀ n, 0 ≤ m n)
    (hs : HasSum (fun n => polyTailWeight n * m n) e)
    (hb : Real.exp (3 / 2 * s) * a + Real.exp (4 * s) * b + e ≤ v) :
    GrossTail H p s 0 a b v (fun _ => Real.sqrt e) where
  mass := fun n => polyTailWeight n * m n / grossWeight s (n + 3)
  mass_nonneg := fun n => div_nonneg
    (mul_nonneg (polyTailWeights.nonneg n) (hn n)) (Real.exp_pos _).le
  energy := e
  series := hs.congr_fun fun n => mul_div_cancel₀ _ (show 0 < grossWeight s (n+3) from Real.exp_pos _).ne'
  gross := by
    rw [moment, integral_const, probReal_univ, one_smul, one_div,
      Real.rpow_rpow_inv (Real.sqrt_nonneg _) hp.ne',
      Real.sq_sqrt (hs.nonneg fun n => mul_nonneg (polyTailWeights.nonneg n) (hn n))]
  budget := by simpa only [zero_add] using hb
  nonneg := ae_of_all _ fun _ => Real.sqrt_nonneg _
  integrable := integrable_const _

theorem continuous_corner (β : ℝ) : Continuous (corner β) := by
  have he (W : G) : corner β W = |HaarKernel.avg (allKernels β W - 1)| := by
    rw [HaarKernel.avg_eq]
    rfl
  simp_rw [funext he]
  exact (HaarKernel.avg.continuous.comp
    ((allKernels β).continuous.sub continuous_const)).abs

variable {β p v : ℝ}

theorem corner_dom (hβ : 0 < β) {e : ℝ}
    (hs : HasSum (fun n => polyTailWeight n * (mass β (n+3)).a) e) (W : G) :
    corner β W ≤ |cornerMode β 1 * chiK 1 W| + |cornerMode β 2 * chiK 2 W| +
      Real.sqrt e := by
  have ht := (hasSum_nat_add_iff' 2).mpr (positive_corner hβ W)
  have hd := polyTailWeights.evaluation (m := fun k => (mass β k).a)
    (fun k => (mass_nonneg β k).1) hs.summable
  have hu (n : ℕ) : ‖cornerMode β (n+2+1) * chiK (n+2+1) W‖ ≤
      ((n : ℝ) + 4) * Real.sqrt (mass β (n+3)).a := by
    rw [Real.norm_eq_abs, abs_mul, corner_mass β (by omega : n + 3 ≠ 0),
      Real.sqrt_sq_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_chiK_dimension _ W).trans_eq (by push_cast; ring)
  have hb := (ht.norm_le_of_bounded hd.1.hasSum hu).trans hd.2
  rw [one_mul, hs.tsum_eq, Real.norm_eq_abs, Finset.sum_range_succ, Finset.sum_range_one] at hb
  let x := ∫ I, ∫ O, full β W I O - 1 ∂H ∂H
  let y := cornerMode β 1 * chiK 1 W + cornerMode β 2 * chiK 2 W
  change |x - y| ≤ Real.sqrt e at hb
  calc
    corner β W = |y + (x - y)| := by rw [add_sub_cancel]; rfl
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hb)

/-- Exact two low character moments and the entire high-spin polynomial budget. -/
def cornerSupply (hβ : 0 < β) (hp : 0 < p)
    (hs : HasSum (fun n => polyTailWeight n * (mass β (n+3)).a)
      (v - Real.exp (3 / 2 * sGross p) * (mass β 1).a -
        Real.exp (4 * sGross p) * (mass β 2).a)) :
    OneCycleInput H p (sGross p) 0 (mass β 1).a (mass β 2).a v (corner β) where
  v0_nonneg := le_rfl
  v12_nonneg := (mass_nonneg β 1).1
  v2_nonneg := (mass_nonneg β 2).1
  low := fun W => |cornerMode β 1 * chiK 1 W|
  spin := fun W => |cornerMode β 2 * chiK 2 W|
  tail := fun _ => Real.sqrt (v - Real.exp (3 / 2 * sGross p) * (mass β 1).a -
        Real.exp (4 * sGross p) * (mass β 2).a)
  low_moments := by
    rw [corner_mass β (by decide : 1 ≠ 0)]
    simpa using chiK_even_moments 1 (cornerMode β 1) 2 chiK_fourth_low.1
  spin_moments := by
    rw [corner_mass β (by decide : 2 ≠ 0)]
    have h := chiK_even_moments 2 (cornerMode β 2) 3 chiK_fourth_low.2
    exact { h with fourth := h.fourth.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) }
  tail_data := polyConstantTail hp (fun n => (mass_nonneg β (n+3)).1) hs (by linarith)
  nonneg := ae_of_all _ fun _ => abs_nonneg _
  meas := (continuous_corner β).aestronglyMeasurable
  dom := ae_of_all _ (corner_dom hβ hs)

end R35.Triangle
