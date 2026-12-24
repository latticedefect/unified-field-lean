import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAffinity

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 230000

open StatementsV3 R35.Cut YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Spokes

variable {L n : ℕ} [NeZero L]

section
variable (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (Cut.boundary (A i)) (Cut.boundary (A j)))
    {F : LatticeConfig 2 L → ℝ} (hf : Continuous F) (hF : ∀ i, Supports (A i) F)
include hd hf hF

/-- Pair the projected predictor with the source itself. -/
theorem predictor_self :
    wilsonExpectation 2 L β (fun U => predictor β A F U * F U) = retained β A F :=
  (signed_projection β (signed_cont β A hf) (signed_swap β A F) hf).symm.trans
    (self_overlap β A hd hf hF)

variable (hz : wilsonExpectation 2 L β F = 0)
include hz

theorem retained_lower_test :
    retained β A F ≤ Real.sqrt (score β A F) * Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) := by
  have hp := projected_cs β (signed_cont β A hf) (signed_swap β A F) hf hz
  rw [signed_projection β (signed_cont β A hf) (signed_swap β A F) hf] at hp
  rw [predictor_square β A hf, ← predictor_self β A hd hf hF]
  exact (le_abs_self _).trans hp

theorem score_requires {c : ℝ} (hc : 0 ≤ c)
    (ht : score β A F ≤ c ^ 2 * wilsonExpectation 2 L β (fun U => F U ^ 2)) :
    retained β A F ≤ c * wilsonExpectation 2 L β (fun U => F U ^ 2) := by
  have hp : 0 ≤ wilsonExpectation 2 L β (fun U => F U ^ 2) := by
    rw [← diff_square β hf hz, average]
    exact div_nonneg (MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)
  apply (retained_lower_test β A hd hf hF hz).trans
  apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, mul_assoc, Real.mul_self_sqrt hp]

/-- The variance removed by the signed exchanges is small if original
and exchanged laws have little common mass and the mark has small range. -/
theorem variance_affinity {D : ℝ} (hD : ∀ U V, |F U - F V| ≤ D) :
    2 * (wilsonExpectation 2 L β (fun U => F U ^ 2) - retained β A F) ≤ D ^ 2 * ∑ i, affinity β (A i) := by
  have hc : Continuous (fun p => 1 - product β A p) :=
    continuous_const.sub (continuous_product β A)
  have hh : Continuous (fun p => diff F p ^ 2) := (diff_cont hf).pow 2
  have hj : Continuous (fun p => product β A p * diff F p * diff F p) :=
    ((continuous_product β A).mul (diff_cont hf)).mul (diff_cont hf)
  have he : wilsonExpectation 2 L β (fun U => F U ^ 2) - retained β A F =
      average β (fun p => (1 - product β A p) * diff F p ^ 2) := by
    rw [← diff_square β hf hz, ← self_overlap β A hd hf hF, ← average_sub β hh hj]
    exact congrArg (average β) (funext fun p => by ring)
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (affinity_product β A) (sq_nonneg D))
  rw [mul_left_comm (D ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi : Continuous (fun p => (1 - product β A p) * diff F p ^ 2) := hc.mul hh
  rw [average, average, ← mul_div_assoc, ← MeasureTheory.integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply MeasureTheory.integral_mono (average_integrable β hi) ((average_integrable β hc).const_mul _)
  intro p
  have hp : 0 ≤ 1 - product β A p := by
    have hu := (overlap_loss (fun i => field β (A i) p)).1
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hu) (by norm_num : (0:ℝ) < 2)
  change Real.exp _ * ((1 - product β A p) * diff F p ^ 2) ≤ D ^ 2 * (Real.exp _ * _)
  rw [← mul_assoc, mul_comm (D ^ 2)]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hD _ _).trans (le_abs_self D)))
    (mul_nonneg (Real.exp_pos _).le hp)

end

theorem necessary_overlap (β : ℝ) (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (ht : SourceTest β s t c) (F : C(Slice 0 s, ℝ)) (hz : rowMean β F = 0)
    {D : ℝ} (hD : ∀ U V, |F U - F V| ≤ D) :
    2 * (1 - c) * wilsonExpectation 2 L β (fun U => probe F U ^ 2) ≤
      D ^ 2 * ∑ i, affinity β (slab s t i) := by
  have ha := variance_affinity β (slab s t) (slab_disjoint s t) (probe F).continuous
    (fun i => slab_source s t i F) hz (D := D) (fun U V => hD (restrictTime 0 s U) (restrictTime 0 s V))
  have hb := score_requires β (slab s t) (slab_disjoint s t) (probe F).continuous
    (fun i => slab_source s t i F) hz hc (ht F hz)
  linarith only [ha, hb]

end R35.Spokes
