import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCDegree

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem exp_window (x : ℝ) (hx : |x| ≤ 1/1024) :
    |Real.exp x - 1| ≤ 1/512 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp x],
    by linarith [mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le]⟩

/-- The local density relative to the action omitting one link. -/
theorem single_density (β : ℝ) (hb : |β| ≤ 1/32768) (e : Link L) (x : Ω) :
    |piece β (nearFaces {e}) x - 1| ≤ 1/512 := by
  let s := nearFaces {e}
  change |Real.exp (-β * ∑ p ∈ s, contribution x p) - 1| ≤ _
  apply exp_window
  have ht (p : FaceId L) : |contribution x p| ≤ 2 := by
    unfold contribution
    obtain ⟨h, h'⟩ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol x p))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : (s.card : ℝ) ≤ 16 := by exact_mod_cast single_count e
  have hs : |∑ p ∈ s, contribution x p| ≤ 32 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply (Finset.sum_le_sum (s := s) (fun p _ => ht p)).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  rw [abs_mul, abs_neg]
  exact (mul_le_mul hb hs (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The two R-weighted mixed terms both integrate to zero. -/
theorem density_pair (u v n r a : ℝ) (hr : 0 ≤ r) (ha : |a - 1| ≤ 1/512) :
    2 * (u * (v-n) * (r*a)) ≤
      2 * (u * r * (v-n)) + 1/256 * ((u*u*(r*a) + v*v*(r*a)) - n*r*(v-n)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have h₁ := mul_nonneg (show 0 ≤ 1/512 + (a-1) by linarith) (sq_nonneg (u-(v-n)))
  have h₂ := mul_nonneg (show 0 ≤ 1/512 - (a-1) by linarith) (sq_nonneg (u+(v-n)))
  have h₃ := mul_nonneg (show 0 ≤ 2*a-1 by linarith) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  have h : 2 * (u * (v-n) * a) ≤
      2 * (u * (v-n)) + 1/256 * ((u*u*a + v*v*a) - n*(v-n)) := by
    linarith only [h₁, h₂, h₃, sq_nonneg n]
  linarith only [mul_le_mul_of_nonneg_right h hr]

end R35.Block
