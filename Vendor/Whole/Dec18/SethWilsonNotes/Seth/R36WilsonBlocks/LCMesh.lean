import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

def gridPoint (N : ℕ) (i : Fin (N+1)) : ℝ := (i.val : ℝ) * Real.pi / N

theorem gridPoint_bounds {N : ℕ} (hN : 0 < N) (i : Fin (N+1)) :
    0 ≤ gridPoint N i ∧ gridPoint N i ≤ Real.pi := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold gridPoint
  refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_⟩
  rw [mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_right hi Real.pi_pos.le

private def ramp (N i : ℕ) : C(ℝ, ℝ) :=
  ⟨fun t => min 1 (max 0 ((i : ℝ) - (N : ℝ)*t/Real.pi)),
    continuous_const.min (continuous_const.max
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const _)))⟩

private theorem ramp_zero (N i : ℕ) (t : ℝ) (h : (i : ℝ) ≤ (N : ℝ)*t/Real.pi) :
    ramp N i t = 0 := by
  change min (1 : ℝ) (max 0 ((i : ℝ) - (N : ℝ)*t/Real.pi)) = 0
  rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

private theorem ramp_one (N i : ℕ) (t : ℝ) (h : 1 ≤ (i : ℝ) - (N : ℝ)*t/Real.pi) :
    ramp N i t = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

/-- Consecutive differences of the clipped ramps give the nodal tents. -/
def tent (N : ℕ) (i : Fin (N+1)) : C(ℝ, ℝ) := ramp N (i.val+1) - ramp N i.val

theorem tent_nonneg (N : ℕ) (i : Fin (N+1)) (t : ℝ) : 0 ≤ tent N i t := by
  have hi : (i.val : ℝ) ≤ ((i.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i.val
  rw [tent, ContinuousMap.sub_apply, sub_nonneg]
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hi _))

theorem tent_sum (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    (∑ i : Fin (N+1), tent N i t) = 1 := by
  have hlo : (0 : ℝ) ≤ (N : ℝ)*t/Real.pi := by positivity
  have hhi : (N : ℝ)*t/Real.pi ≤ N :=
    (div_le_iff₀ Real.pi_pos).mpr (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _))
  let r := fun i : ℕ => ramp N i t
  have h₀ : r 0 = 0 := ramp_zero N 0 t (by simpa only [Nat.cast_zero] using hlo)
  have h₁ : r (N+1) = 1 := ramp_one N (N+1) t (by rw [Nat.cast_succ]; linarith)
  change (∑ i : Fin (N+1), (r (i.val+1) - r i.val)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun j => r (j+1) - r j) (N+1), Finset.sum_range_sub,
    h₁, h₀, sub_zero]

theorem tent_close {N : ℕ} (hN : 0 < N) (i : Fin (N+1)) (t : ℝ) (ht : tent N i t ≠ 0) :
    |t - gridPoint N i| ≤ Real.pi / N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let x := (N : ℝ)*t/Real.pi
  rw [tent, ContinuousMap.sub_apply] at ht
  have hb : |x - (i.val : ℝ)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · by_contra! h
      have h₀ : 1 ≤ (i.val : ℝ) - x := by linarith
      have h₁ : 1 ≤ ((i.val+1 : ℕ) : ℝ) - x := by rw [Nat.cast_succ]; linarith
      exact ht (by rw [ramp_one N _ t h₁, ramp_one N _ t h₀, sub_self])
    · by_contra! h
      have h₀ : (i.val : ℝ) ≤ x := by linarith
      have h₁ : ((i.val+1 : ℕ) : ℝ) ≤ x := by rw [Nat.cast_succ]; linarith
      exact ht (by rw [ramp_zero N _ t h₁, ramp_zero N _ t h₀, sub_self])
  have hscale : t - gridPoint N i = (x - (i.val : ℝ)) * (Real.pi / N) := by
    unfold x gridPoint
    field_simp
  have hd : 0 ≤ Real.pi / (N : ℝ) := by positivity
  rw [hscale, abs_mul, abs_of_nonneg hd]
  exact mul_le_of_le_one_left hd hb

end R35.Twist
