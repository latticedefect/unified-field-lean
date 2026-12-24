import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Cross

noncomputable section

/-- The logarithm floor in the pattern loop of 46B. -/
def logFloor (t : ℝ) : ℝ := Real.log (max t ((1:ℝ)/10^30))

def weightedMean {ι : Type} (s : Finset ι) (count : ι → ℕ) (v : ι → ℝ) : ℝ :=
  Real.exp ((∑ i ∈ s, (count i : ℝ) * logFloor (v i)) / 384)

theorem weightedMean_le {ι : Type} (s : Finset ι) (count : ι → ℕ) (v : ι → ℝ)
    (hc : ∑ i ∈ s, count i = 384) (hv : ∀ i ∈ s, v i ≤ 1/25) :
    weightedMean s count v ≤ 1/25 := by
  have ht : (∑ i ∈ s, (count i : ℝ)) = 384 := by exact_mod_cast hc
  have he : (∑ i ∈ s, (count i : ℝ) * logFloor (v i)) ≤
      ∑ i ∈ s, (count i : ℝ) * Real.log (1/25) := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    apply Real.log_le_log
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^30) (le_max_right _ _)
    · exact max_le (hv i hi) (by norm_num)
  rw [← Finset.sum_mul, ht] at he
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 1/25))
  linarith only [he]

def drawMean (u : Draw → ℝ) : ℝ :=
  Real.exp ((∑ ω, logFloor (u ω)) / 384)

theorem draw_le {u : Draw → ℝ} (hu : ∀ ω, u ω ≤ 1/25) : drawMean u ≤ 1/25 := by
  have h := weightedMean_le Finset.univ (fun _ : Draw => 1) u
    (by rw [Finset.sum_const, Finset.card_univ, card_draw]; norm_num) (fun ω _ => hu ω)
  simpa only [drawMean, weightedMean, Nat.cast_one, one_mul] using h

/-- Group identical patterns by any finite key, counting multiplicities exactly. -/
theorem count_draws {ι : Type} [DecidableEq ι] (key : Draw → ι) (v : ι → ℝ) :
    let keys := Finset.univ.image key
    let count := fun i => (Finset.univ.filter (fun ω => key ω = i)).card
    (∑ i ∈ keys, count i) = 384 ∧
      weightedMean keys count v = drawMean (fun ω => v (key ω)) := by
  let keys := Finset.univ.image key
  have hi (ω : Draw) (hω : ω ∈ Finset.univ) : key ω ∈ keys := Finset.mem_image_of_mem key hω
  constructor
  · simpa only [Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one, Finset.card_univ,
      card_draw] using Finset.sum_fiberwise_of_maps_to hi (fun _ => (1:ℕ))
  · unfold weightedMean drawMean
    rw [← Finset.sum_fiberwise_of_maps_to hi (fun ω => logFloor (v (key ω)))]
    refine congrArg (fun x : ℝ => Real.exp (x / 384)) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]

/-- For two or three extra vertices take the maximum over every tau and all 384
draws. Redundant tau coordinates repeat identical choices. Smaller branches
use their neutral pattern directly, with no logarithm floor. -/
def profileValue (m : Fin 4) (v : Pattern → ℝ) : ℝ :=
  if m.val < 2 then v (geometry m (fun _ => 0) (1, fun _ => false))
  else Finset.univ.sup' Finset.univ_nonempty fun τ : Axis → Fin 3 =>
    drawMean (fun ω => v (geometry m τ ω))

theorem profileValue_le (m : Fin 4) (v : Pattern → ℝ)
    (hv : ∀ P, P.m = m → v P ≤ 1/25) : profileValue m v ≤ 1/25 := by
  unfold profileValue
  split
  · exact hv _ rfl
  · exact Finset.sup'_le _ _ fun τ _ => draw_le fun ω => hv _ rfl

theorem profile_ratio (m j : Fin 4) (v : Pattern → ℝ)
    (hv : ∀ P, P.m = m → v P ≤ 1/25) :
    profileValue m v / dst (din m j) ≤ 16/25 :=
  ratio_le (profileValue_le m v hv) (six_le_din _ _)

end

end R35.Cross
