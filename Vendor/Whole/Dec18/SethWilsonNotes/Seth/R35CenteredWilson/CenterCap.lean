import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterLoss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLag

set_option autoImplicit false
set_option maxHeartbeats 210000

open Filter R35.Cut
open scoped Topology

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]

def arcCap (β : ℝ) (s t : ZMod L) : ℝ :=
  Real.tanh (2 * |β| * ((6 * L ^ 3 : ℕ) : ℝ)) ^ lag s t

theorem lag_pos {s t : ZMod L} (hne : s ≠ t) : 0 < lag s t := by
  have ht := ZMod.val_lt (t-s)
  have hn := (ZMod.val_eq_zero (t-s)).not.mpr (sub_ne_zero.mpr hne.symm)
  unfold lag
  omega

private theorem tanh_ge {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem arcCap_nonneg (β : ℝ) (s t : ZMod L) : 0 ≤ arcCap β s t :=
  pow_nonneg (tanh_ge (by positivity)) _

theorem arcCap_le (β : ℝ) (s t : ZMod L) : arcCap β s t ≤ 1 :=
  pow_le_one₀ (tanh_ge (by positivity)) (Real.tanh_lt_one _).le

theorem arcCap_lt (β : ℝ) {s t : ZMod L} (hne : s ≠ t) : arcCap β s t < 1 :=
  pow_lt_one₀ (tanh_ge (by positivity)) (Real.tanh_lt_one _) (lag_pos hne).ne'

theorem arcCap_zero {s t : ZMod L} (hne : s ≠ t) : arcCap 0 s t = 0 := by
  simp [arcCap, zero_pow (lag_pos hne).ne']

theorem arcCap_self (β : ℝ) (s : ZMod L) : arcCap β s s = 1 := by
  simp [arcCap, lag]

/-- Both arcs consume time. Even the longest possible lag cannot offset
the growth in the number of faces of each separating boundary. -/
theorem arcCap_deficit (β : ℝ) (s t : ZMod L) :
    (1 - arcCap β s t) * (24 * (|β| * (L : ℝ)^2)) ≤ 1 := by
  let x := 2 * |β| * ((6 * L ^ 3 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : (2:ℝ) * lag s t ≤ L := by
    exact_mod_cast (show 2 * lag s t ≤ L by unfold lag; omega)
  have hb := tanh_loss x hx (lag s t)
  apply (mul_le_mul_of_nonneg_right (hb.1.trans hb.2) (by positivity :
    0 ≤ 24 * (|β| * (L : ℝ)^2))).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  calc
    _ = (2 * lag s t) * (12 * |β| * (L : ℝ)^2) := by ring
    _ ≤ L * (12 * |β| * (L : ℝ)^2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = x := by unfold x; push_cast; ring
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem arc_cap_limit {N : ℕ → ℕ} [∀ k, NeZero (N k)]
    (b : ℕ → ℝ) (s t : ∀ k, ZMod (N k))
    (hg : Tendsto (fun k => |b k| * (N k : ℝ)^2) atTop atTop) :
    Tendsto (fun k => arcCap (b k) (s k) (t k)) atTop (𝓝 1) := by
  let g := fun k => 24 * (|b k| * (N k : ℝ)^2)
  have ht : Tendsto g atTop atTop := hg.const_mul_atTop (by norm_num)
  have hlo : Tendsto (fun k => 1 - (g k)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall (fun k => arcCap_le _ _ _))
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  change 1 - (g k)⁻¹ ≤ _
  rw [sub_le_comm, ← one_div, le_div_iff₀ hk]
  exact arcCap_deficit _ _ _

/-- At every fixed nonzero coupling, the worst-case upper tends to one for
any sequence of row pairs. This is a statement about the bound. -/
theorem fixed_cutoff_cap {N : ℕ → ℕ} [∀ k, NeZero (N k)] {β : ℝ} (hβ : β ≠ 0)
    (s t : ∀ k, ZMod (N k)) (hn : Tendsto N atTop atTop) :
    Tendsto (fun k => arcCap β (s k) (t k)) atTop (𝓝 1) := by
  apply arc_cap_limit (fun _ => β) s t
  have hh : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hh).const_mul_atTop (abs_pos.mpr hβ)

end R35.Spokes
