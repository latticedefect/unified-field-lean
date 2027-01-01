import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Level-free: the roots of `Σ w_p/(β − p) = 1` interlace the poles

For a finite set `S` of real poles with positive weights `w`, the function `g(β) = Σ_{p ∈ S} w_p/(β − p) − 1` is strictly
decreasing between consecutive poles, runs from `+∞` just right of a pole to `−∞` just left of the next, and from `+∞` to
`−1` above the largest. So it has exactly one root between each pair of consecutive poles and exactly one above the largest
(`root_between`, `root_above`). This is the structural form of chapter 6's interlacing (item 171): with the poles
`{0} ∪ spec B₂(167)` and weights `122 + δ` at `0`, `1` at each eigenvalue, `g = 0` is the α equation.
-/

namespace RH.ThesisCh6.Interlace

open Filter Topology Set

variable (S : Finset ℝ) (w : ℝ → ℝ)

/-- `g(β) = Σ_{p ∈ S} w_p/(β − p) − 1`. -/
noncomputable def g (β : ℝ) : ℝ := ∑ p ∈ S, w p / (β - p) - 1

variable {S w}

/-- Between consecutive poles, `g` is strictly decreasing. -/
theorem g_strictAntiOn (hS : S.Nonempty) (hw : ∀ p ∈ S, 0 < w p) {a b : ℝ} (hab : ∀ p ∈ S, p ∉ Ioo a b) :
    StrictAntiOn (g S w) (Ioo a b) := by
  intro x hx y hy hxy
  unfold g
  have : ∑ p ∈ S, w p / (y - p) < ∑ p ∈ S, w p / (x - p) := by
    · refine Finset.sum_lt_sum_of_nonempty hS fun p hp => ?_
      have hpn := hab p hp
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hpn
      rcases hpn with h | h
      · -- p ≤ a < x < y
        have h1 : 0 < x - p := by linarith [hx.1]
        have h2 : 0 < y - p := by linarith [hy.1]
        exact div_lt_div_of_pos_left (hw p hp) h1 (by linarith)
      · -- x < y < b ≤ p
        have h1 : x - p < 0 := by linarith [hx.2]
        have h2 : y - p < 0 := by linarith [hy.2]
        have key : w p / (y - p) - w p / (x - p) = w p * (x - y) / ((y - p) * (x - p)) := by
          rw [div_sub_div _ _ (ne_of_lt h2) (ne_of_lt h1)]; congr 1; ring
        have : w p * (x - y) / ((y - p) * (x - p)) < 0 :=
          div_neg_of_neg_of_pos (by nlinarith [hw p hp]) (by nlinarith)
        linarith
  linarith

theorem g_continuousOn {a b : ℝ} (hab : ∀ p ∈ S, p ∉ Ioo a b) : ContinuousOn (g S w) (Ioo a b) := by
  unfold g
  refine ContinuousOn.sub (continuousOn_finset_sum _ fun p hp => ?_) continuousOn_const
  refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx h => ?_
  exact hab p hp (by rw [sub_eq_zero] at h; rw [← h]; exact hx)

/-- The terms other than the pole `a` stay bounded near `a`. -/
theorem rest_tendsto {a : ℝ} (ha : a ∈ S) :
    Tendsto (fun β => ∑ p ∈ S.erase a, w p / (β - p)) (𝓝 a) (𝓝 (∑ p ∈ S.erase a, w p / (a - p))) := by
  refine tendsto_finset_sum _ fun p hp => ?_
  have hpa : p ≠ a := Finset.ne_of_mem_erase hp
  exact ((tendsto_id.sub tendsto_const_nhds).inv₀ (sub_ne_zero.2 hpa.symm)).const_mul (w p) |>.congr
    (fun β => by simp [div_eq_mul_inv])

theorem g_split {a : ℝ} (ha : a ∈ S) (β : ℝ) :
    g S w β = w a / (β - a) + ∑ p ∈ S.erase a, w p / (β - p) - 1 := by
  unfold g; rw [← Finset.add_sum_erase S _ ha]

/-- Just right of a pole, `g → +∞`. -/
theorem g_right (hw : ∀ p ∈ S, 0 < w p) {a : ℝ} (ha : a ∈ S) : Tendsto (g S w) (𝓝[>] a) atTop := by
  have h1 : Tendsto (fun β => w a / (β - a)) (𝓝[>] a) atTop := by
    have : Tendsto (fun β => β - a) (𝓝[>] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_sub_right a).tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioi a))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with β hβ using sub_pos.2 (mem_Ioi.1 hβ)
    have h3 := (tendsto_inv_nhdsGT_zero.comp this).const_mul_atTop (hw a ha)
    exact h3.congr (fun β => by simp [div_eq_mul_inv])
  have h2 := (rest_tendsto (w := w) ha).mono_left (nhdsWithin_le_nhds (s := Ioi a))
  have := tendsto_atTop_add_const_right _ (-1 : ℝ) (h1.atTop_add h2)
  refine this.congr fun β => ?_
  rw [g_split ha]; ring

/-- Just left of a pole, `g → −∞`. -/
theorem g_left (hw : ∀ p ∈ S, 0 < w p) {b : ℝ} (hb : b ∈ S) : Tendsto (g S w) (𝓝[<] b) atBot := by
  have h1 : Tendsto (fun β => w b / (β - b)) (𝓝[<] b) atBot := by
    have : Tendsto (fun β => β - b) (𝓝[<] b) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_sub_right b).tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with β hβ using sub_neg.2 (mem_Iio.1 hβ)
    have h3 := (tendsto_inv_nhdsLT_zero.comp this).const_mul_atBot (hw b hb)
    exact h3.congr (fun β => by simp [div_eq_mul_inv])
  have h2 := (rest_tendsto (w := w) hb).mono_left (nhdsWithin_le_nhds (s := Iio b))
  have := tendsto_atBot_add_const_right _ (-1 : ℝ) (h1.atBot_add h2)
  refine this.congr fun β => ?_
  rw [g_split hb]; ring

/-- Far above every pole, `g → −1`. -/
theorem g_atTop : Tendsto (g S w) atTop (𝓝 (-1)) := by
  unfold g
  have : Tendsto (fun β => ∑ p ∈ S, w p / (β - p)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ p ∈ S, (0 : ℝ) by simp]
    refine tendsto_finset_sum _ fun p _ => ?_
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  simpa using this.sub_const 1

/-- **Exactly one root between consecutive poles.** -/
theorem root_between (hw : ∀ p ∈ S, 0 < w p) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab' : a < b)
    (hab : ∀ p ∈ S, p ∉ Ioo a b) : ∃! β, β ∈ Ioo a b ∧ g S w β = 0 := by
  have hR := g_right hw ha
  have hL := g_left hw hb
  obtain ⟨x, hgx, hx⟩ := ((hR.eventually (eventually_gt_atTop 0)).and
    (Ioo_mem_nhdsGT hab')).exists
  obtain ⟨y, hgy, hy⟩ := ((hL.eventually (eventually_lt_atBot 0)).and
    (Ioo_mem_nhdsLT (show max a x < b from max_lt hab' hx.2))).exists
  have hS : S.Nonempty := ⟨a, ha⟩
  · have hxy : x < y := lt_of_le_of_lt (le_max_right a x) hy.1
    have hsub : Icc x y ⊆ Ioo a b := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc' hxy.le ((g_continuousOn hab).mono hsub) ⟨hgy.le, hgx.le⟩
    refine ⟨β, ⟨hsub hβ, hβ0⟩, fun γ ⟨hγ, hγ0⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := g_strictAntiOn hS hw hab hγ (hsub hβ) h; linarith
    · have := g_strictAntiOn hS hw hab (hsub hβ) hγ h; linarith

/-- **Exactly one root above the largest pole.** -/
theorem root_above (hw : ∀ p ∈ S, 0 < w p) {m : ℝ} (hm : m ∈ S) (hmax : ∀ p ∈ S, p ≤ m) :
    ∃! β, m < β ∧ g S w β = 0 := by
  have hR := g_right hw hm
  have hT := g_atTop (S := S) (w := w)
  have hS : S.Nonempty := ⟨m, hm⟩
  obtain ⟨x, hgx, hx⟩ := ((hR.eventually (eventually_gt_atTop 0)).and self_mem_nhdsWithin).exists
  obtain ⟨y, hgy, hy⟩ := ((hT.eventually (gt_mem_nhds (show (-1 : ℝ) < -1 / 2 by norm_num))).and
    (eventually_gt_atTop x)).exists
  have hx' : m < x := hx
  have hpoles : ∀ p ∈ S, p ∉ Ioo m (y + 1) := fun p hp h => by linarith [hmax p hp, h.1]
  have hsub : Icc x y ⊆ Ioo m (y + 1) := fun z hz => ⟨lt_of_lt_of_le hx' hz.1, by linarith [hz.2]⟩
  obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc' hy.le ((g_continuousOn hpoles).mono hsub)
    ⟨by linarith, hgx.le⟩
  refine ⟨β, ⟨(hsub hβ).1, hβ0⟩, fun γ ⟨hγ, hγ0⟩ => ?_⟩
  have hpoles' : ∀ p ∈ S, p ∉ Ioo m (max β γ + 1) := fun p hp h => by linarith [hmax p hp, h.1]
  have hβ' : β ∈ Ioo m (max β γ + 1) := ⟨(hsub hβ).1, by linarith [le_max_left β γ]⟩
  have hγ' : γ ∈ Ioo m (max β γ + 1) := ⟨hγ, by linarith [le_max_right β γ]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := g_strictAntiOn hS hw hpoles' hγ' hβ' h; linarith
  · have := g_strictAntiOn hS hw hpoles' hβ' hγ' h; linarith

end RH.ThesisCh6.Interlace
