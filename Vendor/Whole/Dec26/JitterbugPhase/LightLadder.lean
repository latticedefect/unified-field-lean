import Vendor.Whole.Dec26.JitterbugPhase.LightPlace
import Vendor.Whole.Dec26.JitterbugPhase.RungEdge
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# Light on the Grassmannian ladder: clear of matter up to `Gr(3, 6)`, covered from `Gr(3, 7)` on

Tom, 2026-12-26: "Push and chase", on matter's edge for `Gr(3, 7)` and `Gr(3, 8)`; earlier, "shouldn't we be building this up from teh grassmanian up the ladder".

**Corrected later the same day** (`SpaceIsGauge.lean`): on `Gr(3, 6)` the flips of the prime three do nothing to light's phase, so light keeps all of itself there at every `α`. `light_on_ladder`, `ladder_brackets` and `both_ladders` compare numbers of two different steps and put no limit on `α`. `six_is_three` and `above_no_prime` stand.

`RungEdge.lean` has matter's edge on each rung, `cos(π/h)` of the vacuum. `LightPlace.lean` has it in each dimension of the holes, `√(1 − 1/(d − 1)²)`. Light keeps `plaquette 1 (1/(4πα))` of its value from cell to cell.

* **`six_is_three`**: the edge of `Gr(3, 6)` is Ramanujan's bound at the prime three, exactly: the prime of the hole in the dimension `3`, whose Wick angle is `π/6` (`WickAngle.wickAngle_three`). The two ladders meet there.
* **`above_no_prime`**: the rungs above have no prime. Their edge is over Ramanujan's bound for every `q ≥ 2`.
* **`light_on_ladder`**: for every `1/α` from `52` to `187` light is clear of matter on `Gr(3, 6)` and covered on `Gr(3, 7)`, and so on `Gr(3, 8)` and above.
* **`ladder_brackets`**: the other way round, that has `1/α` between `51` and `188`. **`both_ladders`**: with the dimension `4` of the holes, between `113` and `188`.

**What it teaches.** Light's U(1) is the jitterbug's phase on `Gr(3, 6)` (`ring_is_light`), and that is the last rung on which light stands clear of matter. One more particle, and matter's edge has passed it. The same happens on the ladder of the holes one step after the last whole prime.

**Triviality check.** `six_is_three` is `cos 30° = √3/2` met twice, once from the diagram `D₄` and once from the prime three; both were in the tree. The brackets hold for every `1/α` in them and are no evidence for `137`; `188` is `E₆`'s own number and has nothing to do with light. That light's fall-off from cell to cell
may be set against a wave's on the vertices of one seed is a reading, as in `LightPlace.lean`.

What is not here: the value of `α`; a reason why light must be clear of matter on one rung and covered on the next.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real RH.RunningElectron RH.HorizonHecke

/-! ## The prime of a rung -/

/-- **`Gr(3, 6)` has the edge of the prime three**, the prime of the hole in the dimension `3`. -/
theorem six_is_three : cos (π / 6) = 2 * √(degree 3) / (degree 3 + 1) := by rw [degree_three, ← WickAngle.wickAngle_three, WickAngle.cos_wickAngle (by norm_num)]

/-- `2cos(π/12)` is between `1.93184` and `1.93186`. -/
theorem seven_bounds : 0.96592 < cos (π / 12) ∧ cos (π / 12) < 0.96593 := by
  have hp := pi_pos
  have hc : 0 < cos (π / 12) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := cos_twelve
  have r1 : (1.73205 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have r2 : √3 < (1.73206 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [mul_pow] at h
  constructor
  · by_contra hx
    have := pow_le_pow_left₀ hc.le (not_lt.1 hx) 2
    norm_num at this h; linarith
  · by_contra hx
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hx) 2
    norm_num at this h; linarith

/-- **And the rungs above have no prime**: their edge is above Ramanujan's bound for every `q ≥ 2`. -/
theorem above_no_prime {q : ℝ} (hq : 2 ≤ q) : 2 * √q / (q + 1) < cos (π / 12) ∧ 2 * √q / (q + 1) < cos (π / 30) := by
  have h : 2 * √q / (q + 1) < cos (π / 12) := (edge_le hq).trans_lt (lt_trans (by norm_num) seven_bounds.1)
  exact ⟨h, h.trans rungs_rise.2.2.1⟩

/-! ## Light on the ladder -/

/-- Just above `187/4π`. -/
theorem seven_low : plaquette 1 (1489/100) ≤ (4829113/5000000 : ℝ) := by
  have hx : (0 : ℝ) < 1489/100 := by norm_num
  have h12 : share 12 (1489/100) ≤ 1431731/2500000 := (share_start 12 hx).trans (by norm_num)
  have h11 : (57221/125000 : ℝ) ≤ share 11 (1489/100) := le_share 11 hx h12 (by norm_num) (by norm_num)
  have h10 : share 10 (1489/100) ≤ 5167239/10000000 := share_le 10 hx h11 (by norm_num) (by norm_num)
  have h9 : (1344153/2500000 : ℝ) ≤ share 9 (1489/100) := le_share 9 hx h10 (by norm_num) (by norm_num)
  have h8 : share 8 (1489/100) ≤ 1431413/2500000 := share_le 8 hx h9 (by norm_num) (by norm_num)
  have h7 : (6071233/10000000 : ℝ) ≤ share 7 (1489/100) := le_share 7 hx h8 (by norm_num) (by norm_num)
  have h6 : share 6 (1489/100) ≤ 100979/156250 := share_le 6 hx h7 (by norm_num) (by norm_num)
  have h5 : (6886219/10000000 : ℝ) ≤ share 5 (1489/100) := le_share 5 hx h6 (by norm_num) (by norm_num)
  have h4 : share 4 (1489/100) ≤ 7351787/10000000 := share_le 4 hx h5 (by norm_num) (by norm_num)
  have h3 : (3929421/5000000 : ℝ) ≤ share 3 (1489/100) := le_share 3 hx h4 (by norm_num) (by norm_num)
  have h2 : share 2 (1489/100) ≤ 8411567/10000000 := share_le 2 hx h3 (by norm_num) (by norm_num)
  have h1 : (4505343/5000000 : ℝ) ≤ share 1 (1489/100) := le_share 1 hx h2 (by norm_num) (by norm_num)
  have h0 : share 0 (1489/100) ≤ 4829113/5000000 := share_le 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- Just below `188/4π`. -/
theorem seven_high : (4829877/5000000 : ℝ) ≤ plaquette 1 (374/25) := by
  have hx : (0 : ℝ) < 374/25 := by norm_num
  have h13 : share 13 (374/25) ≤ 2671429/5000000 := (share_start 13 hx).trans (by norm_num)
  have h12 : (1100229/2500000 : ℝ) ≤ share 12 (374/25) := le_share 12 hx h13 (by norm_num) (by norm_num)
  have h11 : share 11 (374/25) ≤ 1222871/2500000 := share_le 11 hx h12 (by norm_num) (by norm_num)
  have h10 : (2551363/5000000 : ℝ) ≤ share 10 (374/25) := le_share 10 hx h11 (by norm_num) (by norm_num)
  have h9 : share 9 (374/25) ≤ 1353421/2500000 := share_le 9 hx h10 (by norm_num) (by norm_num)
  have h8 : (358253/625000 : ℝ) ≤ share 8 (374/25) := le_share 8 hx h9 (by norm_num) (by norm_num)
  have h7 : share 7 (374/25) ≤ 1521863/2500000 := share_le 7 hx h8 (by norm_num) (by norm_num)
  have h6 : (1618569/2500000 : ℝ) ≤ share 6 (374/25) := le_share 6 hx h7 (by norm_num) (by norm_num)
  have h5 : share 5 (374/25) ≤ 3449307/5000000 := share_le 5 hx h6 (by norm_num) (by norm_num)
  have h4 : (3681043/5000000 : ℝ) ≤ share 4 (374/25) := le_share 4 hx h5 (by norm_num) (by norm_num)
  have h3 : share 3 (374/25) ≤ 7868019/10000000 := share_le 3 hx h4 (by norm_num) (by norm_num)
  have h2 : (8418419/10000000 : ℝ) ≤ share 2 (374/25) := le_share 2 hx h3 (by norm_num) (by norm_num)
  have h1 : share 1 (374/25) ≤ 2253833/2500000 := share_le 1 hx h2 (by norm_num) (by norm_num)
  have h0 : (4829877/5000000 : ℝ) ≤ share 0 (374/25) := le_share 0 hx h1 (by norm_num) (by norm_num)
  exact h0

/-- **Light is clear of matter up to `Gr(3, 6)` and covered from `Gr(3, 7)` on**, for every `1/α` from `52` to `187`. -/
theorem light_on_ladder {α : ℝ} (hα : 0 < α) (h1 : 52 ≤ 1 / α) (h2 : 1 / α ≤ 187) :
    cos (π / 6) < plaquette 1 (1 / (4 * π * α)) ∧ plaquette 1 (1 / (4 * π * α)) < cos (π / 12) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have hp := pi_pos
  have hb : 0 < 1 / (4 * π * α) := by positivity
  have e : 1 / (4 * π * α) = 1 / α / (4 * π) := by field_simp
  constructor
  · have r2 : √3 < (1.7321 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
    have h7 : 413 / 100 ≤ 1 / (4 * π * α) := by rw [e, le_div_iff₀ (by positivity)]; linarith
    have h9 := plaquette_strictMono.monotoneOn (Set.mem_Ici.2 (show (0 : ℝ) ≤ 413 / 100 by norm_num)) (Set.mem_Ici.2 hb.le) h7
    rw [cos_pi_div_six]; linarith [three_high]
  · have h7 : 1 / (4 * π * α) ≤ 1489 / 100 := by rw [e, div_le_iff₀ (by positivity)]; linarith
    have h9 := plaquette_strictMono.monotoneOn (Set.mem_Ici.2 hb.le) (Set.mem_Ici.2 (show (0 : ℝ) ≤ 1489 / 100 by norm_num)) h7
    linarith [seven_low, seven_bounds.1]

/-- **The other way round**: light clear of matter on `Gr(3, 6)` and covered on `Gr(3, 7)` has `1/α` between `51` and `188`. -/
theorem ladder_brackets {α : ℝ} (hα : 0 < α) (h6 : cos (π / 6) < plaquette 1 (1 / (4 * π * α))) (h7 : plaquette 1 (1 / (4 * π * α)) < cos (π / 12)) : 51 < 1 / α ∧ 1 / α < 188 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have r1 : (1.7320 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  rw [cos_pi_div_six] at h6
  exact ⟨above hα rfl (by norm_num) (three_low.trans_lt (by linarith)) (by linarith), below hα rfl (x := 374 / 25) (by norm_num) (by linarith [seven_high, seven_bounds.2]) (by linarith)⟩

/-- **With the ladder of the holes**: clear of matter in the dimension `4`, and covered on `Gr(3, 7)`: `1/α` is between `113` and `188`. -/
theorem both_ladders {α : ℝ} (hα : 0 < α) (h4 : 2 * √(degree 4) / (degree 4 + 1) < plaquette 1 (1 / (4 * π * α))) (h7 : plaquette 1 (1 / (4 * π * α)) < cos (π / 12)) : 113 < 1 / α ∧ 1 / α < 188 := by
  have h6 : cos (π / 6) < plaquette 1 (1 / (4 * π * α)) := by
    refine lt_trans ?_ h4
    rw [six_is_three, edge_dim (by norm_num), edge_dim (by norm_num)]
    exact edge_rises (by norm_num) (by norm_num)
  refine ⟨?_, (ladder_brackets hα h6 h7).2⟩
  have p1 := pi_gt_d4
  have r1 : (1.4142 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  rw [degree_four] at h4
  exact above hα rfl (by norm_num) (two_low.trans_lt (lt_trans (by linarith) h4)) (by linarith)

end RH.JitterbugPhase
