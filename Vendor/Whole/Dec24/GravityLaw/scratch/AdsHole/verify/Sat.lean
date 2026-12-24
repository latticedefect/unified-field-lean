import Vendor.Whole.Dec24.GravityLaw.AdsHole
open RH.GravityLaw RH.GravityLaw.AdsHole RH.HorizonHecke Filter
-- the hypotheses of hawkingPage_action are satisfiable, for every n and L, rp > 0
example (n : ℕ) {L rp G : ℝ} (hL : 0 < L) (h : 0 < rp) : ∃ T I : ℝ,
    IsTemperature (euclid n 1 (massOf n 1 L rp) L) 1 rp T ∧
    Tendsto (fun R => action (euclid n 1 (massOf n 1 L rp) L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G T⁻¹ rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n (massOf n 1 L rp) L T⁻¹ R) 0 R)
      atTop (nhds I) := by
  have h0 : lapse n 1 (massOf n 1 L rp) L rp = 0 := (lapse_eq_zero_iff h.ne').2 rfl
  exact ⟨_, _, (isTemperature_iff (contDiffAt_lapse 1 _ L h.ne') h0 (deriv_lapse_pos zero_le_one hL h h0) _).2 rfl,
    tendsto_action_sub hL h G _⟩
-- actionLimit is that limit at the horizon's period
example (n : ℕ) {L rp : ℝ} (G : ℝ) (hL : 0 < L) (h : 0 < rp) :
    Tendsto (fun R => action (euclid n 1 (massOf n 1 L rp) L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (period n L rp) rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n (massOf n 1 L rp) L (period n L rp) R) 0 R)
      atTop (nhds (actionLimit n L G rp)) := tendsto_action_sub hL h G _
-- a planar hole violates the bound 2√q ≤ 4πLT/n of ramanujan_le_temperature (n = 1, L = 1, r₊ = 1/10)
example : ∃ T : ℝ, IsTemperature (euclid 1 0 (massOf 1 0 1 (1/10)) 1) 0 (1/10) T ∧
    ¬ 2 * √(degree ((1 : ℕ) + 2)) ≤ 4 * Real.pi * 1 * T / (1 : ℕ) := by
  have h0 : lapse 1 0 (massOf 1 0 1 (1/10)) 1 (1/10) = 0 := (lapse_eq_zero_iff (by norm_num)).2 rfl
  have h1 := deriv_lapse_pos (n := 1) le_rfl one_pos (by norm_num : (0:ℝ) < 1/10) h0
  refine ⟨_, (isTemperature_iff (contDiffAt_lapse 0 _ 1 (by norm_num)) h0 h1 _).2 rfl, ?_⟩
  rw [deriv_lapse_horizon (by norm_num) h0, not_le]
  have hs : (1:ℝ) ≤ √(degree 3) := by
    rw [Real.one_le_sqrt]; norm_num [degree]
  have hpi := Real.pi_pos
  field_simp
  norm_num
  nlinarith
