import Vendor.Whole.Dec28.HopfLink.Crossing
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Curves with corners: the linking number is whole

Tom, 2026-12-28: "Prove it for curves with sharp corners".

A curve with corners is a closed curve that is Lipschitz: it may have any number of corners, and every closed curve of finite length is one, run through at constant speed. It has a velocity at almost every time
(Rademacher), so Gauss's integral makes sense as it stands.

* `avg h γ t = (1/h) ∫_t^{t + h} γ`: the curve averaged over a short time. It is of class `C¹` (`avg_smooth`; one class better than `γ`), no faster than `γ` (`avg_lip`), within `L h` of it (`avg_close`), and its
  velocity tends to that of `γ` wherever there is one (`avg_deriv_limit`).
* **`link_avg`**: so Gauss's integral of the averaged curves tends to that of the curves.
* **`gauss_whole_corners`**: a limit of whole numbers is a whole number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology
open scoped NNReal

/-! ## 1. The average over a short time -/

/-- The curve averaged over the time `h`. -/
def avg (h : ℝ) (γ : ℝ → V3) (t : ℝ) : V3 := (1 / h) • ∫ r in t..t + h, γ r

theorem avg_deriv {γ : ℝ → V3} (hγ : Continuous γ) (h t : ℝ) : HasDerivAt (avg h γ) ((1 / h) • (γ (t + h) - γ t)) t := by
  have G : ∀ x, HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, γ r) (γ x) x := fun x => intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable _ _) (hγ.stronglyMeasurableAtFilter _ _) hγ.continuousAt
  have e : avg h γ = fun t => (1 / h) • ((∫ r in (0 : ℝ)..t + h, γ r) - ∫ r in (0 : ℝ)..t, γ r) := funext fun t => by
    rw [avg, intervalIntegral.integral_interval_sub_left (hγ.intervalIntegrable _ _) (hγ.intervalIntegrable _ _)]
  rw [e]
  exact (((G (t + h)).comp_add_const t h).sub (G t)).const_smul (1 / h)

theorem avg_smooth {γ : ℝ → V3} (hγ : Continuous γ) (h : ℝ) : ContDiff ℝ 1 (avg h γ) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (avg_deriv hγ h t).differentiableAt, ?_⟩
  rw [show deriv (avg h γ) = fun t => (1 / h) • (γ (t + h) - γ t) from funext fun t => (avg_deriv hγ h t).deriv]
  exact ((hγ.comp (continuous_id.add continuous_const)).sub hγ).const_smul (1 / h)

/-- One class better. -/
theorem avg_smooth₂ {γ : ℝ → V3} (hγ : ContDiff ℝ 1 γ) (h : ℝ) : ContDiff ℝ 2 (avg h γ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (avg_deriv hγ.continuous h t).differentiableAt, by simp, ?_⟩
  rw [show deriv (avg h γ) = fun t => (1 / h) • (γ (t + h) - γ t) from funext fun t => (avg_deriv hγ.continuous h t).deriv]
  exact ((hγ.comp (contDiff_id.add contDiff_const)).sub hγ).const_smul (1 / h)

theorem avg_periodic {γ : ℝ → V3} (hγ : ∀ t, γ (t + 2 * Real.pi) = γ t) (h t : ℝ) : avg h γ (t + 2 * Real.pi) = avg h γ t := by
  rw [avg, avg]
  congr 1
  rw [show t + 2 * Real.pi + h = (t + h) + 2 * Real.pi by ring, ← intervalIntegral.integral_comp_add_right]
  simp only [hγ]

theorem avg_lip {γ : ℝ → V3} {L : ℝ≥0} (hL : LipschitzWith L γ) {h : ℝ} (hh : 0 < h) : LipschitzWith L (avg h γ) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (avg_deriv hL.continuous h t).differentiableAt) fun t => ?_
  rw [(avg_deriv hL.continuous h t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := hL.norm_sub_le (t + h) t
  rw [add_sub_cancel_left, Real.norm_of_nonneg hh.le] at this
  calc 1 / h * ‖γ (t + h) - γ t‖ ≤ 1 / h * (L * h) := by gcongr
    _ = L := by field_simp

theorem avg_close {γ : ℝ → V3} {L : ℝ≥0} (hL : LipschitzWith L γ) {h : ℝ} (hh : 0 < h) (t : ℝ) : ‖avg h γ t - γ t‖ ≤ L * h := by
  have e : avg h γ t - γ t = (1 / h) • ∫ r in t..t + h, (γ r - γ t) := by
    rw [intervalIntegral.integral_sub (hL.continuous.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, add_sub_cancel_left, smul_sub, smul_smul, show 1 / h * h = 1 by field_simp, one_smul]; rfl
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h) (C := L * h) (f := fun r => γ r - γ t) fun r hr => by
    rw [uIoc_of_le (by linarith)] at hr
    refine (hL.norm_sub_le r t).trans ?_
    rw [Real.norm_of_nonneg (by linarith [hr.1])]
    gcongr; linarith [hr.2]
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [add_sub_cancel_left, abs_of_pos hh] at b
  calc 1 / h * ‖∫ r in t..t + h, (γ r - γ t)‖ ≤ 1 / h * (L * h * h) := by gcongr
    _ = L * h := by field_simp

theorem avg_limit {γ : ℝ → V3} {L : ℝ≥0} (hL : LipschitzWith L γ) (t : ℝ) : Tendsto (fun h => avg h γ t) (𝓝[>] 0) (𝓝 (γ t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun h : ℝ => (L : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => (L : ℝ) * h) (𝓝 0) (𝓝 (L * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with h hh using avg_close hL hh t

theorem avg_deriv_limit {γ : ℝ → V3} (hγ : Continuous γ) {t : ℝ} (ht : DifferentiableAt ℝ γ t) : Tendsto (fun h => deriv (avg h γ) t) (𝓝[>] 0) (𝓝 (deriv γ t)) := by
  have s := (hasDerivAt_iff_tendsto_slope_zero.1 ht.hasDerivAt).mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => (ne_of_gt hx : x ≠ 0)) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
  refine s.congr fun h => ?_
  rw [(avg_deriv hγ h t).deriv, one_div]

/-! ## 2. Curves with corners -/

/-- Two closed curves that do not touch, with corners. -/
structure LPair (γ δ : ℝ → V3) : Prop where
  lip₁ : ∃ L : ℝ≥0, LipschitzWith L γ
  lip₂ : ∃ L : ℝ≥0, LipschitzWith L δ
  closed₁ : ∀ t, γ (t + 2 * Real.pi) = γ t
  closed₂ : ∀ t, δ (t + 2 * Real.pi) = δ t
  apart : ∀ t u, γ t ≠ δ u

theorem back {γ : ℝ → V3} (h : ∀ t, γ (t + 2 * Real.pi) = γ t) (t : ℝ) : ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), γ t = γ s := by
  obtain ⟨s, hs, e⟩ := (show Function.Periodic γ (2 * Real.pi) from h).exists_mem_Ico₀ Real.two_pi_pos t
  exact ⟨s, ⟨hs.1, hs.2.le⟩, e⟩

/-- They keep a distance. -/
theorem distance {γ δ : ℝ → V3} (h₁ : Continuous γ) (h₂ : Continuous δ) (c₁ : ∀ t, γ (t + 2 * Real.pi) = γ t) (c₂ : ∀ t, δ (t + 2 * Real.pi) = δ t) (a : ∀ t u, γ t ≠ δ u) :
    ∃ ε > 0, ∀ t u, ε ≤ ‖γ t - δ u‖ := by
  have c : Continuous fun p : ℝ × ℝ => ‖γ p.1 - δ p.2‖ := ((h₁.comp continuous_fst).sub (h₂.comp continuous_snd)).norm
  obtain ⟨p, -, hp⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ c.continuousOn
  refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (a p.1 p.2)), fun t u => ?_⟩
  obtain ⟨s, hs, e⟩ := back c₁ t
  obtain ⟨v, hv, e'⟩ := back c₂ u
  rw [e, e']
  exact isMinOn_iff.1 hp (s, v) ⟨hs, hv⟩

/-- Gauss's element is bounded by the speeds over the square of the distance. -/
theorem W_bound {r v w : V3} {A B ε : ℝ} (hε : 0 < ε) (hr : ε ≤ ‖r‖) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ B) : |W r v w| ≤ 6 * A * B / ε ^ 2 := by
  have h0 : 0 < ‖r‖ := lt_of_lt_of_le hε hr
  have hA := (norm_nonneg v).trans hv
  have hB := (norm_nonneg w).trans hw
  have hl : ‖r‖ ≤ len r := norm_le_len r
  have hl0 : 0 < len r := lt_of_lt_of_le h0 hl
  rw [W, abs_div, abs_of_pos (show 0 < √(nsq r) ^ 3 from pow_pos hl0 3)]
  change _ / len r ^ 3 ≤ _
  calc |det3 r v w| / len r ^ 3 ≤ 6 * (‖r‖ * A * B) / ‖r‖ ^ 3 := by
        gcongr
        exact (det3_le r v w).trans (by gcongr)
    _ = 6 * A * B / ‖r‖ ^ 2 := by field_simp
    _ ≤ 6 * A * B / ε ^ 2 := by gcongr

theorem W_tendsto {ι : Type*} {l : Filter ι} {r v w : ι → V3} {r₀ v₀ w₀ : V3} (hr : Tendsto r l (𝓝 r₀)) (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀)) (h : r₀ ≠ 0) :
    Tendsto (fun i => W (r i) (v i) (w i)) l (𝓝 (W r₀ v₀ w₀)) :=
  (Crossing.W_contAt (A := V3 × V3 × V3) (p := (r₀, v₀, w₀)) continuous_fst.continuousAt (continuous_fst.comp continuous_snd).continuousAt (continuous_snd.comp continuous_snd).continuousAt h).tendsto.comp
    (hr.prodMk_nhds (hv.prodMk_nhds hw))

namespace LPair

variable {γ δ : ℝ → V3} (P : LPair γ δ)
include P

theorem dist : ∃ ε > 0, ∀ t u, ε ≤ ‖γ t - δ u‖ := by
  obtain ⟨_, h₁⟩ := P.lip₁
  obtain ⟨_, h₂⟩ := P.lip₂
  exact distance h₁.continuous h₂.continuous P.closed₁ P.closed₂ P.apart

/-- For a short time the averaged curves do not touch either. -/
theorem avg_apart {ε : ℝ} (hε : 0 < ε) (h : ∀ t u, ε ≤ ‖γ t - δ u‖) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t u, ε / 2 ≤ ‖avg h γ t - avg h δ u‖ := by
  obtain ⟨L, h₁⟩ := P.lip₁
  obtain ⟨M, h₂⟩ := P.lip₂
  have hc : (0 : ℝ) < L + M + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (2 * (L + M + 1)) by positivity)] with η hη t u
  have a := avg_close h₁ hη.1 t
  have b := avg_close h₂ hη.1 u
  have e : γ t - δ u = (avg η γ t - avg η δ u) - (avg η γ t - γ t) + (avg η δ u - δ u) := by abel
  have k := h t u
  rw [e] at k
  have k2 := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le (avg η γ t - avg η δ u) (avg η γ t - γ t)) ‖avg η δ u - δ u‖)
  have s : (L + M + 1) * η < ε / 2 := by have := hη.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have : (L : ℝ) * η + M * η ≤ (L + M + 1) * η := by nlinarith [hη.1]
  linarith

theorem avg_pair {h : ℝ} {ε : ℝ} (hε : 0 < ε) (ha : ∀ t u, ε ≤ ‖avg h γ t - avg h δ u‖) : Pair (avg h γ) (avg h δ) := by
  obtain ⟨_, h₁⟩ := P.lip₁
  obtain ⟨_, h₂⟩ := P.lip₂
  exact ⟨avg_smooth h₁.continuous h, avg_smooth h₂.continuous h, avg_periodic P.closed₁ h, avg_periodic P.closed₂ h, fun t u e => by
    have := ha t u
    rw [e, sub_self, norm_zero] at this; linarith⟩

/-- **Gauss's integral of the averaged curves tends to that of the curves.** -/
theorem link_avg : Tendsto (fun h => gaussLink (avg h γ) (avg h δ)) (𝓝[>] 0) (𝓝 (gaussLink γ δ)) := by
  obtain ⟨L, h₁⟩ := P.lip₁
  obtain ⟨M, h₂⟩ := P.lip₂
  obtain ⟨ε, hε, hd⟩ := P.dist
  have ev := P.avg_apart hε hd
  have pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have bd : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t u, ‖W (avg h γ t - avg h δ u) (deriv (avg h γ) t) (deriv (avg h δ) u)‖ ≤ 6 * L * M / (ε / 2) ^ 2 := by
    filter_upwards [ev, pos] with h ha hh t u
    rw [Real.norm_eq_abs]
    exact W_bound (by positivity) (ha t u) (norm_deriv_le_of_lipschitz (avg_lip h₁ hh)) (norm_deriv_le_of_lipschitz (avg_lip h₂ hh))
  have d₁ : ∀ᵐ t : ℝ, DifferentiableAt ℝ γ t := h₁.ae_differentiableAt
  have d₂ : ∀ᵐ u : ℝ, DifferentiableAt ℝ δ u := h₂.ae_differentiableAt
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * L * M / (ε / 2) ^ 2 * |2 * Real.pi - 0|) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [ev] with h ha
    have p := P.avg_pair (by positivity) ha
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t u => W (avg h γ t - avg h δ u) (deriv (avg h γ) t) (deriv (avg h δ) u)) p.element_cont 0 (2 * Real.pi)).aestronglyMeasurable
  · filter_upwards [bd] with h hb
    exact Eventually.of_forall fun t _ => intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb t u
  · filter_upwards [d₁] with t ht _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * L * M / (ε / 2) ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [ev] with h ha
      have p := P.avg_pair (by positivity) ha
      exact (p.element_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [bd] with h hb
      exact Eventually.of_forall fun u _ => hb t u
    · filter_upwards [d₂] with u hu _
      exact W_tendsto ((avg_limit h₁ t).sub (avg_limit h₂ u)) (avg_deriv_limit h₁.continuous ht) (avg_deriv_limit h₂.continuous hu) (sub_ne_zero.2 (P.apart t u))

/-- **Gauss's integral is a whole number for curves with corners.** -/
theorem gauss_whole_corners : ∃ k : ℤ, gaussLink γ δ = k := by
  obtain ⟨ε, hε, hd⟩ := P.dist
  have cl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have m : gaussLink γ δ ∈ range ((↑) : ℤ → ℝ) := cl.mem_of_tendsto P.link_avg (by
    filter_upwards [P.avg_apart hε hd] with h ha
    obtain ⟨k, hk⟩ := gauss_whole (P.avg_pair (by positivity) ha)
    exact ⟨k, hk.symm⟩)
  obtain ⟨k, hk⟩ := m
  exact ⟨k, hk.symm⟩

/-- And for a short time the averaged curves have the same one. -/
theorem link_avg_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), gaussLink (avg h γ) (avg h δ) = gaussLink γ δ := by
  obtain ⟨ε, hε, hd⟩ := P.dist
  obtain ⟨k, hk⟩ := P.gauss_whole_corners
  have near := P.link_avg.eventually (Metric.ball_mem_nhds (gaussLink γ δ) one_pos)
  filter_upwards [P.avg_apart hε hd, near] with h ha hn
  obtain ⟨j, hj⟩ := gauss_whole (P.avg_pair (by positivity) ha)
  rw [Real.dist_eq, hj, hk] at hn
  have : |j - k| < 1 := by exact_mod_cast hn
  have := Int.abs_lt_one_iff.1 this
  rw [hj, hk, sub_eq_zero.1 this]

end LPair

end RH.HopfLink
