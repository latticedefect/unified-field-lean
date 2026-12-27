import Vendor.Whole.Dec27.ClosedLine.Tension
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# The running of the tension: one hole for each scale

Tom, 2026-12-27, on the difference between the orbit's own tension and the physical one: "should be the running of the strong force".

`tension 1 (b/2)` is the tension of the planar theory at the coupling `b`: every orbit of `RH.PrimeOrbits` at the coupling `b` has it (`orbit_sweeps`). A tension `s` measured in the full theory, in units of the lattice, is that of one planar theory. This is the definition of `b` in ym_gap's `scratch_projection`, where it was measured.

* **`exists_eff`**, `eff`: for every `s > 0` there is exactly one such coupling `eff s`; `eff_anti`: it goes up as `s` goes down.
* **`eff_weak`**: `s · eff s → 3/2` as `s → 0`.
* **`eff_runs`**: if the tension falls like `K e^{-cβ}`, as asymptotic freedom has it, the coupling of the planar theory grows like `(3/2K) e^{cβ}`. What it runs in is the whole difference between the tension of the orbit alone, which falls like `3/(2β)`, and the physical one.
* `eff_hole`: at the tension `log((q + 1)/(2√q))` it is the bridge coupling of `q`. So a scale is a hole, and the running of the tension is a running of `q` towards 1.
* **`below_two`**: a tension below `log(3/(2√2)) = 0.0589` belongs to no `q ≥ 2`: past that scale the hole is that of no prime.

**What is not here.** That the full theory has a tension at weak coupling, or that it falls like this. The first is ym_gap's `VortexArea`, open; the second is the hypothesis of `eff_runs`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedLine

open Real Filter Topology RH.WilsonLoops RH.ClassGaugeBridge RH.WilsonBessel

/-- **One planar theory for each tension.** -/
theorem exists_eff {s : ℝ} (hs : 0 < s) : ∃ b, 0 < b ∧ tension 1 (b / 2) = s := by
  have h0 := exp_pos (-s)
  obtain ⟨β, hβ, h⟩ := exists_r1_eq h0.le (by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith))
  have hβ' : 0 < β := by
    rcases hβ.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, r1_zero] at h; exact absurd h.symm h0.ne'
  refine ⟨2 * β, by positivity, ?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  show -log (r1 β) = s
  rw [h, log_exp, neg_neg]

theorem tension_anti {b b' : ℝ} (hb : 0 < b) (h : b < b') : tension 1 (b' / 2) < tension 1 (b / 2) := by
  have h1 := r1_strictMono (show b / 2 < b' / 2 by linarith)
  exact neg_lt_neg (log_lt_log (r1_pos (half_pos hb)) h1)

/-- The coupling of the planar theory with the tension `s`. -/
def eff (s : ℝ) : ℝ := if h : 0 < s then Classical.choose (exists_eff h) else 0

theorem eff_pos {s : ℝ} (hs : 0 < s) : 0 < eff s := by unfold eff; rw [dif_pos hs]; exact (Classical.choose_spec (exists_eff hs)).1

theorem tension_eff {s : ℝ} (hs : 0 < s) : tension 1 (eff s / 2) = s := by unfold eff; rw [dif_pos hs]; exact (Classical.choose_spec (exists_eff hs)).2

/-- It is the only one. -/
theorem eff_unique {s b : ℝ} (hb : 0 < b) (h : tension 1 (b / 2) = s) (hs : 0 < s) : eff s = b := by
  rcases lt_trichotomy (eff s) b with h1 | h1 | h1
  · have := tension_anti (eff_pos hs) h1; rw [tension_eff hs, h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := tension_anti hb h1; rw [tension_eff hs, h] at this; exact absurd this (lt_irrefl _)

/-- A smaller tension, a weaker coupling. -/
theorem eff_anti {s s' : ℝ} (hs : 0 < s) (h : s < s') : eff s' < eff s := by
  by_contra hno
  rcases (not_lt.1 hno).lt_or_eq with h1 | h1
  · have := tension_anti (eff_pos hs) h1
    rw [tension_eff hs, tension_eff (hs.trans h)] at this; linarith
  · have h2 := tension_eff hs
    rw [h1, tension_eff (hs.trans h)] at h2; linarith

theorem tension_pos {b : ℝ} (hb : 0 < b) : 0 < tension 1 (b / 2) := neg_pos.2 (log_neg (r1_pos (half_pos hb)) (r1_lt_one _))

theorem tendsto_eff : Tendsto eff (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hB : 0 < max B 1 := lt_max_of_lt_right one_pos
  filter_upwards [Ioo_mem_nhdsGT (tension_pos hB)] with s hs
  have h := eff_anti hs.1 hs.2
  rw [eff_unique hB rfl (tension_pos hB)] at h
  exact (le_max_left _ _).trans h.le

/-- **At small tension the coupling is `3/(2s)`.** -/
theorem eff_weak : Tendsto (fun s => s * eff s) (𝓝[>] 0) (𝓝 (3 / 2)) := by
  have h := (RH.HeckeCoupling.tendsto_tension 1).comp tendsto_eff
  rw [show ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2) / 2 = 3 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp]
  rw [tension_eff hs, mul_comm]

/-- **The running**: a tension falling like `K e^{-cβ}` is a coupling growing like `(3/2K) e^{cβ}`. -/
theorem eff_runs {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {s : ℝ → ℝ} (hs : ∀ᶠ β in atTop, 0 < s β) (h : Tendsto (fun β => s β * exp (c * β)) atTop (𝓝 K)) :
    Tendsto (fun β => eff (s β) * exp (-(c * β))) atTop (𝓝 (3 / (2 * K))) := by
  have he : Tendsto (fun β : ℝ => exp (-(c * β))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hs⟩
    have h1 := h.mul he
    rw [mul_zero] at h1
    refine h1.congr fun β => ?_
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h2 := (eff_weak.comp h0).div h hK.ne'
  rw [show (3 : ℝ) / 2 / K = 3 / (2 * K) by rw [div_div]] at h2
  refine h2.congr' ?_
  filter_upwards [hs] with β hβ
  simp only [Function.comp, Pi.div_apply]
  rw [exp_neg]
  have := (exp_pos (c * β)).ne'
  field_simp

/-- **A scale is a hole**: the tension `log((q + 1)/(2√q))` is that of the bridge coupling of `q`. -/
theorem eff_hole {q : ℝ} (hq : 1 < q) : eff (log ((q + 1) / (2 * √q))) = 2 * couplingStar q := by
  have hb := two_couplingStar_pos hq
  have h : tension 1 (2 * couplingStar q / 2) = log ((q + 1) / (2 * √q)) := by rw [mul_div_cancel_left₀ _ two_ne_zero, tension_one_couplingStar hq]
  exact eff_unique hb h (h ▸ tension_pos hb)

/-- **Below `log(3/(2√2))` there is no prime.** -/
theorem below_two {s q : ℝ} (hs : s < log (3 / (2 * √2))) (hq : 2 ≤ q) : s ≠ log ((q + 1) / (2 * √q)) := by
  have hq0 : 0 < q := by linarith
  have h1 := WickAngle.cos_wickAngle_le_of_two_le hq
  rw [WickAngle.cos_wickAngle hq0] at h1
  have hsq : 0 < √q := Real.sqrt_pos.2 hq0
  have h2 : 3 / (2 * √2) ≤ (q + 1) / (2 * √q) := by
    have := one_div_le_one_div_of_le (by positivity : 0 < 2 * √q / (q + 1)) h1
    rwa [one_div_div, one_div_div] at this
  exact (hs.trans_le (log_le_log (by positivity) h2)).ne

end RH.ClosedLine

end
