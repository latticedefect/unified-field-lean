import Vendor.Whole.Dec31.CurvatureGap.OneLink
import Vendor.Whole.Dec31.CurvatureGap.Slab

/-!
# The gap of `SU(N)` for `β < N²/40`, with no hypothesis

* **`smallBox_curvature`**, **`uniformGap_curvature`**: the one-box inequality and the gap in every large box, every `N ≥ 1`, `0 ≤ β < N²/40`.
* **`shenZhuZhuEnds`**: the forgetting of a slab's first slice, which the tree had named after Shen, Zhu and Zhu
  (`RH.FiveProved.ShenZhuZhuEnds`, `β < N²/48`), proved.
* **`gap_every_coupling`**: at every fixed `β`, every `SU(N)` with `N² > 40 β` has the gap.
* **`gap_ranges`**: SU(2) to `11/25` (`RH.PatchWide`), SU(3) to `9/40`, SU(N ≥ 4) to `N²/40`.

**Whose is what.** That the Ricci curvature `N/2` of `SU(N)` beats the action at strong coupling is Shen, Zhu and Zhu's idea (arXiv:2204.12737):
the mass gap, Poincaré's and the logarithmic Sobolev inequality and the infinite volume limit for `|β| < N²/48` in this normalisation. Their
theorem is not proved here, nor is `RH.FiveProved.ShenZhuZhu`. The number `40` in place of `48` is for the gap of the transfer operator and comes from
the time links rotated away (14 neighbours in place of 18); their criterion gives the same number there.

**What it does not say.** `β = 2N/g²`, so `40 β < N²` is `g² N > 80`: strong 't Hooft coupling. At a fixed `N` nothing is said at weak coupling
(SU(3) stops at `0.225`; lattice QCD works near `6`), and there is no continuum limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 RH.SpectralWeight RH.HurwitzGauge RH.TransferOperator RH.YMLight Filter Topology

variable {N : ℕ}

theorem range_facts (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) :
    6 * (β / N) < N / 2 ∧ 14 * (β / N / (N / 2 - 6 * (β / N))) < 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : β / N < N / 40 := by
    rw [div_lt_iff₀ hN0]; linarith [show (N : ℝ) / 40 * N = (N : ℝ) ^ 2 / 40 by ring]
  have h3 : 0 ≤ β / N := by positivity
  have h4 : 0 < (N : ℝ) / 2 - 6 * (β / N) := by linarith
  refine ⟨by linarith, ?_⟩
  rw [← mul_div_assoc, div_lt_one h4]
  linarith

/-- **The one-box inequality for `SU(N)` at `β < N²/40`.** -/
theorem smallBox_curvature (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) : RH.OneBox.SmallBox N β :=
  smallBox_of_lipInfl hβ (lipInfl_wilson (by omega) hβ (range_facts hN hβ h1).1) (range_facts hN hβ h1).2

/-- **The gap of `SU(N)` in every large box at `β < N²/40`**, one rate for all of them. -/
theorem uniformGap_curvature (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) : UniformGap N β :=
  RH.OneBox.uniformGap_of_smallBox hβ (smallBox_curvature hN hβ h1)

/-- **At every fixed `β` the gap holds for every large enough number of colours**: `N² > 40 β`, that is `g² N > 80`. -/
theorem gap_every_coupling {β : ℝ} (hβ : 0 ≤ β) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → RH.OneBox.SmallBox N β ∧ UniformGap N β := by
  obtain ⟨n, hn⟩ := exists_nat_gt (40 * β)
  refine ⟨n + 1, fun N hN => ?_⟩
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : β < (N : ℝ) ^ 2 / 40 := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  exact ⟨smallBox_curvature (by omega) hβ h2, uniformGap_curvature (by omega) hβ h2⟩

/-- **The ranges in four dimensions**, no hypothesis. -/
theorem gap_ranges :
    (∀ β : ℝ, 0 ≤ β → β ≤ 11 / 25 → RH.OneBox.SmallBox 2 β ∧ UniformGap 2 β) ∧
      (∀ β : ℝ, 0 ≤ β → β < 9 / 40 → RH.OneBox.SmallBox 3 β ∧ UniformGap 3 β) ∧
      ∀ N : ℕ, 4 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 40 → RH.OneBox.SmallBox N β ∧ UniformGap N β :=
  ⟨fun _ h0 h1 => ⟨RH.PatchWide.smallBox_wide h0 h1, RH.PatchWide.uniformGap_wide h0 h1⟩,
    fun _ h0 h1 => ⟨smallBox_curvature (by norm_num) h0 (by norm_num; linarith),
      uniformGap_curvature (by norm_num) h0 (by norm_num; linarith)⟩,
    fun _ hN _ h0 h1 => ⟨smallBox_curvature (by omega) h0 h1, uniformGap_curvature (by omega) h0 h1⟩⟩

/-- For the gap of the transfer operator it goes past the published range and past the tree's: `N²/48 < N²/40`, `3/20 < 9/40`, `1/6 < N²/40` for `N ≥ 4`; for `SU(2)`, `1/10 < 11/25`. -/
theorem range_compare :
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ 2 / 48 < (N : ℝ) ^ 2 / 40) ∧ (3 : ℝ) / 20 < 9 / 40 ∧
      (∀ N : ℕ, 4 ≤ N → (1 : ℝ) / 6 < (N : ℝ) ^ 2 / 40) ∧ (2 : ℝ) ^ 2 / 40 < 11 / 25 := by
  refine ⟨fun N hN => ?_, by norm_num, fun N hN => ?_, by norm_num⟩
  · have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [sq_nonneg (N : ℝ)]
  · have h : (4 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

/-- Room for a rate: `14 τ < 1` leaves an `s > 1`. -/
theorem exists_rate {τ : ℝ} (h14 : 14 * τ < 1) : ∃ s : ℝ, 1 < s ∧ τ * (s + s⁻¹ + 12) < 1 := by
  have hc : ContinuousAt (fun s : ℝ => τ * (s + s⁻¹ + 12)) 1 :=
    continuousAt_const.mul ((continuousAt_id.add (continuousAt_inv₀ one_ne_zero)).add continuousAt_const)
  have h1 : (fun s : ℝ => τ * (s + s⁻¹ + 12)) 1 < 1 := by norm_num; linarith
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds h1))
  refine ⟨1 + e / 2, by linarith, h2 ?_⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

/-- A polynomial times `s^{−n}` is under a constant times an exponential. -/
theorem exists_exp_bound {s : ℝ} (hs : 1 < s) (K : ℝ) (hK : 0 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → K * ((n : ℝ) + 2) / s ^ (n + 1) ≤ C * Real.exp (-(c * n)) := by
  have hl : 0 < Real.log s := Real.log_pos hs
  have hs0 : 0 < s := by linarith
  refine ⟨Real.log s / 2, K * (2 + 2 / Real.log s), by positivity, by positivity, fun n _ => ?_⟩
  have e1 : s ^ (n + 1) = Real.exp (Real.log s * (n + 1)) := by
    rw [mul_comm, ← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log hs0]
  have h1 : (n : ℝ) + 2 ≤ (2 + 2 / Real.log s) * Real.exp (Real.log s / 2 * n) := by
    have h2 := Real.add_one_le_exp (Real.log s / 2 * n)
    have h3 : 2 / Real.log s * (Real.log s / 2 * n + 1) = n + 2 / Real.log s := by field_simp
    have h4 : 0 ≤ Real.log s / 2 * n := by positivity
    have h5 : 0 ≤ 2 / Real.log s := by positivity
    nlinarith
  have h6 : Real.exp (Real.log s * (n + 1)) ≥ Real.exp (Real.log s * n) := Real.exp_le_exp.2 (by nlinarith)
  rw [e1, div_le_iff₀ (Real.exp_pos _)]
  have h7 : Real.exp (Real.log s / 2 * n) = Real.exp (-(Real.log s / 2 * n)) * Real.exp (Real.log s * n) := by
    rw [← Real.exp_add]; congr 1; ring
  calc K * ((n : ℝ) + 2) ≤ K * ((2 + 2 / Real.log s) * Real.exp (Real.log s / 2 * n)) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * (2 + 2 / Real.log s) * Real.exp (-(Real.log s / 2 * n)) * Real.exp (Real.log s * n) := by rw [h7]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **What the tree had named after Shen, Zhu and Zhu is a theorem**: the first slice of a slab with both ends held is forgotten at an
exponential rate, for every `N ≥ 2` and `β < N²/48`; here for `β < N²/40`. -/
theorem forget_curvature (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      EndForget (wilson N hβ) (2 * (n + 1)) (n + 1) (C * ((2 * (n + 1) : ℕ) : ℝ) ^ 3 * Real.exp (-(c * n))) := by
  obtain ⟨h6, h14⟩ := range_facts hN hβ h1
  have hτ := lipInfl_wilson (by omega : N ≠ 0) hβ h6
  obtain ⟨s, hs, hα⟩ := exists_rate h14
  have hs0 : 0 < s := by linarith
  have hosc := oscInfl_wilson N hβ
  obtain ⟨c, C, hc, hC, hle⟩ := exists_exp_bound hs (4 * Real.sqrt N * (β / N * Real.sqrt N) * (s + s⁻¹ + 12) * s * 3)
    (by have := hosc.1; positivity)
  refine ⟨c, C, hc, hC, fun n hn => ?_⟩
  have h2 := endForget_of_lip (L := 2 * (n + 1)) (n := n + 1) (wilson N hβ) hτ hosc (by omega) (by omega) hs.le hα
  have h3 := hle n hn
  have hD : 4 * Real.sqrt N * (β / N * Real.sqrt N) * (s + s⁻¹ + 12) * s * ((((n + 1 : ℕ) : ℝ) + 1) * nLinks (2 * (n + 1))) / s ^ (n + 1) ≤
      C * ((2 * (n + 1) : ℕ) : ℝ) ^ 3 * Real.exp (-(c * n)) := by
    rw [nLinks_double]
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ 3)
    push_cast
    calc _ = 4 * Real.sqrt N * (β / N * Real.sqrt N) * (s + s⁻¹ + 12) * s * 3 * ((n : ℝ) + 2) / s ^ (n + 1) * (2 * ((n : ℝ) + 1)) ^ 3 := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  intro V U U' φ hφ Λ ℓ hℓ hdepth hin hout
  exact (h2 V U U' φ hφ Λ ℓ hℓ hdepth hin hout).trans (mul_le_mul_of_nonneg_right hD (by positivity))

theorem shenZhuZhuEnds : RH.FiveProved.ShenZhuZhuEnds := fun N hN β hβ h1 =>
  forget_curvature (by omega) hβ (h1.trans (range_compare.1 N (by omega)))

end RH.CurvatureGap

#print axioms RH.CurvatureGap.lipInfl_wilson
#print axioms RH.CurvatureGap.mean_sub_le
#print axioms RH.CurvatureGap.smallBox_curvature
#print axioms RH.CurvatureGap.uniformGap_curvature
#print axioms RH.CurvatureGap.gap_every_coupling
#print axioms RH.CurvatureGap.gap_ranges
#print axioms RH.CurvatureGap.forget_curvature
#print axioms RH.CurvatureGap.shenZhuZhuEnds

end
