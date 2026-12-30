import Vendor.Whole.Dec29.FractalFabric.ClogLimit

/-!
# From `L` to `2L`: at a fixed size the clogs become rarer when the block doubles

Tom, 2026-12-29: "Count the clogs / Bound how many clogs a block holds at a given coupling, as it doubles", and "but I feel we aren't pushing on the proof man".

`rare L β` is the weight of two crossed units on the block of side `L`, against no flux. When clogs come at random, `n` of them in the mean, it is `tanh n`: where they are rare it is their number (`count`).

The hope was a step with constants for every size: that the weight at `2L` is at least a fixed factor times the weight at `L`. It is false.

* **`count_rate`**: at a fixed side the number of clogs falls like `e^{−e(L) β}`, `e(L)` the least cost at that side, and nothing slower or faster to this order.
* **`doubling_falls`**: from every side on there is a doubling at which, as `β` grows, the number at the double falls below any fraction of the number before.
* **`no_uniform_step`**: so there are no `λ > 0`, `β₀`, `L₀` with `rare (2L) β ≥ λ · rare L β` for all `β ≥ β₀` and `L ≥ L₀`, however small `λ`.

The reason is the price: it climbs towards `π²` with the size (`RH.ClogLimit.clog_limit`) and is below it at every size (`RH.Clog.clog_ceiling`), and at weak coupling a small rise of the price outweighs any number of places.

**What it means for the route.** A step can only be asked where the block is large for its coupling. From the computed prices `e(L) ≈ π² − 18/L⁴` the rise at a doubling costs `17 β/L⁴`, and it is less than the gain `(11/3) log 2` only from about `L = 1.6 β^{1/4}` on. That reading is not Lean. Below that size nothing is lost by it: the block still has to be doubled about `3.9 β` times before clogs are common.

**Not here**: the step from that size on. It is **open**, and with it the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogStep

open Real StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.TwinObjects RH.Clog RH.ClogLimit Filter Topology

variable (L : ℕ) [NeZero L]

/-- The weight of two crossed units against no flux. -/
def rare (β : ℝ) : ℝ := twistedZ L β crossed / twistedZ L β 0

/-- The mean number of clogs, if they come at random: the `n` with `tanh n` the weight. -/
def count (β : ℝ) : ℝ := artanh (rare L β)

lemma rare_pos (β : ℝ) : 0 < rare L β := div_pos (twistedZ_pos L β _) (twistedZ_pos L β _)

lemma soft : YMCentre.Twist.q (0 : Tw) = 0 := by decide

/-- **From above**: at a fixed side, at most `C e^{−(e(L) − ε)β}`. -/
theorem rare_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → rare L β ≤ C * exp (-((leastClog L - ε) * β)) := by
  obtain ⟨m, hm, h⟩ := le_twistedZ_soft L soft hε
  refine ⟨m⁻¹, inv_pos.2 hm, fun β hβ => ?_⟩
  have h1 : twistedZ L β crossed ≤ exp (-(leastClog L * β)) := twistedZ_le L (fun U => leastClog_le U) hβ
  unfold rare
  rw [div_le_iff₀ (twistedZ_pos L β 0)]
  calc _ ≤ exp (-(leastClog L * β)) := h1
    _ = m⁻¹ * exp (-((leastClog L - ε) * β)) * (m * exp (-(ε * β))) := by
        rw [show -(leastClog L * β) = -((leastClog L - ε) * β) + -(ε * β) by ring, exp_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h β hβ) (by positivity)

/-- **From below**: at a fixed side, at least `m e^{−(e(L) + ε)β}`. -/
theorem le_rare {ε : ℝ} (hε : 0 < ε) : ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 ≤ β → m * exp (-((leastClog L + ε) * β)) ≤ rare L β := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ := exists_lt_of_csInf_lt (Set.range_nonempty fun U : LatticeConfig 2 L => twistedAction crossed U) (show sInf (Set.range fun U : LatticeConfig 2 L => twistedAction crossed U) < leastClog L + ε from lt_add_of_pos_right _ hε)
  obtain ⟨m, hm, h⟩ := weight_ge hU
  refine ⟨m, hm, fun β hβ => (h β hβ).trans ?_⟩
  unfold rare
  rw [le_div_iff₀ (twistedZ_pos L β 0)]
  exact mul_le_of_le_one_right (twistedZ_pos L β _).le (twistedZ_le_one L hβ 0)

/-- **At a fixed side the number of clogs falls at the rate of the least cost.** -/
theorem count_rate : Tendsto (fun β : ℝ => -log (rare L β) / β) atTop (𝓝 (leastClog L)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, h1⟩ := rare_le L (half_pos hε)
  obtain ⟨m, hm, h2⟩ := le_rare L (half_pos hε)
  refine ⟨max 1 (4 * (|log C| + |log m| + 1) / ε), fun β hβ => ?_⟩
  have b1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have b0 : 0 < β := by linarith
  have b2 : |log C| + |log m| + 1 ≤ β * ε / 4 := by
    have := (le_max_right _ _).trans hβ
    rw [div_le_iff₀ hε] at this; linarith
  have r0 := rare_pos L β
  have u1 := log_le_log r0 (h1 β b0.le)
  have u2 := log_le_log (by positivity) (h2 β b0.le)
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at u1
  rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at u2
  have c1 := le_abs_self (log C)
  have c2 := neg_abs_le (log m)
  have c3 := abs_nonneg (log C)
  have c4 := abs_nonneg (log m)
  rw [Real.dist_eq, show -log (rare L β) / β - leastClog L = (-log (rare L β) - leastClog L * β) / β by field_simp, abs_div, abs_of_pos b0, div_lt_iff₀ b0, abs_lt]
  constructor <;> nlinarith

variable {L}

/-- **Where the price rises the clogs become rarer**: the weight at the dearer side falls below any fraction of the other. -/
theorem falls {M : ℕ} [NeZero M] (h : leastClog L < leastClog M) {lam : ℝ} (hl : 0 < lam) : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → rare M β < lam * rare L β := by
  set δ := (leastClog M - leastClog L) / 4 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C, hC, h1⟩ := rare_le M δ0
  obtain ⟨m, hm, h2⟩ := le_rare L δ0
  refine ⟨max 0 ((|log (C / (lam * m))| + 1) / (2 * δ)), le_max_left _ _, fun β hβ => ?_⟩
  have b0 : 0 ≤ β := (le_max_left _ _).trans hβ
  have b1 : |log (C / (lam * m))| + 1 ≤ β * (2 * δ) := by
    have := (le_max_right _ _).trans hβ
    rwa [div_le_iff₀ (by positivity)] at this
  have key : C * exp (-((leastClog M - δ) * β)) < lam * (m * exp (-((leastClog L + δ) * β))) := by
    have e1 : exp (-((leastClog M - δ) * β)) = exp (-((leastClog L + δ) * β)) * exp (-(β * (2 * δ))) := by
      rw [← exp_add]; congr 1; rw [hδ]; ring
    have e2 : C / (lam * m) < exp (β * (2 * δ)) := by
      rw [← log_lt_iff_lt_exp (by positivity)]; linarith [le_abs_self (log (C / (lam * m)))]
    have e3 : C * exp (-(β * (2 * δ))) < lam * m := by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
      rwa [div_lt_iff₀ (by positivity), mul_comm] at e2
    calc _ = exp (-((leastClog L + δ) * β)) * (C * exp (-(β * (2 * δ)))) := by rw [e1]; ring
      _ < exp (-((leastClog L + δ) * β)) * (lam * m) := mul_lt_mul_of_pos_left e3 (exp_pos _)
      _ = _ := by ring
  exact (h1 β b0).trans_lt (key.trans_le (mul_le_mul_of_nonneg_left (h2 β b0) hl.le))

/-- The price is below `π²` at every side. -/
lemma price_lt (L : ℕ) [NeZero L] : leastClog L < π ^ 2 := (leastClog_le (both L)).trans_lt clog_ceiling

instance pow_ne (j L : ℕ) [NeZero L] : NeZero (2 ^ j * L) := ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne L)⟩

/-- **From every side on there is a doubling at which the price rises.** -/
theorem price_rises (L : ℕ) [NeZero L] : ∃ j : ℕ, leastClog (2 ^ j * L) < leastClog (2 ^ (j + 1) * L) := by
  by_contra hc
  push Not at hc
  have down : ∀ j : ℕ, leastClog (2 ^ j * L) ≤ leastClog (2 ^ 0 * L) := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hc j).trans ih
  have gap : 0 < π ^ 2 - leastClog (2 ^ 0 * L) := sub_pos.2 (price_lt _)
  obtain ⟨L₀, h⟩ := clog_low (half_pos gap)
  have big : L₀ ≤ 2 ^ L₀ * L := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos L))
  have h1 := le_leastClog (h (2 ^ L₀ * L) big)
  have h2 := h1.trans (down L₀)
  have key : ∀ a p : ℝ, 0 < p - a → ¬ p - (p - a) / 2 ≤ a := fun a p h0 h3 => by linarith
  exact key _ _ gap h2

/-- **There the clogs become rarer than any fraction**, as the coupling gets weak. -/
theorem doubling_falls (L : ℕ) [NeZero L] : ∃ j : ℕ, ∀ lam : ℝ, 0 < lam → ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → rare (2 ^ (j + 1) * L) β < lam * rare (2 ^ j * L) β := by
  obtain ⟨j, hj⟩ := price_rises L
  exact ⟨j, fun lam hl => falls hj hl⟩

/-- **No step with constants for every size.** -/
theorem no_uniform_step : ¬ ∃ lam β₀ : ℝ, ∃ L₀ : ℕ, 0 < lam ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → lam * rare L β ≤ rare (2 * L) β := by
  rintro ⟨lam, β₀, L₀, hl, h⟩
  obtain ⟨j, hj⟩ := doubling_falls (L₀ + 1)
  obtain ⟨β₁, _, h1⟩ := hj lam hl
  have big : L₀ ≤ 2 ^ j * (L₀ + 1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos two_pos j))
  have a := h (max β₀ β₁) (le_max_left _ _) (2 ^ j * (L₀ + 1)) big
  have b := h1 (max β₀ β₁) (le_max_right _ _)
  have e : 2 * (2 ^ j * (L₀ + 1)) = 2 ^ (j + 1) * (L₀ + 1) := by ring
  have c : ∀ (M N : ℕ) [NeZero M] [NeZero N], M = N → rare M (max β₀ β₁) = rare N (max β₀ β₁) := fun M N _ _ hMN => by subst hMN; rfl
  rw [c _ _ e] at a
  linarith

end RH.ClogStep

end

#print axioms RH.ClogStep.count_rate
#print axioms RH.ClogStep.doubling_falls
#print axioms RH.ClogStep.no_uniform_step
