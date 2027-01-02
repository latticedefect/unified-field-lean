import Vendor.Whole.Jan01.BubbleChain.Running

/-!
# The sharp growth of the bubble chain: `chain n · 2·6ⁿ/n! → e^{−10/3}`

Tom, 2027-01-02: "keep going, wire and connect more". Closes what `Running.lean` left open.

The running's asymptote is `2 loop(η/2) ≈ η/3 − 5/9` (`RH.RunningElectron.loop_linear`), a line that starts at the kick `η₀ = 5/3`.
`chain_ge` gave `chain n · 2·6ⁿ/n! ≥ e^{−10/3}` for every `n`. Here the other side:
* **`chain_upper`**: if `2 loop(η/2) ≤ (η − c)/3` beyond `R`, with `0 < c ≤ R`, then `chain n · 2·6ⁿ/n! ≤ (2R)ⁿ/n! + e^{−2c}`.
* **`chain_sharp`**: `chain n · 2·6ⁿ/n! → e^{−10/3}`: the graph with `n` bubbles is `e^{−10/3} n!/(2·6ⁿ)` to leading order.

**What it teaches.** The constant is the weight `e^{−2η}` at `η₀ = 5/3`, the kick at which the running's straight line begins: the
family's growth is fixed by the line alone, its slope giving `6ⁿ` and its start `e^{−10/3}`. The numbers `0.051, 0.045, 0.041`
at `n = 4, 5, 6` go to `0.0357`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory Filter Topology
open scoped Nat
open RH.RunningElectron (loop)

/-- **The shifted moment**: `∫_c^∞ e^{−2η} ((η − c)/3)ⁿ dη = e^{−2c} n!/(2·6ⁿ)`. -/
theorem shift_moment (n : ℕ) (c : ℝ) :
    IntegrableOn (fun η : ℝ => exp (-2 * η) * ((η - c) / 3) ^ n) (Ioi c) ∧
      ∫ η in Ioi c, exp (-2 * η) * ((η - c) / 3) ^ n = exp (-2 * c) * (n ! / (2 * 6 ^ n)) := by
  have himg : (fun t : ℝ => t + c) '' Ioi 0 = Ioi c := by rw [image_add_const_Ioi, zero_add]
  have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t + c) 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const _).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t + c) (Ioi 0) := fun a _ b _ h => by simpa using h
  have hshift : ∀ t : ℝ, |(1 : ℝ)| • (exp (-2 * (t + c)) * ((t + c - c) / 3) ^ n) =
      exp (-2 * c) * (3⁻¹) ^ n * (t ^ n * exp (-(2 * t))) := by
    intro t
    rw [abs_one, one_smul, show t + c - c = t by ring, div_pow, show -2 * (t + c) = -2 * c + -(2 * t) by ring, exp_add,
      inv_pow]
    ring
  constructor
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj]
    exact IntegrableOn.congr_fun ((moment_integrable n (m := 2) two_pos).const_mul _) (fun t _ => (hshift t).symm)
      measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj,
      setIntegral_congr_fun measurableSet_Ioi fun t _ => hshift t, integral_const_mul, moment n two_pos, six_pow, inv_pow]
    field_simp
    ring

/-- **The upper side.** If `2 loop(η/2) ≤ (η − c)/3` for `η ≥ R`, `0 < c ≤ R`, then `chain n · 2·6ⁿ/n! ≤ (2R)ⁿ/n! + e^{−2c}`. -/
theorem chain_upper {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) (hR : ∀ η, R ≤ η → 2 * loop (η / 2) ≤ (η - c) / 3) (n : ℕ) :
    chain n * (2 * 6 ^ n) / n ! ≤ (2 * R) ^ n / n ! + exp (-2 * c) := by
  obtain ⟨hint, hval⟩ := shift_moment n c
  set g : ℝ → ℝ := fun η => exp (-2 * η) * ((η - c) / 3) ^ n with hg
  have hR0 : 0 < R := lt_of_lt_of_le hc hcR
  have hb : ∀ η ∈ Ioi (0 : ℝ), chainF n η ≤ (R / 3) ^ n * exp (-(2 * η)) + (Ioi c).indicator g η := by
    intro η hη
    have hη : (0 : ℝ) < η := hη
    have h0 : 0 ≤ 2 * loop (η / 2) := by have := loop_nonneg (η / 2); linarith
    simp only [chainF]
    rcases le_or_gt η R with h | h
    · have h1 : 2 * loop (η / 2) ≤ R / 3 := by
        have := loop_le (show 0 ≤ η / 2 by linarith); linarith
      have hgi : 0 ≤ (Ioi c).indicator g η := by
        refine indicator_nonneg (fun x hx => ?_) η
        have : (0 : ℝ) ≤ (x - c) / 3 := by have : c < x := hx; linarith
        positivity
      have : exp (-2 * η) * (2 * loop (η / 2)) ^ n ≤ (R / 3) ^ n * exp (-(2 * η)) := by
        rw [show -(2 * η) = -2 * η by ring, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 n) (exp_pos _).le
      linarith
    · have hcη : c < η := lt_of_le_of_lt hcR h
      rw [indicator_of_mem (show η ∈ Ioi c from hcη)]
      have h1 := hR η h.le
      have : exp (-2 * η) * (2 * loop (η / 2)) ^ n ≤ g η :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (exp_pos _).le
      have : 0 ≤ (R / 3) ^ n * exp (-(2 * η)) := by positivity
      linarith
  have hi1 : IntegrableOn (fun η : ℝ => (R / 3) ^ n * exp (-(2 * η))) (Ioi 0) := by
    have := (moment_integrable 0 (m := 2) two_pos).const_mul ((R / 3) ^ n)
    exact IntegrableOn.congr_fun this (fun η _ => by simp) measurableSet_Ioi
  have hi2 : IntegrableOn ((Ioi c).indicator g) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 hint).integrableOn
  have hle : chain n ≤ (R / 3) ^ n * (1 / 2) + exp (-2 * c) * (n ! / (2 * 6 ^ n)) := by
    calc chain n ≤ ∫ η in Ioi (0 : ℝ), ((R / 3) ^ n * exp (-(2 * η)) + (Ioi c).indicator g η) :=
          setIntegral_mono_on (chainF_integrable n) (hi1.add hi2) measurableSet_Ioi hb
      _ = (R / 3) ^ n * (1 / 2) + exp (-2 * c) * (n ! / (2 * 6 ^ n)) := by
          rw [integral_add hi1 hi2, integral_const_mul, setIntegral_indicator measurableSet_Ioi,
            show Ioi (0 : ℝ) ∩ Ioi c = Ioi c by rw [Ioi_inter_Ioi, max_eq_right hc.le], hval]
          have h := moment 0 (m := 2) two_pos
          simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one] at h
          rw [h]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf]
  calc chain n * (2 * 6 ^ n) ≤ ((R / 3) ^ n * (1 / 2) + exp (-2 * c) * (n ! / (2 * 6 ^ n))) * (2 * 6 ^ n) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((2 * R) ^ n / n ! + exp (-2 * c)) * n ! := by
        rw [six_pow, div_pow, mul_pow]
        field_simp

/-- **The sharp growth**: `chain n · 2·6ⁿ/n! → e^{−10/3}`. -/
theorem chain_sharp : Tendsto (fun n : ℕ => chain n * (2 * 6 ^ n) / n !) atTop (𝓝 (exp (-(10 / 3)))) := by
  have hlow : ∀ n : ℕ, exp (-(10 / 3)) ≤ chain n * (2 * 6 ^ n) / n ! := fun n => by
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [le_div_iff₀ hf]
    have h := mul_le_mul_of_nonneg_right (chain_ge n) (show (0 : ℝ) ≤ 2 * 6 ^ n by positivity)
    refine le_trans (le_of_eq ?_) h
    field_simp
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (hlow n), fun b hb => ?_⟩
  have hlb : -(10 / 3) < log b := by
    rw [lt_log_iff_exp_lt (lt_trans (exp_pos _) hb)]
    exact hb
  set ε : ℝ := min 1 ((log b + 10 / 3) / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (log b + 10 / 3) / 4 := min_le_right _ _
  have hcb : exp (-2 * (5 / 3 - ε)) < b := by
    rw [← exp_log (lt_trans (exp_pos _) hb)]
    exact exp_lt_exp.2 (by linarith)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((RH.RunningElectron.loop_linear).eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε / 6 by linarith)))
  set R : ℝ := max (2 * R₀) (5 / 3) with hRdef
  have hR : ∀ η, R ≤ η → 2 * loop (η / 2) ≤ (η - (5 / 3 - ε)) / 3 := by
    intro η hη
    have h := hR₀ (η / 2) (by have := le_max_left (2 * R₀) (5 / 3); linarith)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  have hc0 : 0 < 5 / 3 - ε := by linarith
  have hcR : 5 / 3 - ε ≤ R := by have := le_max_right (2 * R₀) (5 / 3); linarith
  have hsmall : Tendsto (fun n : ℕ => (2 * R) ^ n / n !) atTop (𝓝 0) := FloorSemiring.tendsto_pow_div_factorial_atTop _
  filter_upwards [hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < b - exp (-2 * (5 / 3 - ε)) by linarith))] with n hn
  have := chain_upper hc0 hcR hR n
  linarith

end RH.BubbleChain

end
