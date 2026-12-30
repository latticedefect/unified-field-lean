import Vendor.Whole.Dec29.SpinSlip.PullSwap
import Vendor.Whole.Dec29.SpinSlip.AllSeas

/-!
# Do the masses tip the two sides? On the sheets they turn round, at the cut they fade, and from rest to the cut they count

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "Mass", "Test whether the masses tip the two sides, since every charged mass is already in α"; "should also use the sheet swap".

`PullSwap.lean` leaves one ratio to explain: how much more there is on this side than on the other, `203` to one for hypercharge at Planck's scale, where the count of the kinds of light gives `23` to one.

**What the tree had**, used here by name.
* **`RH.AeonCurve.dust_iff`** (joined in `MassAeon.lean`, apart because its file is a heavy one): rest mass breaks the crossover to the next aeon. With a dust term `μ a` Friedmann's equation keeps `a ↦ −1/a` only for `μ = 0`.
* The sheet swap `a ↦ −a` of Boyle and Turok (`einstein_neg_iff`, `epochPoint_sheet`).
* The seas' shares, with their masses (`restShift`, `mass_counts`), and gravity's pull (`held`, `need_finite`).

**1. The sheet swap.** `dusty K μ` is the right side of Friedmann's equation with rest mass.
* **`sheet_turns_mass`**: the sheet swap takes the mass `μ` to `−μ`, so the two sheets are alike only without mass. **`crossover_moves_mass`**: `a ↦ 1/a` takes the mass from `a` to `a³`, the same. So in the universe mass does tip the two sides.
* **`sea_blind`**: but light's strength sees the mass squared: the sea of the mass `−m` has the same share as that of `m`. The sheet swap tips the universe and does not tip `α`.

**2. At the cut.**
* **`mass_legs`**: shrink a field: its mass costs `s^(pull − 2)`, two powers less than the field itself. **`mass_fades`**: beside the field's own cost the mass goes as `s⁻²`, nothing at short distances.
* **`rate_forgets`**: each sea's rate goes to `(2/3π) w`, whatever its mass. **`top_blind`**: so with gravity's pull `f`, light's strength at short distances goes to `(2/3π) Σ w / f`. No mass is in it. The masses do not tip the two sides at the cut.

**3. From rest to the cut.** There is a second pair of sides: what `1/α` has without the seas, and what the seas add.
* **`mass_balance`**: with a pull `f` and one mass `m` for all the seas the two are alike exactly for `m = M e^(−1/f)`, `M` the cut. **`balanced_ratio`**: then the ratio of the first pair is `N log(M/m) − 1`, `N` the two sides together, light's two and two.
* **`any_ratio`**: so every ratio has its mass, and only one: one number for another.

**In numbers, outside Lean.** For `203` to one the balance needs `m = 0.86 MeV`; the electron's `0.511 MeV` gives `205` to one. **This is not a result**, for three reasons.
* The balance asks that every sea go down to the electron's mass. With the particles' own masses the seas' share of hypercharge is `47.9` against the `55.5` without them: `1.16` to one, near alike and not alike, and the ratio would be `175` to one.
* The mass found moves with what is called the cut: `0.034 MeV` with the reduced Planck mass, `1.3 MeV` with two loops.
* For light itself the two are `105` and `32`.

**What it teaches.** Mass tips the swap in the universe, where it belongs to one sheet with one sign. In light's strength it can only be seen squared and through a logarithm, and at the cut it is not seen at all. So the masses are not what makes the two sides unequal at the short end; they are what makes `137` out of the number that is there.

**Put in:** what `PullSource.lean` and `AllSeas.lean` put in; for the balance, that the two parts should be alike, for which there is no reason here.

**Triviality check.** `sheet_turns_mass` is `μ(−a) = (−μ)a`, `sea_blind` that a square has no sign. `top_blind` is l'Hôpital's rule on the solution of `GravityPull.lean`, and is the content.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

/-! ## The sheet swap -/

/-- The right side of Friedmann's equation with radiation, a cosmological constant, curvature `K` and rest mass `μ`, in the units of `RH.AeonCurve`. -/
def dusty (K μ x : ℝ) : ℝ := x ^ 4 - K * x ^ 2 + μ * x + 1

/-- **On the other sheet the mass has the other sign**, and the two sheets are alike only without it. -/
theorem sheet_turns_mass (K μ : ℝ) : (∀ x, dusty K μ (-x) = dusty K (-μ) x) ∧ ((∀ x, dusty K μ (-x) = dusty K μ x) ↔ μ = 0) := by
  refine ⟨fun x => by unfold dusty; ring, fun h => ?_, fun h x => by rw [h]; unfold dusty; ring⟩
  have := h 1; unfold dusty at this; linarith

/-- **The swap `a ↦ 1/a` moves the mass**, from `a` to `a³`; it keeps the equation only without mass. For the crossover `a ↦ −1/a` that is the tree's `RH.AeonCurve.dust_iff` (`MassAeon.lean`). -/
theorem crossover_moves_mass (K μ : ℝ) :
    (∀ x : ℝ, x ≠ 0 → x ^ 4 * dusty K μ (1 / x) = x ^ 4 - K * x ^ 2 + μ * x ^ 3 + 1) ∧ ((∀ x : ℝ, x ≠ 0 → x ^ 4 * dusty K μ (1 / x) = dusty K μ x) ↔ μ = 0) := by
  have h1 : ∀ x : ℝ, x ≠ 0 → x ^ 4 * dusty K μ (1 / x) = x ^ 4 - K * x ^ 2 + μ * x ^ 3 + 1 := fun x hx => by unfold dusty; field_simp; ring
  refine ⟨h1, fun h => ?_, fun h x hx => ?_⟩
  · have := (h1 2 two_ne_zero).symm.trans (h 2 two_ne_zero); unfold dusty at this; linarith
  · rw [h1 x hx, h]; unfold dusty; ring

/-- **Light does not see on which sheet it is**: the sea of the mass `−m` answers as that of `m` does, pair by pair, and has the same share. -/
theorem sea_blind (m : ℝ) : (∀ q r, core (-m) q r = core m q r) ∧ restShift (-m) = restShift m := by
  have h : ∀ q r, core (-m) q r = core m q r := fun q r => by simp only [core, en, neg_sq]
  exact ⟨h, funext fun P => by simp only [restShift, h]⟩

/-! ## At the cut the masses fade -/

section Legs

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- What a mass costs, for one unit of the mass squared. -/
def massCost (φ : (Fin D → ℝ) → V) : ℝ := ∫ x, ‖φ x‖ ^ 2

/-- **A mass costs two powers less than the field**: shrunk by `s`, it costs `s^(pull − 2)` as much, the pull being the field's own `k − (D − k)`. -/
theorem mass_legs (j : ℕ) {s : ℝ} (hs : 0 < s) (φ : (Fin D → ℝ) → V) : massCost (shrinkLegs j s φ) = s ^ (legPull ((j : ℝ) + 1) D - 2) * massCost φ := by
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin D → ℝ)) (fun y => ‖φ y‖ ^ 2) s (hR := hs.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h2
  unfold massCost
  have h1 : ∀ x, ‖shrinkLegs j s φ x‖ ^ 2 = (s ^ j) ^ 2 * ‖φ (s • x)‖ ^ 2 := fun x => by
    rw [shrinkLegs, norm_smul, mul_pow, Real.norm_of_nonneg (pow_nonneg hs.le j)]
  simp only [h1]
  rw [integral_const_mul, h2, ← mul_assoc]
  congr 1
  rw [legPull, show (j : ℝ) + 1 - ((D : ℝ) - ((j : ℝ) + 1)) - 2 = ((2 * j : ℕ) : ℝ) - (D : ℝ) by push_cast; ring, rpow_sub hs, rpow_natCast, rpow_natCast, div_eq_mul_inv, ← pow_mul, mul_comm 2]

/-- **Beside the field's own cost the mass goes as `s⁻²`**: to nothing as the field is shrunk. -/
theorem mass_fades {Q : ((Fin D → ℝ) →L[ℝ] V) → ℝ} (hQ : ∀ (r : ℝ) T, Q (r • T) = r ^ 2 * Q T) (j : ℕ) (φ : (Fin D → ℝ) → V) (μ : ℝ) :
    (∀ s : ℝ, 0 < s → μ ^ 2 * massCost (shrinkLegs j s φ) / costBy Q (shrinkLegs j s φ) = μ ^ 2 * massCost φ / costBy Q φ * (s ^ 2)⁻¹) ∧
      Tendsto (fun s => μ ^ 2 * massCost (shrinkLegs j s φ) / costBy Q (shrinkLegs j s φ)) atTop (𝓝 0) := by
  have h : ∀ s : ℝ, 0 < s → μ ^ 2 * massCost (shrinkLegs j s φ) / costBy Q (shrinkLegs j s φ) = μ ^ 2 * massCost φ / costBy Q φ * (s ^ 2)⁻¹ := fun s hs => by
    have hp : s ^ legPull ((j : ℝ) + 1) D ≠ 0 := (rpow_pos_of_pos hs _).ne'
    rw [mass_legs j hs, cost_legs hQ j hs, rpow_sub hs, rpow_two]
    rcases eq_or_ne (costBy Q φ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  refine ⟨h, ?_⟩
  have h2 := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (μ ^ 2 * massCost φ / costBy Q φ)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs using (h s hs).symm

end Legs

/-- The rate at which a sea of mass `m` lowers `1/α`, by the logarithm `t` of the scale. -/
def seaRate (m t : ℝ) : ℝ := 4 / π * (core m 0 (exp t) * exp t)

theorem seaRate_eq {m : ℝ} (hm : 0 < m) (t : ℝ) : seaRate m t = 1 / π * (quick m (exp t) ^ 3 * (1 - quick m (exp t) ^ 2 / 3)) := by
  have he := (en_pos hm (exp t)).ne'
  have := pi_pos.ne'
  rw [seaRate, core, quick]; field_simp; ring

/-- It is the growth of the sea's share. -/
theorem seaRate_deriv {m : ℝ} (hm : 0 < m) (t : ℝ) : HasDerivAt (fun t => restShift m (exp t)) (seaRate m t) t := by
  have hc : Continuous (core m 0) := (core_cont hm).comp (continuous_const.prodMk continuous_id)
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (exp t)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (h1.comp t (hasDerivAt_exp t)).const_mul (4 / π)

theorem seaRate_pos {m : ℝ} (hm : 0 < m) (t : ℝ) : 0 < seaRate m t := by
  have := core_rest_pos hm (exp_pos t); unfold seaRate; positivity

theorem seaRate_cont {m : ℝ} (hm : 0 < m) : Continuous (seaRate m) := by
  have hc : Continuous (core m 0) := (core_cont hm).comp (continuous_const.prodMk continuous_id)
  exact continuous_const.mul ((hc.comp Real.continuous_exp).mul Real.continuous_exp)

theorem seaRate_le {m : ℝ} (hm : 0 < m) (t : ℝ) : seaRate m t ≤ 1 / π := by
  obtain ⟨h0, h1⟩ := quick_mem hm (exp_pos t).le
  rw [seaRate_eq hm]
  refine mul_le_of_le_one_right (by positivity) ?_
  have h3 : quick m (exp t) ^ 3 ≤ 1 := pow_le_one₀ h0 h1.le
  nlinarith [sq_nonneg (quick m (exp t)), pow_nonneg h0 3]

/-- **At short distances a sea's rate forgets its mass.** -/
theorem rate_forgets {m : ℝ} (hm : 0 < m) : Tendsto (seaRate m) atTop (𝓝 (2 / (3 * π))) := by
  have h := (quick_top hm).comp tendsto_exp_atTop
  have h2 := ((h.pow 3).mul (((h.pow 2).div_const 3).const_sub 1)).const_mul (1 / π)
  have e : 1 / π * (1 ^ 3 * (1 - 1 ^ 2 / 3)) = 2 / (3 * π) := by have := pi_pos.ne'; field_simp; norm_num
  rw [e] at h2
  exact h2.congr fun t => (seaRate_eq hm t).symm

theorem lift_top {F : ℝ → ℝ} (hF : Continuous F) {f : ℝ} (hf : 0 < f) (h : Tendsto F atTop (𝓝 f)) : Tendsto (lift F) atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hf)))
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (lift F T) ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop (half_pos hf)))
  filter_upwards [eventually_ge_atTop T] with t ht
  have h1 : ∫ _ in T..t, f / 2 ≤ ∫ s in T..t, F s := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hF.intervalIntegrable _ _) fun s hs => (hT s hs.1).le
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (μ := volume) 0 T) (hF.intervalIntegrable T t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  simp only [id]
  rw [lift, lift, ← h2]; linarith

/-- **Where the one start ends up**: at short distances the strength that neither breaks nor dies goes to the seas' last rate over the last pull. -/
theorem rest_limit {c F : ℝ → ℝ} (hc : Continuous c) (hF : Continuous F) {c₁ f a : ℝ} (hf : 0 < f) (h1 : Tendsto c atTop (𝓝 c₁)) (h2 : Tendsto F atTop (𝓝 f)) (ha : Tendsto (need c F) atTop (𝓝 a)) :
    Tendsto (held c F a) atTop (𝓝 (c₁ / f)) := by
  have d1 : ∀ t, HasDerivAt (fun t => a - need c F t) (-(c t * exp (-lift F t))) t := fun t => (need_deriv hc hF t).const_sub a
  have d2 : ∀ t, HasDerivAt (fun t => exp (-lift F t)) (exp (-lift F t) * -F t) t := fun t => (lift_deriv hF t).fun_neg.exp
  have hF0 : ∀ᶠ t in atTop, F t ≠ 0 := (h2.eventually (lt_mem_nhds hf)).mono fun t ht => ne_of_gt ht
  have z1 : Tendsto (fun t => a - need c F t) atTop (𝓝 0) := by simpa using ha.const_sub a
  have z2 : Tendsto (fun t => exp (-lift F t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (lift_top hF hf h2)
  have hq : Tendsto (fun t => -(c t * exp (-lift F t)) / (exp (-lift F t) * -F t)) atTop (𝓝 (c₁ / f)) := by
    refine (h1.div h2 hf.ne').congr' ?_
    filter_upwards [hF0] with t ht
    have := (exp_pos (-lift F t)).ne'
    simp only [Pi.div_apply]; field_simp
  have h := HasDerivAt.lhopital_zero_atTop (Eventually.of_forall d1) (Eventually.of_forall d2) (hF0.mono fun t ht => mul_ne_zero (exp_pos _).ne' (neg_ne_zero.2 ht)) z1 z2 hq
  refine h.congr fun t => ?_
  rw [held, exp_neg, div_inv_eq_mul, mul_comm]

/-- **At the cut the masses do not count**: any number of seas with any masses, and a pull that goes to `f`. The one strength that neither breaks nor dies goes to `(2/3π) Σ w / f` at short distances, and no mass is in it. -/
theorem top_blind {ι : Type*} [Fintype ι] [Nonempty ι] {w m : ι → ℝ} (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) {F : ℝ → ℝ} (hF : Continuous F) {f : ℝ} (hf : 0 < f) (h : Tendsto F atTop (𝓝 f)) :
    ∃ a, 0 < a ∧ Tendsto (need (fun t => ∑ i, w i * seaRate (m i) t) F) atTop (𝓝 a) ∧
      Tendsto (held (fun t => ∑ i, w i * seaRate (m i) t) F a) atTop (𝓝 (2 / (3 * π) * (∑ i, w i) / f)) := by
  have hc : Continuous fun t => ∑ i, w i * seaRate (m i) t := continuous_finset_sum _ fun i _ => continuous_const.mul (seaRate_cont (hm i))
  have hp : ∀ t, 0 < ∑ i, w i * seaRate (m i) t := fun t => Finset.sum_pos (fun i _ => mul_pos (hw i) (seaRate_pos (hm i) t)) Finset.univ_nonempty
  have hC : ∀ t, ∑ i, w i * seaRate (m i) t ≤ ∑ i, w i * (1 / π) := fun t => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (seaRate_le (hm i) t) (hw i).le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hf)))
  obtain ⟨a, h0, ha⟩ := need_finite hc hF hp (half_pos hf) hC fun t ht => (hT t ht).le
  have hl : Tendsto (fun t => ∑ i, w i * seaRate (m i) t) atTop (𝓝 (2 / (3 * π) * ∑ i, w i)) := by
    have := tendsto_finset_sum Finset.univ fun i _ => (rate_forgets (hm i)).const_mul (w i)
    rwa [← Finset.sum_mul, mul_comm] at this
  exact ⟨a, h0, ha, rest_limit hc hF hf hl h ha⟩

/-! ## From rest to the cut -/

/-- **The two parts of `1/α` are alike for one mass**: what it has without the seas, `c/f`, and what seas of one mass `m` add up to the cut `M`, `c log(M/m)`. Then the whole is twice the seas' part. -/
theorem mass_balance {c f M m : ℝ} (hc : 0 < c) (hM : 0 < M) (hm : 0 < m) :
    (c / f = c * log (M / m) ↔ m = M * exp (-(1 / f))) ∧ (c / f = c * log (M / m) ↔ c / f + c * log (M / m) = 2 * (c * log (M / m))) := by
  constructor
  · rw [div_eq_mul_one_div, mul_right_inj' hc.ne', log_div hM.ne' hm.ne']
    constructor
    · intro h
      rw [h, neg_sub, exp_sub, exp_log hM, exp_log hm]; field_simp
    · intro h
      rw [h, log_mul hM.ne' (exp_pos _).ne', log_exp]; ring
  · constructor <;> intro h <;> linarith

/-- **Then the first pair of sides has the ratio `N log(M/m) − 1`**: `D'` is the pull, `N = D + D'` the two sides together, for light two and two. -/
theorem balanced_ratio {c D D' M m : ℝ} (hc : 0 < c) (h' : 0 < D') (h : c / D' = c * log (M / m)) : D / D' = (D + D') * log (M / m) - 1 := by
  have e : 1 / D' = log (M / m) := by rw [div_eq_mul_one_div] at h; exact mul_left_cancel₀ hc.ne' h
  rw [← e]; field_simp; ring

/-- **One number for another**: every ratio belongs to one mass. -/
theorem any_ratio {N M : ℝ} (hN : 0 < N) (hM : 0 < M) (r : ℝ) : ∃! m, 0 < m ∧ N * log (M / m) - 1 = r := by
  refine ⟨M * exp (-((r + 1) / N)), ⟨by positivity, ?_⟩, ?_⟩
  · rw [log_div hM.ne' (by positivity), log_mul hM.ne' (exp_pos _).ne', log_exp]; field_simp; ring
  · rintro m ⟨hm, h⟩
    rw [log_div hM.ne' hm.ne'] at h
    have h1 : log m = log M - (r + 1) / N := by field_simp; linarith
    rw [← exp_log hm, h1, sub_eq_add_neg, exp_add, exp_log hM]

end RH.SpinSlip

end
