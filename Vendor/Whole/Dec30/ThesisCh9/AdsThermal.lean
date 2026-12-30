import Vendor.Whole.Dec30.HotHole.SoundSpeed

/-!
# The AdS side of the thermal test: the hole's trace anomaly, its latent heat, its `T²` tail and its peak

Tom, 2026-12-30: "Run thermal test", then "AdS side in Lean". The test (LIVE_PROOF §5, 2026-12-30) set the Schwarzschild hole of
`AdS_{d+1}` (`RH.HotHole`: energy density `ε = mass d ρ = (d − 1)(ρ^d + ρ^{d−2})`, pressure `p = −freeEnergy d ρ`, temperature
`heat d ρ = dρ + (d − 2)/ρ`) against large-`N` lattice deconfinement. Its AdS numbers are proved here, on the tree's definitions,
in every boundary dimension `d > 2`, and at `d = 4`.

* `anomaly d ρ = ε − (d − 1)p`, the trace of the stress tensor. **`anomaly_eq`**: `= 2(d − 1)ρ^{d−2}`.
* **`at_hawkingPage`**: at `ρ = 1`, `p = 0`, so the anomaly is the energy density, which is the latent heat (thermal AdS carries no
  energy at this order): `anomaly = ε = 2(d − 1)` at `heat = 2(d − 1)`.
* **`supercooled_negative`**: for `0 < ρ < 1`, `p < 0`: the large hole below Hawking–Page, the supercooled plasma, has pressure below
  the vacuum's.
* **`anomaly_tail`**: `anomaly/heat^{d−2} → 2(d − 1)/d^{d−2}` as the hole grows: the trace anomaly over `T^d` falls as `T^{−2}` in
  every dimension (the curvature of the boundary sphere sets the scale). **`tail_over_latent`**: in units of the latent heat, with
  `T_c = heat at ρ = 1`, the coefficient of that `(T_c/T)²` tail is `(2(d − 1)/d)^{d−2}`; **`tail_over_latent_ads5`**: `9/4` at `d = 4`.
* **`peak_ads5`**: at `d = 4` the anomaly over `T⁴` is at most `81/16384`, with equality exactly at `ρ² = 3/2`;
  `peak_temperature_ads5`: there `T/T_c = 8/(3√6)`; `peak_over_latent_ads5`: the peak height over the latent heat (each over the
  fourth power of its temperature) is `2187/2048 = 3⁷/2¹¹`.
* **`ads5_thermal`**: all of it at `d = 4`, with the tree's sound speed `1/3` at Hawking–Page (`RH.HotHole.sound_speed_ads5`) and
  the spinodal `T_min/T_HP = 2√2/3` (`RH.HorizonHecke.temp_ratio_ads5`).

**Against the lattice (numbers, not Lean; LIVE_PROOF §5).** Large-`N` SU(N): the `(T_c/T)²` tail over the latent heat is
`1.13 [0.92, 1.40]` against `9/4`; the peak sits at `1.01 T_c` against `8/(3√6) = 1.089 T_c`; the peak height over the latent heat is
`0.94` against `2187/2048 = 1.068`, inside the latent heat's error. The structure (`p = 0` at `T_c`, negative pressure supercooled, the
`T⁻²` tail) agrees.

**Triviality check.** `anomaly_eq` and `at_hawkingPage` are algebra on the tree's closed forms. `anomaly_tail` is a limit with a
real power. `peak_ads5` is the polynomial inequality `1296(2x + 1)⁴ − 98304x³ = 3(2x − 3)²(1728x² + 448x + 48) ≥ 0`,
`x = ρ²`, whose double root gives the location. No reading of the hole as a gauge theory enters a statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy RH.HotHole

/-- The trace of the boundary stress tensor, `ε − (d − 1)p`. -/
def anomaly (d ρ : ℝ) : ℝ := RH.HotHole.mass d ρ - (d - 1) * pressure d ρ

/-- **The trace anomaly of the hole**: `ε − (d − 1)p = 2(d − 1)ρ^{d−2}`. -/
theorem anomaly_eq (d : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : anomaly d ρ = 2 * (d - 1) * ρ ^ (d - 2) := by
  unfold anomaly RH.HotHole.mass pressure freeEnergy
  rw [rpow_eq_mul_sq hρ d]
  ring

/-- **At Hawking–Page the pressure vanishes and the anomaly is the energy density, the latent heat.** -/
theorem at_hawkingPage (d : ℝ) :
    pressure d 1 = 0 ∧ anomaly d 1 = RH.HotHole.mass d 1 ∧ RH.HotHole.mass d 1 = 2 * (d - 1) ∧ heat d 1 = 2 * (d - 1) := by
  refine ⟨by simp [pressure, freeEnergy], by simp [anomaly, pressure, freeEnergy], by simp [RH.HotHole.mass]; ring,
    by simp [heat]; ring⟩

/-- **Supercooled, the pressure is negative**: below the Hawking–Page radius the hole's pressure is below the vacuum's. -/
theorem supercooled_negative (d : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) : pressure d ρ < 0 := by
  unfold pressure freeEnergy
  have := rpow_pos_of_pos hρ (d - 2)
  have : 0 < 1 - ρ ^ 2 := by nlinarith
  nlinarith [mul_pos ‹0 < ρ ^ (d - 2)› this]

theorem heat_pos {d ρ : ℝ} (hd : 2 < d) (hρ : 0 < ρ) : 0 < heat d ρ := by
  unfold heat
  have : 0 < (d - 2) / ρ := div_pos (by linarith) hρ
  nlinarith

/-- **The trace anomaly falls as `T⁻²` relative to `T^d`**: `anomaly/heat^{d−2} → 2(d − 1)/d^{d−2}`. -/
theorem anomaly_tail {d : ℝ} (hd : 2 < d) :
    Tendsto (fun ρ => anomaly d ρ / heat d ρ ^ (d - 2)) atTop (𝓝 (2 * (d - 1) / d ^ (d - 2))) := by
  have hd0 : 0 < d := by linarith
  -- `ρ/heat = (d + (d − 2)/ρ²)⁻¹ → 1/d`
  have h1 : Tendsto (fun ρ : ℝ => (d - 2) / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun ρ : ℝ => (d + (d - 2) / ρ ^ 2)⁻¹) atTop (𝓝 d⁻¹) := by
    have := (tendsto_const_nhds (x := d)).add h1
    rw [add_zero] at this
    exact this.inv₀ hd0.ne'
  have h3 : Tendsto (fun ρ : ℝ => 2 * (d - 1) * ((d + (d - 2) / ρ ^ 2)⁻¹) ^ (d - 2)) atTop
      (𝓝 (2 * (d - 1) * (d⁻¹) ^ (d - 2))) :=
    (h2.rpow_const (Or.inl (inv_pos.2 hd0).ne')).const_mul _
  have e : 2 * (d - 1) * (d⁻¹) ^ (d - 2) = 2 * (d - 1) / d ^ (d - 2) := by
    rw [inv_rpow hd0.le, ← div_eq_mul_inv]
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have hh := heat_pos hd hρ
  have hq : ρ / heat d ρ = (d + (d - 2) / ρ ^ 2)⁻¹ := by
    unfold heat; field_simp
  rw [anomaly_eq d hρ, ← hq, div_rpow hρ.le hh.le]
  field_simp

/-- **The tail over the latent heat**: with `T_c` the temperature at Hawking–Page, the coefficient of the `(T_c/T)²` tail of
`anomaly/T^d`, in units of `latent/T_c^d`, is `(2(d − 1)/d)^{d−2}`. -/
theorem tail_over_latent {d : ℝ} (hd : 2 < d) :
    (2 * (d - 1) / d ^ (d - 2)) / (RH.HotHole.mass d 1 / heat d 1 ^ (d - 2)) = (2 * (d - 1) / d) ^ (d - 2) := by
  obtain ⟨-, -, hm, hh⟩ := at_hawkingPage d
  rw [hm, hh]
  have h1 : 0 < 2 * (d - 1) := by linarith
  have hd0 : 0 < d := by linarith
  rw [div_rpow h1.le hd0.le]
  have : 0 < (2 * (d - 1)) ^ (d - 2) := rpow_pos_of_pos h1 _
  have : 0 < d ^ (d - 2) := rpow_pos_of_pos hd0 _
  have : d - 1 ≠ 0 := by linarith
  field_simp

/-- **At `d = 4` the tail over the latent heat is `9/4`.** -/
theorem tail_over_latent_ads5 : (2 * ((4 : ℝ) - 1) / 4 ^ ((4 : ℝ) - 2)) / (RH.HotHole.mass 4 1 / heat 4 1 ^ ((4 : ℝ) - 2)) = 9 / 4 := by
  rw [tail_over_latent (by norm_num)]
  norm_num [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]

theorem anomaly_ads5 {ρ : ℝ} (hρ : 0 < ρ) : anomaly 4 ρ = 6 * ρ ^ 2 := by
  rw [anomaly_eq 4 hρ, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]; ring

theorem heat_ads5 (ρ : ℝ) : heat 4 ρ = 4 * ρ + 2 / ρ := by unfold heat; norm_num

/-- **The peak of the anomaly over `T⁴` at `d = 4`**: at most `81/16384`, with equality exactly at `ρ² = 3/2`. -/
theorem peak_ads5 {ρ : ℝ} (hρ : 0 < ρ) :
    anomaly 4 ρ / heat 4 ρ ^ 4 ≤ 81 / 16384 ∧ (anomaly 4 ρ / heat 4 ρ ^ 4 = 81 / 16384 ↔ ρ ^ 2 = 3 / 2) := by
  have hh : heat 4 ρ = (4 * ρ ^ 2 + 2) / ρ := by rw [heat_ads5]; field_simp
  have hpos : 0 < 4 * ρ ^ 2 + 2 := by positivity
  have e : anomaly 4 ρ / heat 4 ρ ^ 4 = 6 * (ρ ^ 2) ^ 3 / (4 * ρ ^ 2 + 2) ^ 4 := by
    rw [anomaly_ads5 hρ, hh, div_pow]; field_simp
  rw [e]
  set x := ρ ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have key : 81 * (4 * x + 2) ^ 4 - 16384 * (6 * x ^ 3) = 3 * (2 * x - 3) ^ 2 * (1728 * x ^ 2 + 448 * x + 48) := by ring
  have hq : 0 < 1728 * x ^ 2 + 448 * x + 48 := by positivity
  have hD : 0 < (4 * x + 2) ^ 4 := by positivity
  constructor
  · rw [div_le_div_iff₀ hD (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (2 * x - 3))) hq.le]
  · rw [div_eq_div_iff hD.ne' (by norm_num)]
    constructor
    · intro h
      have h0 : 3 * (2 * x - 3) ^ 2 * (1728 * x ^ 2 + 448 * x + 48) = 0 := by linarith
      have : (2 * x - 3) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h0 with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · norm_num at h''
          · exact h''
        · exact absurd h' hq.ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · intro h; rw [h]; norm_num

/-- **The peak's temperature**: at `ρ² = 3/2`, `T/T_c = heat/heat(1) = 8/(3√6)`. -/
theorem peak_temperature_ads5 : heat 4 (√(3 / 2)) / heat 4 1 = 8 / (3 * √6) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs : √(3 / 2) = √6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h60 : 0 < √6 := by positivity
  rw [heat_ads5, heat_ads5, hs]
  field_simp
  nlinarith [h6]

/-- **The peak height over the latent heat**: `(81/16384)/(6/6⁴) = 2187/2048`. -/
theorem peak_over_latent_ads5 : (81 / 16384 : ℝ) / (RH.HotHole.mass 4 1 / heat 4 1 ^ 4) = 2187 / 2048 := by
  obtain ⟨-, -, hm, hh⟩ := at_hawkingPage 4
  rw [hm, hh]; norm_num

/-- **The AdS₅ side of the thermal test, in one statement**: zero pressure and anomaly equal to the latent heat at Hawking–Page;
negative pressure supercooled; the `(T_c/T)²` tail at `9/4` of the latent heat; the peak at `ρ² = 3/2`, `T/T_c = 8/(3√6)`, height
`2187/2048` of the latent heat; sound speed `1/3` at Hawking–Page; spinodal `T_min/T_HP = 2√2/3`. -/
theorem ads5_thermal :
    pressure 4 1 = 0 ∧ anomaly 4 1 = RH.HotHole.mass 4 1 ∧
    (∀ ρ, 0 < ρ → ρ < 1 → pressure 4 ρ < 0) ∧
    Tendsto (fun ρ => anomaly 4 ρ / heat 4 ρ ^ ((4 : ℝ) - 2)) atTop (𝓝 (2 * ((4 : ℝ) - 1) / 4 ^ ((4 : ℝ) - 2))) ∧
    (2 * ((4 : ℝ) - 1) / 4 ^ ((4 : ℝ) - 2)) / (RH.HotHole.mass 4 1 / heat 4 1 ^ ((4 : ℝ) - 2)) = 9 / 4 ∧
    (∀ ρ, 0 < ρ → anomaly 4 ρ / heat 4 ρ ^ 4 ≤ 81 / 16384) ∧
    anomaly 4 (√(3 / 2)) / heat 4 (√(3 / 2)) ^ 4 = 81 / 16384 ∧
    heat 4 (√(3 / 2)) / heat 4 1 = 8 / (3 * √6) ∧
    (81 / 16384 : ℝ) / (RH.HotHole.mass 4 1 / heat 4 1 ^ 4) = 2187 / 2048 ∧
    √(soundSq 4 1) = 1 / 3 ∧
    hecke 4 (1 / √(degree 4)) / hecke 4 1 = 2 * √2 / 3 := by
  obtain ⟨hp, ha, -, -⟩ := at_hawkingPage 4
  have hr : 0 < √(3 / 2 : ℝ) := by positivity
  refine ⟨hp, ha, fun ρ h0 h1 => supercooled_negative 4 h0 h1, anomaly_tail (by norm_num), tail_over_latent_ads5,
    fun ρ h0 => (peak_ads5 h0).1, (peak_ads5 hr).2.2 (Real.sq_sqrt (by norm_num)), peak_temperature_ads5,
    peak_over_latent_ads5, sound_speed_ads5.1, temp_ratio_ads5⟩

end RH.ThesisCh9
