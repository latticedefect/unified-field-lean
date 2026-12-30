import Vendor.Whole.Dec30.HotHole.HotHole

/-!
# The hole's sound speed: `c_s² = tanh η · tanh(η + log ρ)`, exactly `1/(d − 1)` at the photon point, `0` on the line

Tom, 2026-12-30: "so heat moves at 1/√3, the sound speed"; then "prove the sound speed in lean and fix the page".

With the energy density `ε = M` and the pressure `p = −F` of `HotHole.lean`, the square of the speed of sound is `c_s² = dp/dε`
along the hole (`soundSq`, the ratio of the two derivatives in the horizon radius `ρ`).

* `hasDerivAt_pressure`, `hasDerivAt_mass`: `p′ = ρ^(d−3)(dρ² − (d − 2))`, `ε′ = (d − 1)ρ^(d−3)(dρ² + (d − 2))`.
* **`soundSq_eq`**: `c_s² = (dρ² − (d − 2))/((d − 1)(dρ² + (d − 2)))`.
* `tanh_eta_add_log`: `tanh(η + log ρ) = (qρ² − 1)/(qρ² + 1)`. **`soundSq_tanh`**: `c_s² = tanh η · tanh(η + log ρ)`, against
  `p/ε = tanh η · tanh(log ρ)` (`HotHole.eos_eq_tanh_mul`).
* **`soundSq_s`**: on the rung of spectral parameter `s`, `c_s² = v(1) · v(s)`, with `v(s)` the speed of the two rays `q^s`, `q^(1−s)`
  (`RH.ConfinedPeak.moves`): the photon point's speed times the body's.
* **`sound_speed_photon`**: at the photon point `ρ = 1`, `c_s = tanh η = 1/(d − 1)`: the photon point's own speed.
* `soundSq_edge`, `soundSq_line`: at the Ramanujan edge `ρ = 1/√q`, which is `s = ½`, `c_s² = 0`: sound stops where the horizons meet.
* **`soundSq_pos_iff_well`**: `c_s² > 0` exactly when the hole is a well of its free energy (`RH.Hysteresis.isLocalMin_iff`).
* **`soundSq_tendsto`**, `sound_speed_hot`: hot, `c_s² → 1/(d − 1)`, `c_s → 1/√(d − 1)`.
* **`sound_speed`**: all of it in one statement; **`sound_speed_ads5`**: in `AdS₅`, `c_s = 1/3` at the photon point and `→ 1/√3` hot.

**What it teaches.** The photon point's `1/3` is a speed of heat after all: it is the sound speed of the hole at the photon point. Sound
is the square root of two speeds multiplied, the photon point's `v(1) = tanh η` and the body's `v(s)`; at `s = 1` the two are equal and
`c_s = v(1)`. On the line `v(s) = 0` and nothing propagates; below it `c_s² < 0`, the small hole that has no well. Hot, `v(s) → 1`
and `c_s → √(tanh η) = 1/√(d − 1)`, where `p/ε` reaches the same `tanh η`.

**Triviality check.** `soundSq_eq` is the quotient of two derivatives of closed forms. What is particular: that the quotient factors as
the product of the photon point's speed and the body's speed at `s`, so that it is exactly `tanh η` at `s = 1`, exactly `0` at `s = ½`,
and positive exactly on the wells. `dp/dε` along the hole is the thermodynamic sound speed of the boundary plasma when the hole is large
(no chemical potential: `p` and `ε` are functions of `T` alone); that this is the speed at which sound propagates on the boundary needs
hydrodynamics, which is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HotHole

open Real Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy RH.BoostRotation

variable {d : ℝ}

/-- **The square of the sound speed**: `c_s² = dp/dε` along the hole. -/
def soundSq (d ρ : ℝ) : ℝ := deriv (pressure d) ρ / deriv (mass d) ρ

theorem rpow_sub_one_eq_three {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) : ρ ^ (d - 1) = ρ ^ (d - 3) * ρ ^ 2 := by
  rw [show d - 1 = d - 3 + 2 by ring, Real.rpow_add hρ, Real.rpow_two]

theorem hasDerivAt_rpow_sub_two {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (d - 2)) ((d - 2) * ρ ^ (d - 3)) ρ := by
  have h := Real.hasDerivAt_rpow_const (p := d - 2) (Or.inl hρ.ne')
  rwa [show d - 2 - 1 = d - 3 by ring] at h

/-- `p′ = ρ^(d−3)(dρ² − (d − 2))`. -/
theorem hasDerivAt_pressure {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (pressure d) (ρ ^ (d - 3) * (d * ρ ^ 2 - (d - 2))) ρ := by
  have h := (Real.hasDerivAt_rpow_const (p := d) (Or.inl hρ.ne')).sub (hasDerivAt_rpow_sub_two hρ d)
  rw [rpow_sub_one_eq_three hρ d] at h
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [eventually_gt_nhds hρ] with x hx
  simp only [Pi.sub_apply]
  unfold pressure freeEnergy
  rw [rpow_eq_mul_sq hx d]
  ring

/-- `ε′ = (d − 1)ρ^(d−3)(dρ² + (d − 2))`. -/
theorem hasDerivAt_mass {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (mass d) ((d - 1) * ρ ^ (d - 3) * (d * ρ ^ 2 + (d - 2))) ρ := by
  have h := ((Real.hasDerivAt_rpow_const (p := d) (Or.inl hρ.ne')).add (hasDerivAt_rpow_sub_two hρ d)).const_mul (d - 1)
  rw [rpow_sub_one_eq_three hρ d] at h
  exact h.congr_deriv (by ring)

/-- **`c_s² = (dρ² − (d − 2))/((d − 1)(dρ² + (d − 2)))`.** -/
theorem soundSq_eq (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    soundSq d ρ = (d * ρ ^ 2 - (d - 2)) / ((d - 1) * (d * ρ ^ 2 + (d - 2))) := by
  unfold soundSq
  rw [(hasDerivAt_pressure hρ).deriv, (hasDerivAt_mass hρ).deriv]
  have ha : 0 < ρ ^ (d - 3) := rpow_pos_of_pos hρ _
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d * ρ ^ 2 + (d - 2) := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg ρ)) (by linarith)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `tanh(η + log ρ) = (qρ² − 1)/(qρ² + 1)`. -/
theorem tanh_eta_add_log (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    tanh (rapidity (degree d) + Real.log ρ) = (degree d * ρ ^ 2 - 1) / (degree d * ρ ^ 2 + 1) := by
  have hq := degree_pos hd
  have hs : 0 < √(degree d) := Real.sqrt_pos.2 hq
  have e : rapidity (degree d) + Real.log ρ = Real.log (√(degree d) * ρ) := by
    rw [Real.log_mul hs.ne' hρ.ne', Real.log_sqrt hq.le, rapidity]
  rw [e, tanh_log (mul_pos hs hρ), mul_pow, Real.sq_sqrt hq.le]

/-- **`c_s² = tanh η · tanh(η + log ρ)`.** -/
theorem soundSq_tanh (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    soundSq d ρ = tanh (rapidity (degree d)) * tanh (rapidity (degree d) + Real.log ρ) := by
  rw [soundSq_eq hd hρ, tanh_eta hd, tanh_eta_add_log hd hρ, degree]
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  have h3 : 0 < d * ρ ^ 2 + (d - 2) := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg ρ)) (by linarith)
  have h4 : d / (d - 2) * ρ ^ 2 + 1 ≠ 0 := by
    rw [div_mul_eq_mul_div, div_add_one h2]
    exact div_ne_zero h3.ne' h2
  field_simp

/-- **On the rung of spectral parameter `s`, `c_s² = v(1) · v(s)`**: the photon point's speed times the body's. -/
theorem soundSq_s (hd : 2 < d) (s : ℝ) :
    soundSq d (degree d ^ (s - 1)) =
      YangMills.SurfaceGravity.velocity (degree d ^ (1 : ℝ)) (degree d ^ (1 - 1 : ℝ)) *
        YangMills.SurfaceGravity.velocity (degree d ^ s) (degree d ^ (1 - s)) := by
  have hq := degree_pos hd
  rw [soundSq_tanh hd (rpow_pos_of_pos hq _), Real.log_rpow hq, RH.ConfinedPeak.moves hq 1, RH.ConfinedPeak.moves hq s, rapidity]
  congr 2 <;> ring

/-- `c_s² = tanh² η` at the photon point. -/
theorem soundSq_photon (hd : 2 < d) : soundSq d 1 = tanh (rapidity (degree d)) ^ 2 := by
  rw [soundSq_tanh hd one_pos, Real.log_one, add_zero, sq]

/-- **At the photon point the sound speed is the photon point's speed**: `c_s = tanh η = 1/(d − 1)`. -/
theorem sound_speed_photon (hd : 2 < d) : √(soundSq d 1) = tanh (rapidity (degree d)) ∧ tanh (rapidity (degree d)) = 1 / (d - 1) := by
  refine ⟨?_, tanh_eta hd⟩
  rw [soundSq_photon hd, Real.sqrt_sq]
  rw [tanh_eta hd]
  exact div_nonneg zero_le_one (by linarith)

/-- **Sound stops at the Ramanujan edge**, `ρ = 1/√q`, where the two horizons meet. -/
theorem soundSq_edge (hd : 2 < d) : soundSq d (1 / √(degree d)) = 0 := by
  have hq := degree_pos hd
  have hs : 0 < √(degree d) := Real.sqrt_pos.2 hq
  have e : rapidity (degree d) + Real.log (1 / √(degree d)) = 0 := by
    rw [one_div, Real.log_inv, Real.log_sqrt hq.le, rapidity]; ring
  rw [soundSq_tanh hd (one_div_pos.2 hs), e, tanh_zero, mul_zero]

/-- **And on the line**: at `s = ½`, `c_s² = 0`. -/
theorem soundSq_line (hd : 2 < d) : soundSq d (degree d ^ (1 / 2 - 1 : ℝ)) = 0 := by
  have hq := degree_pos hd
  rw [soundSq_tanh hd (rpow_pos_of_pos hq _), Real.log_rpow hq, rapidity]
  rw [show Real.log (degree d) / 2 + (1 / 2 - 1) * Real.log (degree d) = 0 by ring, tanh_zero, mul_zero]

/-- **The sound speed is real exactly on the wells**: `c_s² > 0` iff the hole is a local minimum of its free energy. -/
theorem soundSq_pos_iff_well (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < soundSq d ρ ↔ IsLocalMin (offShell d (hecke d ρ)) ρ := by
  have h2 : 0 < d - 2 := by linarith
  have h3 : 0 < d * ρ ^ 2 + (d - 2) := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg ρ)) h2
  rw [RH.Hysteresis.isLocalMin_iff hd hρ, soundSq_eq hd hρ, div_pos_iff_of_pos_right (mul_pos (by linarith) h3), sub_pos, degree,
    div_mul_eq_mul_div, one_lt_div h2]

/-- **Hot, `c_s² → 1/(d − 1)`.** -/
theorem soundSq_tendsto (hd : 2 < d) : Tendsto (soundSq d) atTop (𝓝 (1 / (d - 1))) := by
  have h1 : d - 1 ≠ 0 := by linarith
  have h0 : d ≠ 0 := by linarith
  have hx : Tendsto (fun ρ : ℝ => (ρ ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlim : Tendsto (fun ρ : ℝ => (d - (d - 2) * (ρ ^ 2)⁻¹) / ((d - 1) * (d + (d - 2) * (ρ ^ 2)⁻¹))) atTop
      (𝓝 ((d - (d - 2) * 0) / ((d - 1) * (d + (d - 2) * 0)))) :=
    (tendsto_const_nhds.sub (hx.const_mul _)).div (tendsto_const_nhds.mul (tendsto_const_nhds.add (hx.const_mul _)))
      (by simpa using mul_ne_zero h1 h0)
  rw [show (d - (d - 2) * 0) / ((d - 1) * (d + (d - 2) * 0)) = 1 / (d - 1) by
    simp only [mul_zero, sub_zero, add_zero]; field_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [soundSq_eq hd hρ]
  have h2 : ρ ^ 2 ≠ 0 := by positivity
  have h3 : 0 < d * ρ ^ 2 + (d - 2) := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg ρ)) (by linarith)
  have h4 : d + (d - 2) * (ρ ^ 2)⁻¹ ≠ 0 := by
    rw [show d + (d - 2) * (ρ ^ 2)⁻¹ = (d * ρ ^ 2 + (d - 2)) / ρ ^ 2 by field_simp]
    exact div_ne_zero h3.ne' h2
  field_simp

/-- Hot, `c_s → 1/√(d − 1)`. -/
theorem sound_speed_hot (hd : 2 < d) : Tendsto (fun ρ => √(soundSq d ρ)) atTop (𝓝 (√(1 / (d - 1)))) :=
  (soundSq_tendsto hd).sqrt

/-- **The hole's sound speed.** For `d > 2`: `c_s² = tanh η · tanh(η + log ρ)`; on the rung `s` it is the photon point's speed times the
body's; at the photon point `c_s = tanh η = 1/(d − 1)`; it is `0` at the Ramanujan edge; it is positive exactly on the wells; and hot it
tends to `1/(d − 1)`. -/
theorem sound_speed (hd : 2 < d) :
    (∀ ρ, 0 < ρ → soundSq d ρ = tanh (rapidity (degree d)) * tanh (rapidity (degree d) + Real.log ρ)) ∧
      (∀ s : ℝ, soundSq d (degree d ^ (s - 1)) =
        YangMills.SurfaceGravity.velocity (degree d ^ (1 : ℝ)) (degree d ^ (1 - 1 : ℝ)) *
          YangMills.SurfaceGravity.velocity (degree d ^ s) (degree d ^ (1 - s))) ∧
      √(soundSq d 1) = tanh (rapidity (degree d)) ∧ tanh (rapidity (degree d)) = 1 / (d - 1) ∧
      soundSq d (1 / √(degree d)) = 0 ∧
      (∀ ρ, 0 < ρ → (0 < soundSq d ρ ↔ IsLocalMin (offShell d (hecke d ρ)) ρ)) ∧
      Tendsto (soundSq d) atTop (𝓝 (1 / (d - 1))) :=
  ⟨fun _ hρ => soundSq_tanh hd hρ, soundSq_s hd, (sound_speed_photon hd).1, tanh_eta hd, soundSq_edge hd,
    fun _ hρ => soundSq_pos_iff_well hd hρ, soundSq_tendsto hd⟩

/-- **In `AdS₅`**: the sound speed is `1/3` at the photon point and tends to `1/√3` hot. -/
theorem sound_speed_ads5 : √(soundSq 4 1) = 1 / 3 ∧ Tendsto (fun ρ => √(soundSq 4 ρ)) atTop (𝓝 (√(1 / 3))) := by
  refine ⟨?_, ?_⟩
  · rw [(sound_speed_photon (d := 4) (by norm_num)).1, (sound_speed_photon (d := 4) (by norm_num)).2]; norm_num
  · have h := sound_speed_hot (d := 4) (by norm_num)
    norm_num at h ⊢
    exact h

end RH.HotHole
