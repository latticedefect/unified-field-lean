import Vendor.Whole.Dec30.ConfinedPeak.ConfinedPeak

/-!
# The hot hole's equation of state is the photon's speed: `p/ε → tanh η = 1/(d − 1)`

Tom, 2026-12-30: "so the photon moving at 1/3 is the heat speed?"; then "Derive it from the hole. Prove the large hole's p/ε tends to
1/(d − 1) when hot, and join it to tanh η".

The Schwarzschild hole of `AdS_{d+1}` with horizon radius `ρR` has, in the units of
`RH.HorizonFreeEnergy.offShell_mass_sub_heat_entropy`, mass `M = (d − 1)(ρ^d + ρ^(d−2))`, temperature times entropy
`TS = heat · ρ^(d−1)` (`4πRT = heat = dρ + (d − 2)/ρ`), and free energy `F = ρ^(d−2)(1 − ρ²)` (`RH.HorizonHecke.freeEnergy`). Read on
the boundary per unit volume, the energy density is `ε = M` and the pressure `p = −F` (`mass`, `pressure`; `eos = p/ε`).

* `mass_sub_heat`: `M − TS = F`, so `ε + p = Ts`: the three are one thermodynamics in one set of units.
* **`eos_eq`**, **`eos_tanh`**: `p/ε = (ρ² − 1)/((d − 1)(ρ² + 1)) = tanh(log ρ)/(d − 1)`.
* **`tanh_eta`**: the vacuum's boost `η = ½ log q` (`RH.BoostRotation.rapidity`, `q = d/(d − 2)`) has `tanh η = 1/(d − 1)`.
* **`eos_eq_tanh_mul`**: `p/ε = tanh η · tanh(log ρ)`: the equation of state is the vacuum's velocity times the horizon's own.
* `eos_hawkingPage`, `eos_pos_iff`, `eos_lt`: `p = 0` at the Hawking–Page radius `ρ = 1`, positive exactly beyond it, and always
  below `1/(d − 1)`.
* **`eos_tendsto`**, **`eos_hot`**: as the hole grows, and as the temperature rises along the large hole
  (`RH.Hysteresis.large`), `p/ε → 1/(d − 1)`: the conformal value, `ε = (d − 1)p`.
* **`stefan_boltzmann`**: `p/heat^d → d^(−d)`: the hot hole's pressure grows as `T^d`, which is why `ε = (d − 1)p`.
* `eos_s`: on the rung of spectral parameter `s` (`ρ = q^(s−1)`), `p/ε = tanh η · tanh((s − 1) log q)`.
* **`photon_speed`**: the two rays `q` and `1` of the photon point `s = 1` move at `tanh η` (`RH.ConfinedPeak.moves`).
* **`hot_hole_is_photon_speed`**: the hot hole's `p/ε` tends to the photon point's speed `tanh η = 1/(d − 1)`; in `AdS₅`, `1/3`
  (`hot_hole_ads5`).

**What it teaches.** The `1/3` of the photon point is the equation of state of light: a gas of radiation in `3 + 1` dimensions has
pressure a third of its energy (hot, sound and heat move at the relativistic `1/√3`). It is also the hole's sound speed at the photon
point itself (`SoundSpeed.lean`). The hole carries that number in its rapidity:
`tanh η = (q − 1)/(q + 1)` with `q = d/(d − 2)` is `1/(d − 1)`, the conformal `p/ε` in every dimension, and the hole's own `p/ε` is
`tanh η · tanh(log ρ)`. At the photon point itself (`ρ = 1`) the hole has no pressure; the conformal value is reached only as the
hole gets hot and its pressure grows as `T^d`. So the photon's speed in the two-ray dictionary is the equation of state of the
hot hole, the plasma on the boundary.

**Triviality check.** `tanh_eta` is the algebra `(q − 1)/(q + 1) = 1/(d − 1)` (the note of `RH.JitterbugPhase.edge_dim`), and
`eos_eq` is a ratio of the tree's two closed forms. What the join adds: that the hole's thermodynamics in the tree's units gives an
equation of state at all (`mass_sub_heat`), that it factors as the product of the two rapidities, that its hot limit is the photon
point's speed, and the `T^d` law behind it. The reading of `−F` and `M` as the pressure and energy density of a plasma on the boundary
is the standard one for a large hole (an extensive system, `F = −pV`); for a hole comparable to the AdS radius it is a definition.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HotHole

open Real Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy RH.BoostRotation

variable {d : ℝ}

/-- **The mass of the hole**, in the units of `offShell_mass_sub_heat_entropy`: `M = (d − 1)(ρ^d + ρ^(d−2))`. -/
def mass (d ρ : ℝ) : ℝ := (d - 1) * (ρ ^ d + ρ ^ (d - 2))

/-- **Its pressure** on the boundary: `p = −F`, in the same units. -/
def pressure (d ρ : ℝ) : ℝ := -freeEnergy d ρ

/-- **The equation of state** `w = p/ε`. -/
def eos (d ρ : ℝ) : ℝ := pressure d ρ / mass d ρ

/-- `M − TS = F` with `TS = heat · ρ^(d−1)`. -/
theorem mass_sub_heat (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : mass d ρ - heat d ρ * ρ ^ (d - 1) = freeEnergy d ρ := by
  have _h2 : d - 2 ≠ 0 := by linarith
  unfold mass heat freeEnergy
  rw [rpow_eq_mul_sq hρ d, rpow_sub_one_eq hρ d]
  field_simp
  ring

theorem mass_pos (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 0 < mass d ρ :=
  mul_pos (by linarith) (add_pos (rpow_pos_of_pos hρ _) (rpow_pos_of_pos hρ _))

/-- **`p/ε = (ρ² − 1)/((d − 1)(ρ² + 1))`.** -/
theorem eos_eq (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : eos d ρ = (ρ ^ 2 - 1) / ((d - 1) * (ρ ^ 2 + 1)) := by
  have ha : 0 < ρ ^ (d - 2) := rpow_pos_of_pos hρ _
  have hM := mass_pos hd hρ
  unfold eos pressure
  unfold mass at hM ⊢
  unfold freeEnergy
  rw [rpow_eq_mul_sq hρ d] at hM ⊢
  rw [div_eq_div_iff hM.ne' (mul_pos (by linarith) (by positivity)).ne']
  ring

theorem tanh_log {ρ : ℝ} (hρ : 0 < ρ) : tanh (Real.log ρ) = (ρ ^ 2 - 1) / (ρ ^ 2 + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, exp_log hρ]
  have : ρ ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- **`p/ε = tanh(log ρ)/(d − 1)`.** -/
theorem eos_tanh (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : eos d ρ = tanh (Real.log ρ) / (d - 1) := by
  have h1 : d - 1 ≠ 0 := by linarith
  have h2 : ρ ^ 2 + 1 ≠ 0 := by positivity
  rw [eos_eq hd hρ, tanh_log hρ]
  field_simp

/-- **The vacuum's boost has `tanh η = 1/(d − 1)`.** -/
theorem tanh_eta (hd : 2 < d) : tanh (rapidity (degree d)) = 1 / (d - 1) := by
  rw [tanh_rapidity (degree_pos hd), degree]
  have h1 : d - 2 ≠ 0 := by linarith
  have h2 : d - 1 ≠ 0 := by linarith
  have h3 : d + (d - 2) ≠ 0 := by linarith
  rw [div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1, div_eq_div_iff h3 h2]
  ring

/-- **The equation of state is the vacuum's velocity times the horizon's own**: `p/ε = tanh η · tanh(log ρ)`. -/
theorem eos_eq_tanh_mul (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    eos d ρ = tanh (rapidity (degree d)) * tanh (Real.log ρ) := by
  rw [eos_tanh hd hρ, tanh_eta hd]
  ring

theorem eos_hawkingPage (hd : 2 < d) : eos d 1 = 0 := by
  rw [eos_eq hd one_pos]; norm_num

theorem eos_pos_iff (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 0 < eos d ρ ↔ 1 < ρ := by
  rw [eos_eq hd hρ, div_pos_iff_of_pos_right (mul_pos (by linarith) (by positivity))]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem eos_lt (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : eos d ρ < 1 / (d - 1) := by
  rw [eos_tanh hd hρ]
  exact div_lt_div_of_pos_right (tanh_lt_one _) (by linarith)

/-- **As the hole grows, `p/ε → 1/(d − 1)`.** -/
theorem eos_tendsto (hd : 2 < d) : Tendsto (eos d) atTop (𝓝 (1 / (d - 1))) := by
  have h1 : d - 1 ≠ 0 := by linarith
  have hx : Tendsto (fun ρ : ℝ => (ρ ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlim : Tendsto (fun ρ : ℝ => (1 - (ρ ^ 2)⁻¹) / ((d - 1) * (1 + (ρ ^ 2)⁻¹))) atTop
      (𝓝 ((1 - 0) / ((d - 1) * (1 + 0)))) :=
    (tendsto_const_nhds.sub hx).div (tendsto_const_nhds.mul (tendsto_const_nhds.add hx)) (by simpa using h1)
  rw [show (1 - 0) / ((d - 1) * (1 + 0)) = 1 / (d - 1) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [eos_eq hd hρ]
  have h2 : ρ ^ 2 ≠ 0 := by positivity
  field_simp

/-- **As the temperature rises along the large hole, `p/ε → 1/(d − 1)`.** -/
theorem eos_hot (hd : 2 < d) : Tendsto (fun lam => eos d (RH.Hysteresis.large d lam)) atTop (𝓝 (1 / (d - 1))) := by
  have hq := degree_pos hd
  have h : Tendsto (fun lam : ℝ => lam / (2 * degree d)) atTop atTop := tendsto_id.atTop_div_const (by positivity)
  refine (eos_tendsto hd).comp (tendsto_atTop_mono (fun lam => ?_) h)
  unfold RH.Hysteresis.large
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith [Real.sqrt_nonneg (lam ^ 2 - 4 * degree d)]

/-- **The hot hole's pressure grows as `T^d`**: `p/heat^d → d^(−d)`. -/
theorem stefan_boltzmann (hd : 2 < d) : Tendsto (fun ρ => pressure d ρ / heat d ρ ^ d) atTop (𝓝 (1 / d ^ d)) := by
  have hx : Tendsto (fun ρ : ℝ => (ρ ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hbase : Tendsto (fun ρ : ℝ => d + (d - 2) * (ρ ^ 2)⁻¹) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.add (hx.const_mul (d - 2))
  have hpow : Tendsto (fun ρ : ℝ => (d + (d - 2) * (ρ ^ 2)⁻¹) ^ d) atTop (𝓝 (d ^ d)) :=
    hbase.rpow_const (Or.inr (by linarith))
  have hlim : Tendsto (fun ρ : ℝ => (1 - (ρ ^ 2)⁻¹) / (d + (d - 2) * (ρ ^ 2)⁻¹) ^ d) atTop (𝓝 ((1 - 0) / d ^ d)) :=
    (tendsto_const_nhds.sub hx).div hpow (rpow_pos_of_pos (by linarith) d).ne'
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have hb : 0 < d + (d - 2) * (ρ ^ 2)⁻¹ := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity))
  have hheat : heat d ρ = ρ * (d + (d - 2) * (ρ ^ 2)⁻¹) := by
    unfold heat
    field_simp
  have ha : 0 < ρ ^ (d - 2) := rpow_pos_of_pos hρ _
  have hc : 0 < (d + (d - 2) * (ρ ^ 2)⁻¹) ^ d := rpow_pos_of_pos hb _
  rw [hheat, Real.mul_rpow hρ.le hb.le, rpow_eq_mul_sq hρ d]
  unfold pressure freeEnergy
  have h2 : ρ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- On the rung of spectral parameter `s`, `ρ = q^(s−1)`: `p/ε = tanh η · tanh((s − 1) log q)`. -/
theorem eos_s (hd : 2 < d) (s : ℝ) :
    eos d (degree d ^ (s - 1)) = tanh (rapidity (degree d)) * tanh ((s - 1) * Real.log (degree d)) := by
  have hq := degree_pos hd
  rw [eos_eq_tanh_mul hd (rpow_pos_of_pos hq _), Real.log_rpow hq]

/-- **The photon point's speed**: the rays `q = q^1` and `1 = q^0` of `s = 1` move at `tanh η`. -/
theorem photon_speed (hd : 2 < d) :
    YangMills.SurfaceGravity.velocity (degree d ^ (1 : ℝ)) (degree d ^ (1 - 1 : ℝ)) = tanh (rapidity (degree d)) := by
  rw [RH.ConfinedPeak.moves (degree_pos hd) 1, rapidity]
  congr 1
  ring

/-- **The hot hole's equation of state is the photon point's speed.** For `d > 2`: `p/ε = tanh η · tanh(log ρ)`, `tanh η = 1/(d − 1)`,
`p/ε` tends to `tanh η` as the hole grows and as the temperature rises along the large hole, it is `0` at Hawking–Page, and
`tanh η` is the speed of the photon point's two rays. -/
theorem hot_hole_is_photon_speed (hd : 2 < d) :
    (∀ ρ, 0 < ρ → eos d ρ = tanh (rapidity (degree d)) * tanh (Real.log ρ)) ∧ tanh (rapidity (degree d)) = 1 / (d - 1) ∧
      Tendsto (eos d) atTop (𝓝 (tanh (rapidity (degree d)))) ∧
      Tendsto (fun lam => eos d (RH.Hysteresis.large d lam)) atTop (𝓝 (tanh (rapidity (degree d)))) ∧
      eos d 1 = 0 ∧
      YangMills.SurfaceGravity.velocity (degree d ^ (1 : ℝ)) (degree d ^ (1 - 1 : ℝ)) = tanh (rapidity (degree d)) := by
  refine ⟨fun ρ hρ => eos_eq_tanh_mul hd hρ, tanh_eta hd, ?_, ?_, eos_hawkingPage hd, photon_speed hd⟩
  · rw [tanh_eta hd]; exact eos_tendsto hd
  · rw [tanh_eta hd]; exact eos_hot hd

/-- **In `AdS₅`** (`d = 4`, `q = 2`): `p/ε → 1/3 = tanh(½ log 2)`, light's equation of state in `3 + 1` dimensions. -/
theorem hot_hole_ads5 : Tendsto (eos 4) atTop (𝓝 (1 / 3)) ∧ tanh (rapidity (degree 4)) = 1 / 3 := by
  refine ⟨?_, ?_⟩
  · have h := eos_tendsto (d := 4) (by norm_num)
    norm_num at h ⊢
    exact h
  · rw [degree_four]; exact tanh_rapidity_two

end RH.HotHole
