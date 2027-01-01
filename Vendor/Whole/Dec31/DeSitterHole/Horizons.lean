import Vendor.Whole.Dec31.DeSitterHole.Metric

/-!
# Two horizons, and the temperature of de Sitter space

The hole of `Metric.lean` in four dimensions, `F = 1 − 2M/r − H² r²`, `M > 0`, `H > 0`. It has an inner horizon, the hole's, and an outer one, the universe's.

* **`static_iff`**: there is room between them, a place with `F > 0`, exactly when `27 M² H² < 1`; and then `r = 3M` is such a place (`light_ring_inside`). The radius `3M` is where light circles a hole without spin.
* **`two_horizons`**: then there are two, `2M < r₁ < 3M < r₂ < 1/H`. **`factor`**: `r F = −H² (r − r₁)(r − r₂)(r + r₁ + r₂)`, so there are no others, and `F > 0` exactly between them (`pos_iff`).
* **`hole_is_hotter`**: the slope of `F` at the hole's horizon is larger than at the universe's. The two are never in balance.
* **`outer_temperature`**: seen from inside, a horizon where `F` falls to zero closes the circle of imaginary time without a tip exactly at `T = −F'(r₂)/4π`. It is `RH.GravityLaw.AdsHole.isTemperature_iff`, looked at in a mirror. **`deSitter_temperature`**: with no mass this is `T = H/2π`.

**What it teaches.** A positive `Λ` puts a ceiling on the mass of a hole, `M < 1/(√27 H)`, and the ceiling is where the circle of light at `3M` meets both horizons. An anti-de Sitter hole has no such ceiling (`RH.GravityLaw.AdsHole.lapse_pos`: one horizon, and `F > 0` for ever).

**Triviality check.** All of `static_iff` is `(x − 1)²(x + 2) ≥ 0`. The temperature is the condition that there is no cone, as in the tree's other holes; no field is quantised here, and the number a detector would count is not derived.

**Since 2027-01-01**: how things move in this metric, in `RH.ShrinkingPair` (`Jan01/ShrinkingPair/VacuumPush.lean`): light circles at `3M` (`light_circles`), and a circle is a free fall exactly when `(Ω² + H²) r³ = M` (`kepler_exact`).

**What is not here.** `27 M² H² = 1`, where the two horizons meet; spin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeSitterHole

open scoped Topology
open Filter MeasureTheory RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.AdsHole

/-- `F = 1 − 2M/r − H² r²`. -/
abbrev F4 (M H : ℝ) : ℝ → ℝ := lapseC 1 1 (2 * M) (H ^ 2)

theorem F4_mul (M H : ℝ) {r : ℝ} (hr : r ≠ 0) : r * F4 M H r = r - 2 * M - H ^ 2 * r ^ 3 := by
  unfold F4 lapseC; field_simp

theorem F4_pos_iff (M H : ℝ) {r : ℝ} (hr : 0 < r) : 0 < F4 M H r ↔ 0 < r - 2 * M - H ^ 2 * r ^ 3 := by
  rw [← F4_mul M H hr.ne']; exact (mul_pos_iff_of_pos_left hr).symm

theorem F4_zero_iff (M H : ℝ) {r : ℝ} (hr : r ≠ 0) : F4 M H r = 0 ↔ r - 2 * M - H ^ 2 * r ^ 3 = 0 := by
  rw [← F4_mul M H hr]; simp [hr]

section
variable {M H : ℝ} (hM : 0 < M) (hH : 0 < H)
include hM hH

/-- **Below the ceiling the circle of light lies between the horizons.** -/
theorem light_ring_inside (h : 27 * M ^ 2 * H ^ 2 < 1) : 0 < F4 M H (3 * M) := by
  rw [F4_pos_iff M H (by positivity)]
  nlinarith [mul_pos hM (sub_pos.2 h)]

/-- **There is room between the horizons exactly when `27 M² H² < 1`.** -/
theorem static_iff : (∃ r, 0 < r ∧ 0 < F4 M H r) ↔ 27 * M ^ 2 * H ^ 2 < 1 := by
  refine ⟨?_, fun h => ⟨3 * M, by positivity, light_ring_inside hM hH h⟩⟩
  rintro ⟨r, hr, h⟩
  rw [F4_pos_iff M H hr] at h
  have hu : 0 < H * r := by positivity
  have h1 : 2 * (M * H) < H * r - (H * r) ^ 3 := by nlinarith [mul_pos hH h]
  have hp : 0 < M * H := by positivity
  -- with `u = H r`: `27 (u − u³)² ≤ 4`
  have h2 : 27 * (H * r - (H * r) ^ 3) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (3 * (H * r) ^ 2 - 1)) (by nlinarith [sq_nonneg (H * r), h1, hp] : (0 : ℝ) ≤ 4 - 3 * (H * r) ^ 2)]
  have h3 : (2 * (M * H)) ^ 2 < (H * r - (H * r) ^ 3) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  nlinarith

/-- **Two horizons**, one on each side of the circle of light. -/
theorem two_horizons (h : 27 * M ^ 2 * H ^ 2 < 1) : ∃ r₁ r₂, 2 * M < r₁ ∧ r₁ < 3 * M ∧ 3 * M < r₂ ∧ r₂ < 1 / H ∧ F4 M H r₁ = 0 ∧ F4 M H r₂ = 0 := by
  have hc : Continuous fun r : ℝ => r - 2 * M - H ^ 2 * r ^ 3 := by fun_prop
  have a1 : (2 * M) - 2 * M - H ^ 2 * (2 * M) ^ 3 < 0 := by have : 0 < H ^ 2 * (2 * M) ^ 3 := by positivity
                                                            linarith
  have a2 : 0 < (3 * M) - 2 * M - H ^ 2 * (3 * M) ^ 3 := (F4_pos_iff M H (by positivity)).1 (light_ring_inside hM hH h)
  have a3 : 1 / H - 2 * M - H ^ 2 * (1 / H) ^ 3 < 0 := by
    have : H ^ 2 * (1 / H) ^ 3 = 1 / H := by field_simp
    rw [this]; linarith
  have a4 : 3 * M < 1 / H := by
    rw [lt_div_iff₀ hH]
    have : (3 * M * H) ^ 2 < 1 := by nlinarith [sq_nonneg (M * H)]
    nlinarith [mul_pos hM hH]
  obtain ⟨r₁, ⟨b1, b2⟩, e1⟩ := intermediate_value_Ioo (by linarith : 2 * M ≤ 3 * M) hc.continuousOn ⟨a1, a2⟩
  obtain ⟨r₂, ⟨b3, b4⟩, e2⟩ := intermediate_value_Ioo' a4.le hc.continuousOn ⟨a3, a2⟩
  exact ⟨r₁, r₂, b1, b2, b3, b4, (F4_zero_iff M H (by linarith : 0 < r₁).ne').2 e1, (F4_zero_iff M H (by linarith : 0 < r₂).ne').2 e2⟩

end

section
variable {M H r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (e1 : F4 M H r₁ = 0) (e2 : F4 M H r₂ = 0)
include h1 h12 e1 e2

theorem radii : H ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 1 ∧ 2 * M = H ^ 2 * (r₁ * r₂ * (r₁ + r₂)) := by
  rw [F4_zero_iff M H h1.ne'] at e1
  rw [F4_zero_iff M H (h1.trans h12).ne'] at e2
  have d : r₂ - r₁ ≠ 0 := (sub_pos.2 h12).ne'
  have a : H ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 1 := by
    apply mul_left_cancel₀ d
    linear_combination e1 - e2
  exact ⟨a, by linear_combination (-1 : ℝ) * e1 - r₁ * a⟩

/-- **There are no other horizons.** -/
theorem factor (r : ℝ) : r - 2 * M - H ^ 2 * r ^ 3 = -(H ^ 2 * ((r - r₁) * (r - r₂) * (r + r₁ + r₂))) := by
  obtain ⟨a, b⟩ := radii h1 h12 e1 e2
  linear_combination (-r) * a - b

/-- **`F > 0` exactly between the two.** -/
theorem pos_iff (hH : H ≠ 0) {r : ℝ} (hr : 0 < r) : 0 < F4 M H r ↔ r₁ < r ∧ r < r₂ := by
  rw [F4_pos_iff M H hr, factor h1 h12 e1 e2 r]
  have hs : 0 < H ^ 2 * (r + r₁ + r₂) := by have := h1.trans h12; positivity
  rw [show -(H ^ 2 * ((r - r₁) * (r - r₂) * (r + r₁ + r₂))) = H ^ 2 * (r + r₁ + r₂) * ((r - r₁) * (r₂ - r)) by ring, mul_pos_iff_of_pos_left hs, mul_pos_iff]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨a, b⟩
    exact Or.inl ⟨by linarith, by linarith⟩

theorem slopes : deriv (F4 M H) r₁ = H ^ 2 * (r₂ - r₁) * (2 + r₂ / r₁) ∧ deriv (F4 M H) r₂ = -(H ^ 2 * (r₂ - r₁) * (2 + r₁ / r₂)) := by
  have h2 := h1.trans h12
  obtain ⟨-, b⟩ := radii h1 h12 e1 e2
  constructor
  · rw [deriv_lapseC _ _ _ h1.ne', b]; field_simp; push_cast; ring
  · rw [deriv_lapseC _ _ _ h2.ne', b]; field_simp; push_cast; ring

/-- **The hole is hotter than the universe round it.** -/
theorem hole_is_hotter (hH : H ≠ 0) : 0 < -deriv (F4 M H) r₂ ∧ -deriv (F4 M H) r₂ < deriv (F4 M H) r₁ := by
  have h2 := h1.trans h12
  obtain ⟨s1, s2⟩ := slopes h1 h12 e1 e2
  have d := sub_pos.2 h12
  have a : r₁ / r₂ < r₂ / r₁ := by rw [div_lt_div_iff₀ h2 h1]; nlinarith
  rw [s1, s2, neg_neg]
  exact ⟨by positivity, mul_lt_mul_of_pos_left (by linarith) (by positivity)⟩

end

/-! ## The temperature of a horizon seen from inside -/

/-- `T` is the temperature at a horizon `rc` for those inside it: with imaginary time of period `1/T` the circles round it close without a tip. `IsTemperature` of the tree, from the other side. -/
def IsInnerTemperature {n : ℕ} (g : MetricField (n + 3)) (k rc T : ℝ) : Prop :=
  0 < T ∧ ∀ x : Fin (n + 1) → ℝ, 1 + k / 4 * ∑ i, x i ^ 2 ≠ 0 →
    Tendsto (fun r => T⁻¹ * √(g (pt 0 r x) 0 0) / ∫ s in r..rc, √(g (pt 0 s x) 1 1)) (𝓝[<] rc) (𝓝 (2 * Real.pi))

theorem flip_tendsto (c : ℝ) : Tendsto (fun r : ℝ => 2 * c - r) (𝓝[>] c) (𝓝[<] c) ∧ Tendsto (fun r : ℝ => 2 * c - r) (𝓝[<] c) (𝓝[>] c) := by
  have h : Tendsto (fun r : ℝ => 2 * c - r) (𝓝 c) (𝓝 c) := by
    have : Continuous fun r : ℝ => 2 * c - r := by fun_prop
    simpa [two_mul] using this.tendsto c
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : c < r := hr
    show 2 * c - r < c; linarith
  · refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : r < c := hr
    show c < 2 * c - r; linarith

theorem mirror_iff {n : ℕ} (k : ℝ) (F : ℝ → ℝ) (rc T : ℝ) : IsInnerTemperature (stat (n := n) 1 k F) k rc T ↔ IsTemperature (stat (n := n) 1 k fun r => F (2 * rc - r)) k rc T := by
  have e0 : ∀ (G : ℝ → ℝ) (r : ℝ) (x : Fin (n + 1) → ℝ), stat (n := n) 1 k G (pt 0 r x) 0 0 = G r := fun G r x => by simp [stat_apply, statDiag]
  have e1 : ∀ (G : ℝ → ℝ) (r : ℝ) (x : Fin (n + 1) → ℝ), stat (n := n) 1 k G (pt 0 r x) 1 1 = (G r)⁻¹ := fun G r x => by simp [stat_apply, statDiag_one]
  have sub : ∀ r, ∫ s in rc..r, √((F (2 * rc - s))⁻¹) = ∫ s in (2 * rc - r)..rc, √((F s)⁻¹) := fun r => by
    rw [intervalIntegral.integral_comp_sub_left (fun s => √((F s)⁻¹)) (2 * rc)]
    congr 1; ring
  unfold IsInnerTemperature IsTemperature
  simp only [e0, e1]
  refine and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  constructor <;> intro h
  · refine (h.comp (flip_tendsto rc).1).congr fun r => ?_
    simp only [Function.comp_apply, sub]
  · refine (h.comp (flip_tendsto rc).2).congr fun r => ?_
    simp only [Function.comp_apply, sub]
    rw [show 2 * rc - (2 * rc - r) = r by ring]

/-- **The temperature of a horizon where `F` falls to zero is `−F'/4π`.** -/
theorem outer_temperature {n : ℕ} {k : ℝ} {F : ℝ → ℝ} {rc : ℝ} (hF : ContDiffAt ℝ 2 F rc) (h0 : F rc = 0) (h1 : deriv F rc < 0) (T : ℝ) :
    IsInnerTemperature (stat (n := n) 1 k F) k rc T ↔ T = -deriv F rc / (4 * Real.pi) := by
  have a : 2 * rc - rc = rc := by ring
  have hd : deriv (fun r => F (2 * rc - r)) rc = -deriv F rc := by rw [deriv_comp_const_sub, a]
  have hG : ContDiffAt ℝ 2 (fun r => F (2 * rc - r)) rc := by
    have : ContDiffAt ℝ 2 (fun r : ℝ => 2 * rc - r) rc := by fun_prop
    exact ContDiffAt.comp rc (by rw [a]; exact hF) this
  rw [mirror_iff, isTemperature_iff hG (by simpa [a] using h0) (by rw [hd]; linarith), hd]

/-- **The temperature of de Sitter space is `H/2π`.** -/
theorem deSitter_temperature {H : ℝ} (hH : 0 < H) (T : ℝ) : IsInnerTemperature (stat (n := 1) 1 1 (F4 0 H)) 1 (1 / H) T ↔ T = H / (2 * Real.pi) := by
  have r0 : 1 / H ≠ 0 := by positivity
  have d : deriv (F4 0 H) (1 / H) = -(2 * H) := by rw [deriv_lapseC _ _ _ r0]; field_simp; push_cast; ring
  have z : F4 0 H (1 / H) = 0 := by rw [F4_zero_iff 0 H r0]; field_simp; ring
  rw [outer_temperature (contDiffAt_lapseC _ _ _ r0) z (by rw [d]; linarith), d]
  constructor <;> intro h <;> rw [h] <;> ring

end RH.DeSitterHole
