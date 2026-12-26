import Vendor.Whole.Dec25.HoleComplexTime.Temperature
import Vendor.Whole.Dec25.HalphenFlow.ModularUniverse
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The complex time of a spinning hole

Tom, 2026-12-25: "time is complex spiral bulk spin direction", "keep chasing this, do the complex time for the holes".

A hole has two rates at its horizon: it turns at `Ω`, and light leaves it at `κ`, its temperature (`Temperature.lean`). In complex time the first repeats along the real axis and the
second along the imaginary axis.

* `spin_shift_iff`, `heat_shift_iff`: `e^{iΩs} = 1` exactly for `s ∈ (2π/Ω)ℤ`, `e^{κs} = 1` exactly for `s ∈ (2πi/κ)ℤ`. `clock_shift_iff`: the two coordinates that pass smoothly through the
  horizon, `ρe^{±κs}`, return exactly after the imaginary period.
* **`one_shift_all_planes`**: one imaginary step of time `iβ` with the turn `iβΩᵢ` of every plane multiplies a wave by `e^{β(ω − Σ mᵢΩᵢ)}`: Boltzmann's factor, with the rates of rotation as chemical
  potentials. The same `β` serves all the planes. `corotating_iff`: only a wave that turns with the hole is unchanged.
* **One complex period.** Near the horizon light goes out along the spiral `ρ e^{(κ + iΩ)s}` (`ray`). `ray_shift_iff`: in complex time it returns exactly after the multiples of `2πi/(κ + iΩ)`.
  **`kerr_complex_period`**: for Kerr that period is `4πr₊ (sin θ + i cos θ)`, `sin θ = a/M`. Without spin it is imaginary, the period of heat; at full spin it is real, a period of time
  (`period_no_spin`, `period_full_spin`). **The spin turns the imaginary period of heat into a real period of time.** `inner_period`: at the inner horizon it has the same direction, and the length `4πr₋`.
* **The lattice.** `timeLattice`: the shifts by both periods, `(2π/Ω)(ℤ + ℤτ)` with `τ = iΩ/κ` (`mem_timeLattice_iff`). `spin_heat_dual`: `τ ↦ −1/τ` exchanges the spin and the heat. For Kerr
  `Ω/κ = a/√(M² − a²)` at both horizons (`kerr_ratio`); `equal_rates_iff`: the two are equal, `τ = i`, exactly when `M² = 2a²`; `golden_ratio_hole`: for the golden hole `τ = 2i`;
  `prime_ratio`: for the hole of a prime `q`, `Ω/κ = 1/sinh η`, `η = ½ log q`.
* **`every_point`**: every point of the imaginary axis is the `τ` of a Kerr hole. **`hole_of_universe`**: so at each moment a modular universe (`HalphenFlow`) has the point of a hole, and its shape is
  `λ` there. `height_strictAnti`: as the universe runs down, its hole turns slower against its heat.
* **The same at every size, in steps.** `ray_turn`: after one turn the spiral is itself, larger by `e^{2πκ/Ω}`. `turn_is_nome`: the inverse of that step is `q = e^{2πiτ'}` at the dual point `τ' = −1/τ`.
  `every_step_occurs`: every step `s > 1` is that of a hole.

**Triviality check.** The periods are those of the exponential. `kerr_complex_period` rests on the tree's `complex_surface_gravity`; the reading of the angle as heat turned into time is new here and is
exact. `every_point` is a choice of `a/M`; `hole_of_universe` matches two families that both run over the imaginary axis. No map from a universe to a hole that respects any dynamics is known, and the
sharing of `τ` is an analogy until there is one.

What is not here: that fields must be smooth at the horizon, from which physics takes the period; the metric in imaginary time, which for a spinning hole is complex; a lattice for two or more planes with
different rates; any statement on quantum gravity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.KerrComplexTime RH.HalphenFlow
open scoped Real

variable {n : ℕ}

theorem two_pi_I_ne : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero

/-! ## 1. Two periods -/

/-- The angle returns after the multiples of the real period `2π/Ω`. -/
theorem spin_shift_iff {w : ℝ} (hw : w ≠ 0) (s : ℂ) : Complex.exp (Complex.I * w * s) = 1 ↔ ∃ k : ℤ, s = k * (2 * π / w) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h)
  · rw [h]; field_simp

/-- The horizon's own scale returns after the multiples of the imaginary period `2πi/κ`. -/
theorem heat_shift_iff {k : ℝ} (hk : k ≠ 0) (s : ℂ) : Complex.exp (k * s) = 1 ↔ ∃ j : ℤ, s = j * (2 * π / k * Complex.I) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp; linear_combination h
  · rw [h]; field_simp

/-- The two coordinates that pass smoothly through a horizon of surface gravity `κ`, at the proper distance `ρ`: `(ρe^{κs}, ρe^{−κs})`. -/
def clock (k ρ : ℝ) (s : ℂ) : ℂ × ℂ := (ρ * Complex.exp (k * s), ρ * Complex.exp (-(k * s)))

/-- **They return exactly after the imaginary period `2πi/κ`.** -/
theorem clock_shift_iff {k ρ : ℝ} (hk : k ≠ 0) (hρ : ρ ≠ 0) (s : ℂ) :
    (∀ t, clock k ρ (t + s) = clock k ρ t) ↔ ∃ j : ℤ, s = j * (2 * π / k * Complex.I) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  rw [← heat_shift_iff hk]
  constructor
  · intro h
    have h1 := congrArg Prod.fst (h 0)
    simp only [clock, zero_add, mul_zero, Complex.exp_zero, mul_one] at h1
    exact mul_left_cancel₀ hρ' (by rw [h1, mul_one])
  · intro h t
    refine Prod.ext ?_ ?_
    · simp only [clock]
      rw [mul_add, Complex.exp_add, h, mul_one]
    · simp only [clock]
      rw [mul_add, neg_add, Complex.exp_add, Complex.exp_neg (k * s), h, inv_one, mul_one]

/-! ## 2. One step of imaginary time for all the planes -/

/-- A wave of frequency `ω` and winding numbers `mᵢ`, at complex angles and complex time. -/
def wave (ω : ℝ) (m : Fin n → ℤ) (f : Fin n → ℂ) (s : ℂ) : ℂ := Complex.exp (-(Complex.I * ω * s) + Complex.I * ∑ i, m i * f i)

/-- **One imaginary step for all the planes**: time by `iβ` and each angle by `iβΩᵢ` multiply the wave by Boltzmann's factor `e^{β(ω − Σ mᵢΩᵢ)}`. -/
theorem one_shift_all_planes (ω b : ℝ) (m : Fin n → ℤ) (Ω : Fin n → ℝ) (f : Fin n → ℂ) (s : ℂ) :
    wave ω m (fun i => f i + Complex.I * b * Ω i) (s + Complex.I * b) = (Real.exp (b * (ω - ∑ i, m i * Ω i)) : ℂ) * wave ω m f s := by
  have e : ∑ i, (m i : ℂ) * (f i + Complex.I * b * Ω i) = ∑ i, (m i : ℂ) * f i + Complex.I * b * ((∑ i, (m i : ℝ) * Ω i : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold wave
  rw [e, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-(b : ℂ) * ω + b * ∑ i, (m i : ℂ) * Ω i) * Complex.I_sq

/-- **Only a wave that turns with the hole is unchanged**: `ω = Σ mᵢΩᵢ`. -/
theorem corotating_iff {ω b : ℝ} (hb : b ≠ 0) (m : Fin n → ℤ) (Ω : Fin n → ℝ) :
    Real.exp (b * (ω - ∑ i, m i * Ω i)) = 1 ↔ ω = ∑ i, m i * Ω i := by
  rw [Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hb, sub_eq_zero]

/-! ## 3. The spiral and its one complex period -/

/-- Light on its way out near the horizon, in one plane: proper distance `ρe^{κs}`, angle `Ωs`, together `ρ e^{(κ + iΩ)s}`. -/
def ray (k w ρ : ℝ) (s : ℂ) : ℂ := ρ * Complex.exp ((k + Complex.I * w) * s)

theorem rate_ne {k w : ℝ} (hk : k ≠ 0) : (k : ℂ) + Complex.I * w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hk this

/-- **In complex time the spiral returns exactly after the multiples of one complex period** `2πi/(κ + iΩ)`. -/
theorem ray_shift_iff {k w ρ : ℝ} (hk : k ≠ 0) (hρ : ρ ≠ 0) (s : ℂ) :
    (∀ t, ray k w ρ (t + s) = ray k w ρ t) ↔ ∃ j : ℤ, s = j * (2 * π * Complex.I / (k + Complex.I * w)) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hr := rate_ne (w := w) hk
  have e : (∀ t, ray k w ρ (t + s) = ray k w ρ t) ↔ Complex.exp ((k + Complex.I * w) * s) = 1 := by
    constructor
    · intro h
      have h1 := h 0
      simp only [ray, zero_add, mul_zero, Complex.exp_zero, mul_one] at h1
      exact mul_left_cancel₀ hρ' (by rw [h1, mul_one])
    · intro h t
      rw [ray, ray, mul_add, Complex.exp_add, h, mul_one]
  rw [e, Complex.exp_eq_one_iff]
  refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
  · rw [mul_div_assoc', eq_div_iff hr]; linear_combination h
  · rw [h, mul_div_assoc', mul_div_cancel₀ _ hr]

/-- **After one turn the spiral is itself, larger by `e^{2πκ/Ω}`.** -/
theorem ray_turn {k w : ℝ} (hw : w ≠ 0) (ρ : ℝ) (t : ℂ) : ray k w ρ (t + (2 * π / w : ℝ)) = (Real.exp (2 * π * k / w) : ℂ) * ray k w ρ t := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have e : ((k : ℂ) + Complex.I * w) * (t + (2 * π / w : ℝ)) = ((2 * π * k / w : ℝ) : ℂ) + (k + Complex.I * w) * t + 2 * π * Complex.I := by
    push_cast; field_simp; ring
  rw [ray, ray, e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, Complex.ofReal_exp]
  ring

/-! ## 4. Kerr: the spin turns heat into time -/

variable {M a : ℝ}

theorem period_of_rate {z r M D a : ℂ} (hz : z * (2 * r) = (D + Complex.I * a) / M) (hr : r ≠ 0) (hM : M ≠ 0) (h : D ^ 2 + a ^ 2 = M ^ 2) :
    2 * π * Complex.I / z = 4 * π * r * (a / M + Complex.I * (D / M)) := by
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, div_eq_zero_iff, or_iff_left hM] at hz
    have : D ^ 2 + a ^ 2 = 0 := by linear_combination (D - Complex.I * a) * hz + a ^ 2 * Complex.I_sq
    rw [this] at h
    exact pow_ne_zero 2 hM h.symm
  have hz' : z * (2 * r) * M = D + Complex.I * a := by rw [hz]; field_simp
  rw [div_eq_iff h0]
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  refine mul_left_cancel₀ hM2 ?_
  have e : M ^ 2 * (4 * π * r * (a / M + Complex.I * (D / M)) * z) = 2 * π * (a + Complex.I * D) * (z * (2 * r) * M) := by
    field_simp; ring
  rw [e, hz']
  linear_combination (-2 * π * Complex.I) * h - (2 * π * a * D) * Complex.I_sq

/-- **The complex period of a Kerr hole**: `2πi/(κ₊ + iΩ₊) = 4πr₊ (a/M + i √(M² − a²)/M)`. Its length is `4πr₊`, and its angle from the imaginary axis is `θ` with `sin θ = a/M`. -/
theorem kerr_complex_period (h : a < M) (ha : 0 < a) :
    2 * π * Complex.I / ((kp M a : ℂ) + Complex.I * omp M a) = 4 * π * rp M a * ((a : ℂ) / M + Complex.I * ((D M a : ℂ) / M)) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (ha.trans h).ne'
  have hr : (rp M a : ℂ) ≠ 0 := by exact_mod_cast ((rm_pos h ha).trans (rp_gt_rm h ha)).ne'
  have hD : ((D M a : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2 = (M : ℂ) ^ 2 := by
    have := D_sq h.le ha.le
    exact_mod_cast (by linarith : D M a ^ 2 + a ^ 2 = M ^ 2)
  exact period_of_rate (complex_surface_gravity h ha).1 hr hM hD

/-- **At the inner horizon the period has the same direction**, and the length `4πr₋`. -/
theorem inner_period (h : a < M) (ha : 0 < a) :
    2 * π * Complex.I / ((km M a : ℂ) + Complex.I * omm M a) = 4 * π * rm M a * ((a : ℂ) / M + Complex.I * ((D M a : ℂ) / M)) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (ha.trans h).ne'
  have hr : (rm M a : ℂ) ≠ 0 := by exact_mod_cast (rm_pos h ha).ne'
  have hD : ((D M a : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2 = (M : ℂ) ^ 2 := by
    have := D_sq h.le ha.le
    exact_mod_cast (by linarith : D M a ^ 2 + a ^ 2 = M ^ 2)
  exact period_of_rate (complex_surface_gravity h ha).2.1 hr hM hD

/-- The right side of `kerr_complex_period`, for every spin `0 ≤ a ≤ M`. -/
def kerrPeriod (M a : ℝ) : ℂ := 4 * π * rp M a * ((a : ℂ) / M + Complex.I * ((D M a : ℂ) / M))

/-- **Without spin the period is imaginary**: `8πM i`, the period of heat. -/
theorem period_no_spin (hM : 0 < M) : kerrPeriod M 0 = 8 * π * M * Complex.I := by
  have hD : D M 0 = M := by unfold D; rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hM.le]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [kerrPeriod, rp, hD]
  push_cast
  field_simp
  ring

/-- **At full spin the period is real**: `4πM`, a period of time. -/
theorem period_full_spin (hM : 0 < M) : kerrPeriod M M = 4 * π * M := by
  have hD : D M M = 0 := by unfold D; rw [sub_self, Real.sqrt_zero]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [kerrPeriod, rp, hD]
  push_cast
  field_simp
  ring

/-- The length of the period is `4πr₊`, the circumference of the circle of radius `2r₊`. -/
theorem period_length (h : a < M) (ha : 0 < a) : ‖kerrPeriod M a‖ = 4 * π * rp M a := by
  have hM : 0 < M := ha.trans h
  have hr : 0 < rp M a := (rm_pos h ha).trans (rp_gt_rm h ha)
  have hpi := Real.pi_pos
  have h1 := (complex_surface_gravity h ha).2.2
  have e : (a : ℂ) / M + Complex.I * ((D M a : ℂ) / M) = Complex.I * (starRingEnd ℂ) (((D M a : ℂ) + Complex.I * a) / M) := by
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((a : ℂ) / M) * Complex.I_sq
  have e2 : (4 * π * rp M a : ℂ) = ((4 * π * rp M a : ℝ) : ℂ) := by push_cast; ring
  have e3 : kerrPeriod M a = ((4 * π * rp M a : ℝ) : ℂ) * (Complex.I * (starRingEnd ℂ) (((D M a : ℂ) + Complex.I * a) / M)) := by rw [kerrPeriod, e, e2]
  rw [e3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Complex.norm_conj, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-! ## 5. The lattice -/

/-- The shifts of complex time made of the real period of the spin and the imaginary period of the heat. -/
def timeLattice (w k : ℝ) : AddSubgroup ℂ := AddSubgroup.closure {(2 * π / w : ℂ), (2 * π / k * Complex.I : ℂ)}

/-- **It is `(2π/Ω)(ℤ + ℤτ)` with `τ = iΩ/κ`.** -/
theorem mem_timeLattice_iff {w k : ℝ} (hw : w ≠ 0) (hk : k ≠ 0) (s : ℂ) :
    s ∈ timeLattice w k ↔ ∃ i j : ℤ, s = 2 * π / w * (i + j * (Complex.I * (w / k : ℝ))) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [timeLattice, AddSubgroup.mem_closure_pair]
  refine exists_congr fun i => exists_congr fun j => ?_
  rw [eq_comm, zsmul_eq_mul, zsmul_eq_mul]
  have e : (i : ℂ) * (2 * π / w) + j * (2 * π / k * Complex.I) = 2 * π / w * (i + j * (Complex.I * (w / k : ℝ))) := by
    push_cast; field_simp
  rw [e]

/-- **`τ ↦ −1/τ` exchanges the spin and the heat.** -/
theorem spin_heat_dual {w k : ℝ} (h : 0 < w / k) (h' : 0 < k / w) : ModularGroup.S • iy (w / k) h = iy (k / w) h' := by
  have hw : w ≠ 0 := by rintro rfl; simp at h
  have hk : k ≠ 0 := by rintro rfl; simp at h
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  show (-(Complex.I * ((w / k : ℝ) : ℂ)))⁻¹ = Complex.I * ((k / w : ℝ) : ℂ)
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm]
  refine inv_eq_of_mul_eq_one_left ?_
  push_cast
  field_simp
  linear_combination -Complex.I_sq

/-- For Kerr, at both horizons, `Ω/κ = a/√(M² − a²)`. -/
theorem kerr_ratio (h : a < M) (ha : 0 < a) : omp M a / kp M a = a / √(M ^ 2 - a ^ 2) ∧ omm M a / km M a = a / √(M ^ 2 - a ^ 2) := by
  have hD := D_pos h ha.le
  have e : 2 * a / (rp M a - rm M a) = a / √(M ^ 2 - a ^ 2) := by
    have : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
    rw [this]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [(omega_div_kappa h ha).1, (omega_div_kappa h ha).2, e]
  exact ⟨rfl, rfl⟩

/-- **Every point of the imaginary axis is the `τ` of a Kerr hole.** -/
theorem every_point {y : ℝ} (hy : 0 < y) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ omp M a / kp M a = y := by
  have h : y < √(1 + y ^ 2) := by
    rw [Real.lt_sqrt hy.le]; linarith
  refine ⟨√(1 + y ^ 2), y, hy, h, ?_⟩
  rw [(kerr_ratio h hy).1, Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_one, div_one]

/-- **The spin and the heat have the same rate, `τ = i`, exactly when `M² = 2a²`.** -/
theorem equal_rates_iff (h : a < M) (ha : 0 < a) : omp M a / kp M a = 1 ↔ M ^ 2 = 2 * a ^ 2 := by
  have hpos : 0 < M ^ 2 - a ^ 2 := by nlinarith
  rw [(kerr_ratio h ha).1, div_eq_one_iff_eq (Real.sqrt_pos.2 hpos).ne', eq_comm, Real.sqrt_eq_iff_eq_sq hpos.le ha.le]
  constructor <;> intro h <;> linarith

/-- For the golden hole, `a = 2M/√5`, `τ = 2i`. -/
theorem golden_ratio_hole (hM : 0 < M) : omp M (2 * M / √5) / kp M (2 * M / √5) = 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < √5 := by positivity
  have hlt := (golden_kerr hM).2.2.1
  rw [(kerr_ratio hlt (by positivity)).1]
  have e : M ^ 2 - (2 * M / √5) ^ 2 = (M / √5) ^ 2 := by rw [div_pow, div_pow, mul_pow, h5]; ring
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

/-- **For the hole of a prime `q`**, `M = (q + 1)/4`, `a = √q/2`: `Ω/κ = 1/sinh η`, `η = ½ log q`. -/
theorem prime_ratio {q : ℝ} (hq : 1 < q) :
    omp ((q + 1) / 4) (√q / 2) / kp ((q + 1) / 4) (√q / 2) = 1 / Real.sinh (RH.BoostRotation.rapidity q) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hs2 : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have hs1 : √q ≠ 1 := fun h => by rw [h] at hs2; linarith
  have hlt : √q / 2 < (q + 1) / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hs1)]
  rw [(kerr_ratio hlt (by positivity)).1]
  have e : ((q + 1) / 4) ^ 2 - (√q / 2) ^ 2 = ((q - 1) / 4) ^ 2 := by rw [div_pow (√q), hs2]; ring
  have hq1 : 0 < q - 1 := by linarith
  rw [e, Real.sqrt_sq (by positivity), Real.sinh_eq, Real.exp_neg, RH.BoostRotation.exp_rapidity hq0]
  have e3 : (√q - (√q)⁻¹) / 2 = (q - 1) / (2 * √q) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hs2 - inv_mul_cancel₀ hs.ne'
  rw [e3, one_div_div, div_eq_div_iff (div_pos hq1 four_pos).ne' hq1.ne']
  ring

/-! ## 6. The hole of a universe, and the step of the spiral -/

/-- **At each moment a modular universe has the point of a hole**: a Kerr hole with `Ω/κ` equal to the height of the universe on the axis, and the shape of the universe is the modular function
`λ = H₂/H₃` at that `τ`. -/
theorem hole_of_universe {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ omp M a / kp M a = height u₀ m T ∧
    (uniFace th0 u₀ m T - uniFace th1 u₀ m T) / (uniFace th0 u₀ m T - uniFace th2 u₀ m T) =
      ax SPPort.H₂ (omp M a / kp M a) / ax SPPort.H₃ (omp M a / kp M a) := by
  have hy : 0 < height u₀ m T := div_pos (neg_pos.2 (time_neg hu hm hT)) (by have := Real.pi_pos; positivity)
  obtain ⟨M, a, h1, h2, h3⟩ := every_point hy
  exact ⟨M, a, h1, h2, h3, by rw [h3]; exact uni_shape hu hm hT⟩

/-- **As the universe runs down its point comes down the axis**: its hole turns slower against its heat. -/
theorem height_strictAnti {u₀ m T T' : ℝ} (hm : 0 < m) (hT : 0 < T) (h : T < T') : height u₀ m T' < height u₀ m T := by
  have hT' : 0 < T' := hT.trans h
  have hpi := Real.pi_pos
  have e : ∀ t : ℝ, 0 < t → height u₀ m t = (m / t - u₀) / (2 * π) := fun t ht => by unfold height; field_simp; ring
  rw [e T hT, e T' hT']
  exact div_lt_div_of_pos_right (sub_lt_sub_right (div_lt_div_of_pos_left hm hT h) _) (by positivity)

/-- **The inverse step of the spiral is the nome of the dual point**: `e^{−2πκ/Ω} = e^{2πiτ'}`, `τ' = iκ/Ω`. -/
theorem turn_is_nome {w k : ℝ} (h : 0 < k / w) : ((Real.exp (2 * π * k / w))⁻¹ : ℂ) = Complex.exp (2 * π * Complex.I * (iy (k / w) h : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_neg]
  congr 1
  show _ = 2 * π * Complex.I * (Complex.I * ((k / w : ℝ) : ℂ))
  push_cast
  linear_combination (-(2 * π * (k : ℂ) / w)) * Complex.I_sq

/-- **Every step `s > 1` is that of a hole**: a Kerr hole whose spiral is itself, `s` times larger, after each turn. -/
theorem every_step_occurs {s : ℝ} (hs : 1 < s) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ Real.exp (2 * π * kp M a / omp M a) = s := by
  have hl := Real.log_pos hs
  have hpi := Real.pi_pos
  obtain ⟨M, a, h1, h2, h3⟩ := every_point (y := 2 * π / Real.log s) (by positivity)
  refine ⟨M, a, h1, h2, ?_⟩
  have hk : kp M a / omp M a = Real.log s / (2 * π) := by rw [← inv_div, h3, inv_div]
  rw [mul_div_assoc, hk, mul_div_cancel₀ _ (by positivity), Real.exp_log (by linarith)]

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.clock_shift_iff
#print axioms RH.HoleComplexTime.one_shift_all_planes
#print axioms RH.HoleComplexTime.ray_shift_iff
#print axioms RH.HoleComplexTime.ray_turn
#print axioms RH.HoleComplexTime.kerr_complex_period
#print axioms RH.HoleComplexTime.inner_period
#print axioms RH.HoleComplexTime.period_no_spin
#print axioms RH.HoleComplexTime.period_full_spin
#print axioms RH.HoleComplexTime.period_length
#print axioms RH.HoleComplexTime.mem_timeLattice_iff
#print axioms RH.HoleComplexTime.spin_heat_dual
#print axioms RH.HoleComplexTime.kerr_ratio
#print axioms RH.HoleComplexTime.every_point
#print axioms RH.HoleComplexTime.equal_rates_iff
#print axioms RH.HoleComplexTime.golden_ratio_hole
#print axioms RH.HoleComplexTime.prime_ratio
#print axioms RH.HoleComplexTime.hole_of_universe
#print axioms RH.HoleComplexTime.height_strictAnti
#print axioms RH.HoleComplexTime.turn_is_nome
#print axioms RH.HoleComplexTime.every_step_occurs
