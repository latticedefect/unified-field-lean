import Vendor.Whole.Jan01.PairWaves.EnergyLoss
import Vendor.Whole.Jan01.ShrinkingPair.Energy

/-!
# How the orbit shrinks

`EnergyLoss.lean` has what the wave of Kepler's pair takes: `(32/5) (m₀m₁)² (m₀ + m₁)/r⁵`. Here it is taken from the energy of the orbit.

* **`orbit_energy`**: on Kepler's circle the kinetic energy less the depth of the well is `−m₀m₁/(2r)`.
* **`shrink_iff`**: the orbit pays for the wave exactly when `r' = −(64/5) m₀m₁(m₀ + m₁)/r³`.
* **`inspiral`**: then `r⁴` falls evenly in time, `r⁴ = r₀⁴ (1 − t/S)` with `S = lifetime = 5 r₀⁴/(256 m₀m₁(m₀ + m₁))`. **`inspiral_ends`**: so no such orbit outlasts `S`. **`inspiral_solves`**: and `r₀ (1 − t/S)^(1/4)` is one, up to `S`.
* **`chirp`**: the tone rises by `Ω' = (96/5) (m₀m₁/(m₀ + m₁)^(1/3)) Ω^(11/3)`. So the wave alone, by its tone and how fast that rises, tells one number of the two masses, and not the two (**`chirp_reads`**).
* **`slow_shrink`**: in one turn the orbit loses a part of its size that tends to 0 as the pair gets wide. That is why it may be taken as a circle at each time.

**Put in, and where it is derived.** That the orbit stays Kepler's circle while it shrinks, and that its Newtonian energy pays for the whole mean loss. Both are put in here. In `Spiral.lean` they are a theorem, `bodies_spiral`, for two bodies that move by Newton's force and the tide of their own field.

**What it teaches.** The flight of six bodies to infinity (`RH.ShrinkingPair`) is paid for by a pair that closes, and Newton's law lets it close for ever at no cost. Once the wave is paid too, a pair closes by itself, as the fourth root of the time that is left.

**Triviality check.** All of it is known (Peters, 1964). It is calculus once the loss is there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.ShrinkingPair RH.ColeyProblems

variable {m : Fin 2 → ℝ}

/-! ## 1. What the orbit has -/

theorem norm_dir_rate (Ω t : ℝ) : ‖dir' Ω t‖ ^ 2 = Ω ^ 2 := by
  obtain ⟨d0, d1, d2⟩ := dir'_coord Ω t
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, d0, d1, d2]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination Ω ^ 2 * Real.sin_sq_add_cos_sq (Ω * t)

/-- **The energy of Kepler's circle.** -/
theorem orbit_energy (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) : energy m (body m r Ω t) (fun a => arm m r a • dir' Ω t) = -(m 0 * m 1 / (2 * r)) := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have k : kin m (fun a => arm m r a • dir' Ω t) = m 0 * m 1 / (2 * r) := by
    have z := kepler_size hm hr hk
    have a0 : arm m r 0 = m 1 / (m 0 + m 1) * r := rfl
    have a1 : arm m r 1 = -(m 0 / (m 0 + m 1) * r) := rfl
    have e : kin m (fun a => arm m r a • dir' Ω t) = (m 0 * m 1 / (m 0 + m 1) * r ^ 2 * Ω ^ 2) / 2 := by
      rw [kin, Fin.sum_univ_two]
      simp only [norm_smul, mul_pow, norm_dir_rate, Real.norm_eq_abs, sq_abs, a0, a1]
      field_simp; ring
    rw [e, z]; field_simp
  have d : ∀ i j : Fin 2, i ≠ j → ‖body m r Ω t j - body m r Ω t i‖ = r := fun i j h => by
    have s := arm_sub hm r
    have e : ∀ i j, body m r Ω t j - body m r Ω t i = (arm m r j - arm m r i) • dir Ω t := fun i j => by rw [body, body, sub_smul]
    rw [e, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · show |arm m r 1 - arm m r 0| = r; rw [s, abs_neg, abs_of_pos hr]
    · show |arm m r 0 - arm m r 1| = r; rw [abs_sub_comm, s, abs_neg, abs_of_pos hr]
    · exact absurd rfl h
  have p : pull m (body m r Ω t) = m 0 * m 1 / r := by
    rw [pull]
    simp only [Fin.sum_univ_two]
    simp only [if_true, if_neg (by decide : ¬ (1 : Fin 2) = 0), if_neg (by decide : ¬ (0 : Fin 2) = 1), d 0 1 (by decide), d 1 0 (by decide)]
    field_simp; ring
  rw [energy, k, p]; field_simp; ring

/-! ## 2. What it pays -/

/-- **The orbit pays for the wave exactly when it shrinks at this rate.** -/
theorem shrink_iff (hm : ∀ i, 0 < m i) {r : ℝ → ℝ} {r' t : ℝ} (hr : 0 < r t) (h : HasDerivAt r r' t) :
    HasDerivAt (fun t => -(m 0 * m 1 / (2 * r t))) (-(32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) / r t ^ 5)) t ↔ r' = -(64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r t ^ 3) := by
  have m0 := hm 0; have m1 := hm 1
  have d : HasDerivAt (fun t => -(m 0 * m 1 / (2 * r t))) (m 0 * m 1 * r' / (2 * r t ^ 2)) t := by
    refine (((h.const_mul 2).fun_inv (by positivity)).const_mul (-(m 0 * m 1))).congr_of_eventuallyEq (.of_forall fun s => ?_) |>.congr_deriv ?_
    · simp only [div_eq_mul_inv]; ring
    · field_simp
  constructor
  · intro h2
    have e := d.unique h2
    field_simp at e ⊢
    nlinarith [e]
  · intro e
    refine d.congr_deriv ?_
    rw [e]; field_simp; ring

/-- The time that is left to an orbit of the size `r₀`. -/
def lifetime (m : Fin 2 → ℝ) (r₀ : ℝ) : ℝ := 5 * r₀ ^ 4 / (256 * (m 0 * m 1) * (m 0 + m 1))

theorem lifetime_pos (hm : ∀ i, 0 < m i) {r₀ : ℝ} (h0 : 0 < r₀) : 0 < lifetime m r₀ := by
  have m0 := hm 0; have m1 := hm 1; unfold lifetime; positivity

/-- **The fourth power of the size falls evenly.** -/
theorem inspiral (hm : ∀ i, 0 < m i) {r : ℝ → ℝ} {τ : ℝ} (hr : ∀ t ∈ Icc 0 τ, 0 < r t ∧ HasDerivAt r (-(64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r t ^ 3)) t) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    r t ^ 4 = r 0 ^ 4 * (1 - t / lifetime m (r 0)) := by
  have m0 := hm 0; have m1 := hm 1
  have d : ∀ s ∈ Icc 0 τ, HasDerivAt (fun s => r s ^ 4 + 256 / 5 * (m 0 * m 1) * (m 0 + m 1) * s) 0 s := fun s hs => by
    obtain ⟨h1, h2⟩ := hr s hs
    refine ((h2.fun_pow 4).fun_add ((hasDerivAt_id s).const_mul _)).congr_deriv ?_
    push_cast; field_simp; ring
  have c := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  have h0 := (hr 0 ⟨le_rfl, ht.1.trans ht.2⟩).1
  simp only [mul_zero, add_zero] at c
  have e : r t ^ 4 = r 0 ^ 4 - 256 / 5 * (m 0 * m 1) * (m 0 + m 1) * t := by linarith
  rw [e, lifetime]; field_simp

/-- **No orbit that pays for its wave lasts longer.** -/
theorem inspiral_ends (hm : ∀ i, 0 < m i) {r : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hr : ∀ t ∈ Icc 0 τ, 0 < r t ∧ HasDerivAt r (-(64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r t ^ 3)) t) : τ < lifetime m (r 0) := by
  have h0 := (hr 0 ⟨le_rfl, hτ⟩).1
  have h1 := (hr τ ⟨hτ, le_rfl⟩).1
  have e := inspiral hm hr (right_mem_Icc.2 hτ)
  have S := lifetime_pos hm h0
  have p : 0 < 1 - τ / lifetime m (r 0) := by
    have : 0 < r 0 ^ 4 * (1 - τ / lifetime m (r 0)) := e ▸ by positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  rw [sub_pos, div_lt_one S] at p; exact p

/-- **The orbit that shrinks to nothing in the time `lifetime`.** -/
theorem inspiral_solves (hm : ∀ i, 0 < m i) {r₀ : ℝ} (h0 : 0 < r₀) {t : ℝ} (ht : t < lifetime m r₀) :
    0 < r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ) ∧ HasDerivAt (fun t => r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ)) (-(64 / 5 * (m 0 * m 1) * (m 0 + m 1) / (r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ)) ^ 3)) t := by
  have m0 := hm 0; have m1 := hm 1
  have S := lifetime_pos hm h0
  have y0 : 0 < 1 - t / lifetime m r₀ := by rw [sub_pos, div_lt_one S]; exact ht
  set y := 1 - t / lifetime m r₀ with hy
  set x := y ^ (1 / 4 : ℝ) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos y0 _
  have x4 : x ^ 4 = y := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul y0.le]; norm_num
  refine ⟨mul_pos h0 x0, ?_⟩
  have l : HasDerivAt (fun t => 1 - t / lifetime m r₀) (-(1 / lifetime m r₀)) t := ((hasDerivAt_id t).div_const _).const_sub 1
  have d := (l.rpow_const (p := (1 / 4 : ℝ)) (Or.inl y0.ne')).const_mul r₀
  refine d.congr_deriv ?_
  have q : y ^ (1 / 4 - 1 : ℝ) = x / x ^ 4 := by rw [Real.rpow_sub_one y0.ne', x4]
  rw [← hy, q, lifetime]; field_simp; ring

/-! ## 3. What the tone says -/

/-- **The one number of the two masses that the tone tells**: `m₀m₁/(m₀ + m₁)^(1/3)`. -/
def chirpMass (m : Fin 2 → ℝ) : ℝ := m 0 * m 1 / (m 0 + m 1) ^ (1 / 3 : ℝ)

/-- **The tone rises by its own power `11/3`.** -/
theorem chirp (hm : ∀ i, 0 < m i) {r : ℝ → ℝ} {t : ℝ} (hr : 0 < r t) (h : HasDerivAt r (-(64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r t ^ 3)) t) :
    HasDerivAt (fun t => √((m 0 + m 1) / r t ^ 3)) (96 / 5 * chirpMass m * √((m 0 + m 1) / r t ^ 3) ^ (11 / 3 : ℝ)) t := by
  have m0 := hm 0; have m1 := hm 1
  have hM : 0 < m 0 + m 1 := add_pos m0 m1
  set M := m 0 + m 1 with hMd
  have p0 : 0 < M / r t ^ 3 := by positivity
  have d1 : HasDerivAt (fun t => M / r t ^ 3) (M * (3 * (64 / 5 * (m 0 * m 1) * M) / r t ^ 7)) t := by
    refine ((((h.fun_pow 3).fun_inv (by positivity)).const_mul M).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [div_eq_mul_inv]
    · push_cast; field_simp
  refine (d1.sqrt p0.ne').congr_deriv ?_
  set Ω := √(M / r t ^ 3) with hO
  have O0 : 0 < Ω := Real.sqrt_pos.2 p0
  have O2 : Ω ^ 2 = M / r t ^ 3 := Real.sq_sqrt p0.le
  have pw : Ω ^ (11 / 3 : ℝ) = Ω * (M ^ (4 / 3 : ℝ) / r t ^ 4) := by
    rw [show (11 / 3 : ℝ) = 1 + 2 * (4 / 3) by norm_num, Real.rpow_add O0, Real.rpow_one, Real.rpow_mul O0.le, Real.rpow_two, O2, Real.div_rpow hM.le (by positivity), ← Real.rpow_natCast (r t) 3, ← Real.rpow_mul hr.le, ← Real.rpow_natCast (r t) 4]
    norm_num
  have mm : M ^ (4 / 3 : ℝ) / M ^ (1 / 3 : ℝ) = M := by rw [← Real.rpow_sub hM]; norm_num
  have e : 96 / 5 * chirpMass m * Ω ^ (11 / 3 : ℝ) = 96 / 5 * (m 0 * m 1) * (Ω * M / r t ^ 4) := by
    rw [pw, chirpMass, ← hMd]; nth_rewrite 3 [← mm]; ring
  rw [e]
  have O2' : Ω ^ 2 * r t ^ 3 = M := by rw [O2]; field_simp
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination (-192 : ℝ) * O2'

/-- **Two pairs of one tone that rises alike have one number in common**, and the tone says no more. -/
theorem chirp_reads {m m' : Fin 2 → ℝ} {Ω : ℝ} (hΩ : 0 < Ω) : 96 / 5 * chirpMass m * Ω ^ (11 / 3 : ℝ) = 96 / 5 * chirpMass m' * Ω ^ (11 / 3 : ℝ) ↔ chirpMass m = chirpMass m' := by
  have p := (Real.rpow_pos_of_pos hΩ (11 / 3 : ℝ)).ne'
  constructor
  · intro h
    have h2 := mul_right_cancel₀ p h
    linarith
  · intro h; rw [h]

/-- **In one turn a wide orbit hardly shrinks**: the part of its size that it loses tends to 0. -/
theorem slow_shrink (hm : ∀ i, 0 < m i) : Tendsto (fun r : ℝ => 2 * Real.pi / √((m 0 + m 1) / r ^ 3) * (64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r ^ 3) / r) atTop (𝓝 0) := by
  have m0 := hm 0; have m1 := hm 1
  have hM : 0 < m 0 + m 1 := add_pos m0 m1
  have b : Tendsto (fun r : ℝ => 2 * Real.pi * (64 / 5 * (m 0 * m 1) * (m 0 + m 1)) / √(m 0 + m 1) * r⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (2 * Real.pi * (64 / 5 * (m 0 * m 1) * (m 0 + m 1)) / √(m 0 + m 1))
  refine squeeze_zero' ?_ ?_ b
  · filter_upwards [eventually_gt_atTop 0] with r hr; positivity
  · filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr : 0 < r := by linarith
    have s : √(m 0 + m 1) / r ^ 2 ≤ √((m 0 + m 1) / r ^ 3) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hM.le]
      exact div_le_div_of_nonneg_left hM.le (by positivity) (by nlinarith [pow_pos hr 3])
    have s0 : 0 < √(m 0 + m 1) := Real.sqrt_pos.2 hM
    have s1 : 0 < √((m 0 + m 1) / r ^ 3) := Real.sqrt_pos.2 (by positivity)
    have e : 2 * Real.pi / √((m 0 + m 1) / r ^ 3) * (64 / 5 * (m 0 * m 1) * (m 0 + m 1) / r ^ 3) / r = 2 * Real.pi * (64 / 5 * (m 0 * m 1) * (m 0 + m 1)) / (√((m 0 + m 1) / r ^ 3) * r ^ 4) := by field_simp
    have e2 : 2 * Real.pi * (64 / 5 * (m 0 * m 1) * (m 0 + m 1)) / √(m 0 + m 1) * r⁻¹ = 2 * Real.pi * (64 / 5 * (m 0 * m 1) * (m 0 + m 1)) / (√(m 0 + m 1) * r) := by field_simp
    rw [e, e2]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ r ^ 4)
    have e3 : √(m 0 + m 1) / r ^ 2 * r ^ 4 = √(m 0 + m 1) * r ^ 2 := by field_simp
    rw [e3] at this
    exact (mul_le_mul_of_nonneg_left (by nlinarith) s0.le).trans this

end RH.PairWaves

end

#print axioms RH.PairWaves.orbit_energy
#print axioms RH.PairWaves.shrink_iff
#print axioms RH.PairWaves.inspiral
#print axioms RH.PairWaves.inspiral_ends
#print axioms RH.PairWaves.inspiral_solves
#print axioms RH.PairWaves.chirp
#print axioms RH.PairWaves.slow_shrink
