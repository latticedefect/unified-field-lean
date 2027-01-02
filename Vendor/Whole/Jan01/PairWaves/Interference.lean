import Vendor.Whole.Jan01.PairWaves.Source
import Vendor.Whole.Jan01.ShrinkingPair.Einstein

/-!
# The waves of two bodies that circle each other, and how they interfere

Tom, 2027-01-01: "the waves from the two bodies and the interference", "chase that way more strongly". The pair is the one of `RH.ShrinkingPair.kepler_third`: two bodies on Kepler's circle, whose force is the one Einstein's equations give. Each body sends a wave; what arrives is the sum.

* **`first_cancels`**: at the order of the orbit itself the two waves are opposite at every instant and cancel, whatever the masses. **`light_dark_iff`**: with charges in place of the masses they cancel exactly when both bodies have the same charge per mass. Gravity's charge is the mass, so for gravity this is always so.
* **`second_adds`**: at the next order both waves have the same sign and add, to `m₀m₁/(m₀ + m₁) · r²` times the pair's direction squared. **`moment_double`**: that turns at twice the rate of the orbit.
* **`pair_wave_vacuum`**: this wave solves Einstein's vacuum equations to first order away from the pair.
* **`face_on`**, **`edge_on`**: on Kepler's circle the strain is `4 m₀m₁/(r R)`. Above the orbit both polarisations have it, a quarter turn apart; in the plane of the orbit one has half of it and the other nothing.
* **`half_turn_iff`**: for everything a body sends in proportion to its mass and by its place, the sum repeats after half an orbit exactly when the masses are equal. An odd tone says that the masses differ.

**What it teaches.** That gravity's wave comes at twice the orbit's rate is interference: the two bodies' waves at the orbit's own rate cancel, because what makes the wave and what resists the pull are one number.

**Triviality check.** The sums are one line once the circle is given; `pair_wave_vacuum` is the work (`Source.lean`).

**Where the rest is.** That Einstein's equations make the bodies send this wave is `pair_quadrupole` and `formula_derived` in `Pair.lean`; here the quadrupole formula is put in. The energy the wave takes is `pair_loss` in `EnergyLoss.lean`, and the orbit's shrinking is in `Inspiral.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ColeyProblems RH.ShrinkingPair RH.GravityLaw RH.GravityLaw.Linearised
open scoped ContDiff

variable {m : Fin 2 → ℝ}

/-- Where body `i` of the pair is. -/
def body (m : Fin 2 → ℝ) (r Ω t : ℝ) (i : Fin 2) : E3 := arm m r i • dir Ω t

theorem dir_ne (Ω t : ℝ) : dir Ω t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero)

/-! ## 1. What cancels -/

/-- With weights `e` in place of the masses, the two bodies' first-order waves cancel at one instant exactly when `e₀ m₁ = e₁ m₀`. -/
theorem weighted_cancels_iff (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) (e : Fin 2 → ℝ) : ∑ i, e i • body m r Ω t i = 0 ↔ e 0 * m 1 = e 1 * m 0 := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have h : ∑ i, e i • body m r Ω t i = ((e 0 * m 1 - e 1 * m 0) * (r / (m 0 + m 1))) • dir Ω t := by
    simp only [body, smul_smul, ← Finset.sum_smul, Fin.sum_univ_two, arm, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; field_simp; ring
  rw [h, smul_eq_zero, or_iff_left (dir_ne Ω t), mul_eq_zero, or_iff_left (div_ne_zero hr.ne' hM), sub_eq_zero]

/-- **At the orbit's own rate the two bodies' gravitational waves cancel**, whatever the masses. -/
theorem first_cancels (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) : ∑ i, m i • body m r Ω t i = 0 := (weighted_cancels_iff hm hr Ω t m).2 (mul_comm _ _)

/-- **For light they cancel exactly when both bodies have the same charge per mass.** -/
theorem light_dark_iff (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω : ℝ) (e : Fin 2 → ℝ) : (∀ t, ∑ i, e i • body m r Ω t i = 0) ↔ e 0 / m 0 = e 1 / m 1 := by
  rw [div_eq_div_iff (hm 0).ne' (hm 1).ne']
  exact ⟨fun h => (weighted_cancels_iff hm hr Ω 0 e).1 (h 0), fun h t => (weighted_cancels_iff hm hr Ω t e).2 h⟩

/-! ## 2. What adds -/

/-- The second moment of body `i`. -/
def moment (m : Fin 2 → ℝ) (r Ω : ℝ) (i : Fin 2) (j k : Fin 3) (t : ℝ) : ℝ := m i * (body m r Ω t i j * body m r Ω t i k)

/-- The second moment of the pair. -/
def pairMoment (m : Fin 2 → ℝ) (r Ω : ℝ) (j k : Fin 3) (t : ℝ) : ℝ := ∑ i, moment m r Ω i j k t

/-- Body `i` alone: a positive weight times the direction squared, so the two have the same sign. -/
theorem moment_eq (r Ω : ℝ) (i : Fin 2) (j k : Fin 3) (t : ℝ) : moment m r Ω i j k t = m i * arm m r i ^ 2 * (dir Ω t j * dir Ω t k) := by
  simp only [moment, body, PiLp.smul_apply, smul_eq_mul]; ring

/-- **At the next order the two waves add**: the weight of the sum is `m₀m₁/(m₀ + m₁) · r²`. -/
theorem second_adds (hm : ∀ i, 0 < m i) (r Ω : ℝ) (j k : Fin 3) (t : ℝ) : pairMoment m r Ω j k t = m 0 * m 1 / (m 0 + m 1) * r ^ 2 * (dir Ω t j * dir Ω t k) := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  simp only [pairMoment, moment_eq, Fin.sum_univ_two, arm, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; ring

theorem dir_coord (Ω t : ℝ) : dir Ω t 0 = Real.cos (Ω * t) ∧ dir Ω t 1 = Real.sin (Ω * t) ∧ dir Ω t 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dir]

/-- The direction squared turns at twice the rate. -/
def double (Ω : ℝ) (j k : Fin 3) (t : ℝ) : ℝ := !![(1 + Real.cos (2 * Ω * t)) / 2, Real.sin (2 * Ω * t) / 2, 0; Real.sin (2 * Ω * t) / 2, (1 - Real.cos (2 * Ω * t)) / 2, 0; 0, 0, 0] j k

theorem dir_sq (Ω t : ℝ) (j k : Fin 3) : dir Ω t j * dir Ω t k = double Ω j k t := by
  obtain ⟨h0, h1, h2⟩ := dir_coord Ω t
  have c : Real.cos (2 * Ω * t) = 2 * Real.cos (Ω * t) ^ 2 - 1 := by rw [mul_assoc, Real.cos_two_mul]
  have s : Real.sin (2 * Ω * t) = 2 * Real.sin (Ω * t) * Real.cos (Ω * t) := by rw [mul_assoc, Real.sin_two_mul]
  have p := Real.sin_sq_add_cos_sq (Ω * t)
  fin_cases j <;> fin_cases k <;> simp [double, h0, h1, h2, c, s] <;> first | (ring; done) | linear_combination p

/-- **The pair's second moment turns at twice the rate of the orbit.** -/
theorem moment_double (hm : ∀ i, 0 < m i) (r Ω : ℝ) (j k : Fin 3) : pairMoment m r Ω j k = fun t => m 0 * m 1 / (m 0 + m 1) * r ^ 2 * double Ω j k t := funext fun t => by rw [second_adds hm, dir_sq]

/-! ## 3. The wave -/

theorem contDiff_double (Ω : ℝ) (j k : Fin 3) : ContDiff ℝ ∞ (double Ω j k) := by
  unfold double
  fin_cases j <;> fin_cases k <;> simp <;> fun_prop

theorem contDiff_pairMoment (hm : ∀ i, 0 < m i) (r Ω : ℝ) (j k : Fin 3) : ContDiff ℝ ∞ (pairMoment m r Ω j k) := by
  rw [moment_double hm]; exact contDiff_const.mul (contDiff_double Ω j k)

/-- The gravitational wave of the pair. -/
def pairWave (m : Fin 2 → ℝ) (r Ω : ℝ) : MetricField 4 := sourceWave (pairMoment m r Ω)

/-- **The pair's wave solves Einstein's vacuum equations to first order**, everywhere but at the centre. -/
theorem pair_wave_vacuum (hm : ∀ i, 0 < m i) (r Ω : ℝ) {p : Coord 4} (hp : space p ≠ 0) (k j : Fin 4) :
    HasDerivAt (fun ε => ricci (perturb (eta 4) (unbar (pairWave m r Ω)) ε) k j p) 0 0 :=
  source_vacuum (contDiff_pairMoment hm r Ω) (fun i j => funext fun t => by simp only [pairMoment, moment, mul_comm]) hp k j

theorem deriv2_cos (w : ℝ) : deriv (deriv fun t => Real.cos (w * t)) = fun t => -(w ^ 2 * Real.cos (w * t)) := by
  have h : ∀ t, HasDerivAt (fun t : ℝ => w * t) w t := fun t => by simpa using (hasDerivAt_id t).const_mul w
  have e : deriv (fun t => Real.cos (w * t)) = fun t => -Real.sin (w * t) * w := funext fun t => (h t).cos.deriv
  rw [e]; funext t; exact (((h t).sin.fun_neg).mul_const w).deriv.trans (by ring)

theorem deriv2_sin (w : ℝ) : deriv (deriv fun t => Real.sin (w * t)) = fun t => -(w ^ 2 * Real.sin (w * t)) := by
  have h : ∀ t, HasDerivAt (fun t : ℝ => w * t) w t := fun t => by simpa using (hasDerivAt_id t).const_mul w
  have e : deriv (fun t => Real.sin (w * t)) = fun t => Real.cos (w * t) * w := funext fun t => (h t).sin.deriv
  rw [e]; funext t; exact ((h t).cos.mul_const w).deriv.trans (by ring)

/-- The second change of the direction squared. -/
theorem deriv2_double (Ω t : ℝ) : deriv (deriv (double Ω 0 0)) t = -(2 * Ω ^ 2 * Real.cos (2 * Ω * t)) ∧ deriv (deriv (double Ω 1 1)) t = 2 * Ω ^ 2 * Real.cos (2 * Ω * t) ∧
    deriv (deriv (double Ω 0 1)) t = -(2 * Ω ^ 2 * Real.sin (2 * Ω * t)) ∧ deriv (deriv (double Ω 2 2)) t = 0 ∧ deriv (deriv (double Ω 1 2)) t = 0 := by
  have a : ∀ (c d : ℝ) (f : ℝ → ℝ), deriv (deriv fun t => c + d * f t) = fun t => d * deriv (deriv f) t := fun c d f => by
    have e : ∀ c (f : ℝ → ℝ), deriv (fun t => c + d * f t) = fun t => d * deriv f t := fun c f => funext fun t => by rw [deriv_const_add, deriv_const_mul_field]
    rw [e]; funext t; rw [deriv_const_mul_field]
  have e0 : double Ω 0 0 = fun t => 1 / 2 + 1 / 2 * Real.cos (2 * Ω * t) := funext fun t => by simp [double]; ring
  have e1 : double Ω 1 1 = fun t => 1 / 2 + -(1 / 2) * Real.cos (2 * Ω * t) := funext fun t => by simp [double]; ring
  have e2 : double Ω 0 1 = fun t => 0 + 1 / 2 * Real.sin (2 * Ω * t) := funext fun t => by simp [double]; ring
  have e3 : double Ω 2 2 = fun _ => 0 := funext fun t => by simp [double]
  have e4 : double Ω 1 2 = fun _ => 0 := funext fun t => by simp [double]
  rw [e0, e1, e2, e3, e4, a, a, a, deriv2_cos, deriv2_sin]
  refine ⟨by ring, by ring, by ring, by simp, by simp⟩

/-- The space part of the pair's wave. -/
theorem pairWave_space (hm : ∀ i, 0 < m i) (r Ω : ℝ) {p : Coord 4} (hp : space p ≠ 0) (i j : Fin 3) :
    pairWave m r Ω p i.succ j.succ = 2 * (m 0 * m 1 / (m 0 + m 1) * r ^ 2 * deriv (deriv (double Ω i j)) (p 0 - radius (space p))) / radius (space p) := by
  have e : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (fun t => c * f t) = fun t => c * deriv f t := fun c f => funext fun t => deriv_const_mul_field _
  rw [pairWave, sourceWave_space (contDiff_pairMoment hm r Ω) hp, moment_double hm, e, e]

/-- On Kepler's circle the size of the wave is `m₀m₁/r`. -/
theorem kepler_size (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) : m 0 * m 1 / (m 0 + m 1) * r ^ 2 * Ω ^ 2 = m 0 * m 1 / r := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hM hr.ne', ← hk]; ring

/-- **Above the orbit** both polarisations have the strain `4 m₀m₁/(r R)`, a quarter turn apart: the wave is circular, at twice the orbit's rate. The statement is about the components across the third axis, at every event; they are the two polarisations for a listener on that axis. -/
theorem face_on (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) {p : Coord 4} (hp : space p ≠ 0) :
    (pairWave m r Ω p 1 1 - pairWave m r Ω p 2 2) / 2 = -(4 * m 0 * m 1 / (r * radius (space p)) * Real.cos (2 * Ω * (p 0 - radius (space p)))) ∧
      pairWave m r Ω p 1 2 = -(4 * m 0 * m 1 / (r * radius (space p)) * Real.sin (2 * Ω * (p 0 - radius (space p)))) := by
  have h11 := pairWave_space hm r Ω hp 0 0
  have h22 := pairWave_space hm r Ω hp 1 1
  have h12 := pairWave_space hm r Ω hp 0 1
  obtain ⟨d0, d1, d2, -, -⟩ := deriv2_double Ω (p 0 - radius (space p))
  have z := kepler_size hm hr hk
  have hR := radius_ne hp
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at h11 h12
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at h22 h12
  have q : 4 * m 0 * m 1 / (r * radius (space p)) = 4 * (m 0 * m 1 / r) / radius (space p) := by field_simp
  rw [h11, h22, h12, d0, d1, d2, q, ← z]
  constructor <;> ring

/-- **In the plane of the orbit**, along the first axis, one polarisation has half of that strain and the other nothing. These are the components across the first axis. -/
theorem edge_on (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) {p : Coord 4} (hp : space p ≠ 0) :
    (pairWave m r Ω p 2 2 - pairWave m r Ω p 3 3) / 2 = 2 * m 0 * m 1 / (r * radius (space p)) * Real.cos (2 * Ω * (p 0 - radius (space p))) ∧ pairWave m r Ω p 2 3 = 0 := by
  have h22 := pairWave_space hm r Ω hp 1 1
  have h33 := pairWave_space hm r Ω hp 2 2
  have h23 := pairWave_space hm r Ω hp 1 2
  obtain ⟨-, d1, -, d3, d4⟩ := deriv2_double Ω (p 0 - radius (space p))
  have z := kepler_size hm hr hk
  have hR := radius_ne hp
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at h22 h23
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at h33 h23
  have q : 2 * m 0 * m 1 / (r * radius (space p)) = 2 * (m 0 * m 1 / r) / radius (space p) := by field_simp
  rw [h22, h33, h23, d1, d3, d4, q, ← z]
  constructor <;> ring

/-! ## 4. Every function of the place -/

/-- After half an orbit the direction is the opposite one. -/
theorem dir_half {Ω : ℝ} (hΩ : Ω ≠ 0) (t : ℝ) : dir Ω (t + Real.pi / Ω) = -dir Ω t := by
  have e : Ω * (t + Real.pi / Ω) = Ω * t + Real.pi := by field_simp
  rw [dir, dir, e, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, neg_add]

/-- **The sum of what the two bodies send repeats after half an orbit exactly when the masses are equal.** `F` is any function of the place: what a unit of mass there sends, as long as it depends on the place alone and not on the speed. -/
theorem half_turn_iff (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hΩ : Ω ≠ 0) :
    (∀ (F : E3 → ℝ) (t : ℝ), ∑ i, m i * F (body m r Ω (t + Real.pi / Ω) i) = ∑ i, m i * F (body m r Ω t i)) ↔ m 0 = m 1 := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  constructor
  · intro h
    have h1 := h (fun y => y 0 ^ 3) 0
    have d : dir Ω 0 0 = 1 := by rw [(dir_coord Ω 0).1]; simp
    simp only [body, dir_half hΩ, Fin.sum_univ_two, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, d, arm, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : m 0 * m 1 * (m 1 - m 0) * r ^ 3 * (m 0 + m 1) = 0 := by
      field_simp at h1
      linear_combination (-(r ^ 3) / 2) * h1
    have h3 : m 1 - m 0 = 0 := by
      have n : m 0 * m 1 * r ^ 3 * (m 0 + m 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hm 0).ne' (hm 1).ne') (pow_ne_zero 3 hr.ne')) hM
      exact (mul_eq_zero.1 (by linear_combination h2 : m 0 * m 1 * r ^ 3 * (m 0 + m 1) * (m 1 - m 0) = 0)).resolve_left n
    linarith
  · intro h F t
    have a : arm m r 1 = -arm m r 0 := by simp only [arm, Matrix.cons_val_zero, Matrix.cons_val_one, h]
    simp only [body, dir_half hΩ, Fin.sum_univ_two, a, smul_neg, neg_smul, neg_neg, h]
    ring

end RH.PairWaves

end

#print axioms RH.PairWaves.first_cancels
#print axioms RH.PairWaves.light_dark_iff
#print axioms RH.PairWaves.second_adds
#print axioms RH.PairWaves.moment_double
#print axioms RH.PairWaves.pair_wave_vacuum
#print axioms RH.PairWaves.face_on
#print axioms RH.PairWaves.edge_on
#print axioms RH.PairWaves.half_turn_iff
