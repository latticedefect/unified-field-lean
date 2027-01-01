import Vendor.Whole.Dec25.HiggsTorus.HiggsTorus

/-!
# Two patterns of arms that turn against each other

Tom, 2027-01-01: "don't we have two wave patterns turning", "we're checking the math". The approximate profile of Alpöge and Buckmaster (*Finite-time blow-up for the Navier–Stokes equations*, version of 31 December 2026, Appendix C) is built from two patterns of `19` arms that turn about one axis in opposite senses, each by one arm spacing in the period `S`; every other harmonic is a product of harmonics of the two. Here are those harmonics as the tree's `RH.HiggsTorus.arms`, for any number `m` of arms.

* `harmonic m S a b c`: `a` times the first pattern and `b` times the second: `m (a + b)` arms, at the frequency `(b − a) 2π/S`.
* **`harmonic_home`**: every one of them comes home after **half** a period, turned by half an arm spacing `π/m`. This is the symmetry the paper states for its field.
* **`harmonic_mass`**: the mass of that turn is `4`, the vortex's, if `a + b` is odd, and `0` if it is even. So each of the two patterns is as heavy as can be (`first_is_vortex`, `second_is_vortex`), and it is not true of the whole profile.
* **`half_turn_swaps`**: the half-turn about a level axis, `φ ↦ −φ`, exchanges the two patterns.
* **`meet_still`**: where the two patterns meet they make `2m` arms that stand still; **`meet_round`**: and a part with no arms that beats with the period `S/2`, twice as fast.

**Triviality check.** Exponentials add. What is checked is that the paper's symmetry, its statement on the half-turn and its statement that the mean round the axis has the period `S/2` follow from the two patterns alone, and which part of the profile has the vortex's mass.

**Not here.** That there is a flow with these patterns. Any link of the two patterns to the two hands of light (`RH.LightVortex.hands_push`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open RH.HiggsTorus
open scoped ComplexConjugate

/-- **A harmonic of two patterns** of `m` arms that turn by one spacing in the time `S`, the first forwards and the second backwards: `a` of the first and `b` of the second. -/
def harmonic (m : ℤ) (S : ℝ) (a b : ℤ) (c : ℂ) : ℝ → ℝ → ℂ := arms (m * (a + b)) ((b - a) * (2 * Real.pi / S)) c

variable {m : ℤ} {S : ℝ}

/-- **Every harmonic comes home after half a period, turned by half an arm spacing.** -/
theorem harmonic_home (hm : m ≠ 0) (hS : S ≠ 0) (a b : ℤ) (c : ℂ) (s φ : ℝ) : harmonic m S a b c (s + S / 2) φ = harmonic m S a b c s (φ - Real.pi / m) := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  unfold harmonic arms
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨b, ?_⟩
  have e : (b - a) * (2 * Real.pi / S) * (s + S / 2) + ((m * (a + b) : ℤ) : ℝ) * φ = (b - a) * (2 * Real.pi / S) * s + ((m * (a + b) : ℤ) : ℝ) * (φ - Real.pi / m) + b * (2 * Real.pi) := by
    push_cast; field_simp; ring
  rw [e]; push_cast; ring

/-- **The mass of the half return**: the vortex's for an odd number of patterns, none for an even one. -/
theorem harmonic_mass (hm : m ≠ 0) (a b : ℤ) : massSq (-(((m * (a + b) : ℤ) : ℝ) * (Real.pi / m)) / 2) = if Odd (a + b) then 4 else 0 := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have e : -(((m * (a + b) : ℤ) : ℝ) * (Real.pi / m)) / 2 = -(((a + b : ℤ) : ℝ) * Real.pi / 2) := by push_cast; field_simp
  rw [massSq_eq, e, Real.sin_neg]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have e2 : ((a + b : ℤ) : ℝ) * Real.pi / 2 = Real.pi / 2 + k * Real.pi := by rw [hk]; push_cast; ring
    have h2 : Real.cos (((a + b : ℤ) : ℝ) * Real.pi / 2) = 0 := Real.cos_eq_zero_iff.2 ⟨k, by rw [e2]; ring⟩
    nlinarith [Real.sin_sq_add_cos_sq (((a + b : ℤ) : ℝ) * Real.pi / 2)]
  · obtain ⟨k, hk⟩ := Int.not_odd_iff_even.1 h
    have e2 : ((a + b : ℤ) : ℝ) * Real.pi / 2 = k * Real.pi := by rw [hk]; push_cast; ring
    rw [e2, Real.sin_int_mul_pi]; norm_num

theorem first_is_vortex (hm : m ≠ 0) : massSq (-(((m * (1 + 0) : ℤ) : ℝ) * (Real.pi / m)) / 2) = 4 := by rw [harmonic_mass hm]; exact if_pos (by decide)
theorem second_is_vortex (hm : m ≠ 0) : massSq (-(((m * (0 + 1) : ℤ) : ℝ) * (Real.pi / m)) / 2) = 4 := by rw [harmonic_mass hm]; exact if_pos (by decide)

/-- **The half-turn exchanges the two patterns.** -/
theorem half_turn_swaps (a b : ℤ) (c : ℂ) (s φ : ℝ) : harmonic m S a b c s (-φ) = conj (harmonic m S b a (conj c) s φ) := by
  simp only [harmonic, arms, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
  congr 2; push_cast; ring

/-- **Where the patterns meet, `2m` arms stand still.** -/
theorem meet_still (c d : ℂ) (s φ : ℝ) : harmonic m S 1 0 c s φ * harmonic m S 0 1 d s φ = arms (2 * m) 0 (c * d) s φ := by
  simp only [harmonic, arms]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **And a part with no arms beats**, the same all the way round. -/
theorem meet_round (c d : ℂ) (s φ : ℝ) : harmonic m S 0 1 c s φ * conj (harmonic m S 1 0 d s φ) = arms 0 (2 * (2 * Real.pi / S)) (c * conj d) s φ := by
  simp only [harmonic, arms, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **What has no arms has the period `S/2`.** -/
theorem round_period (hm : m ≠ 0) (hS : S ≠ 0) (a : ℤ) (c : ℂ) (s φ : ℝ) : harmonic m S a (-a) c (s + S / 2) φ = harmonic m S a (-a) c s φ := by
  rw [harmonic_home hm hS]; simp [harmonic, arms]

end RH.LightVortex

end

#print axioms RH.LightVortex.harmonic_home
#print axioms RH.LightVortex.harmonic_mass
#print axioms RH.LightVortex.half_turn_swaps
#print axioms RH.LightVortex.meet_still
#print axioms RH.LightVortex.meet_round
#print axioms RH.LightVortex.round_period
