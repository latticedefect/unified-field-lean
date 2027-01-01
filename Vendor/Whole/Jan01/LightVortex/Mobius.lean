import Vendor.Whole.Jan01.LightVortex.Winding
import Vendor.Whole.Jan01.Pauli.Rung
import Vendor.Whole.Dec30.OpenEnd.Pentagon
import Vendor.Whole.Dec30.ThesisDirac.ElectronRing

/-!
# The electron as one large Möbius loop of light

Tom, 2027-01-01: "because of the defect it goes into matter mode, or pseudo matter mode, not a tight spinning ball but a large twisting mobius resonating"; and on emission and `α`: "we have the square solution". His thesis, ch. 4 §4.6.3: the defective photon that closes as a torus, after two turns (Williamson and van der Mark 1997).

`Winding.lean` ended with: a spinor has to be put beside the light. Here the twist itself does it.

**What the tree had**, used by name: the electron's ring of ten places at 197 (`RH.ThesisDirac.electron_ring`), the Möbius ring of five (`RH.OpenEnd.Pentagon.rim (−1)`), the thesis's mass (`RH.Pauli.rungMass`). Beside it: the square is the round trip, and the exponent 2 is forced (`RH.ThesisCh11.round_trip`, `born_exponent`, Tom's `born_conservation`).

**1. The twist makes matter.** Light on a loop of radius `R` that gains the phase `2πδ` once round (`Closes`).
* **`closes_iff`**: its angular momenta are `j + δ`, `j` whole. **`still_wave_iff`**: it has a wave without energy exactly if `δ` is whole. A loop without a defect has one; with any defect there is none.
* **`mobius_mass`**, `mobius_least`: with half a turn every wave has at least the energy `1/2R`, and two have just that, one each way round. `mobius_two_turns`: each comes back after two turns, with the sign `−1` after one.
* **`light_is_matter`**: light that also runs along a direction beside the loop obeys `ω² = p² + k²`: it is a body of mass `|k|` to whoever does not see the loop.

**2. The spin comes out, and the size.**
* **`mobius_spin`**: the energy of the least wave times the radius is `½`, for every size. So the loop of mass `m` has `R = 1/2m`, and two turns of it are one wave length `2π/m`.
* **`loop_is_large`**: that is the radius `a = J/m` of the ring of a Kerr hole of mass `m` and spin `½`. For the thesis's electron it is `(27/50) φ²¹⁴` times the hole's own length `Gm`, so it has no horizon.
* **`field_outside`**: the energy of the electric field beyond that radius is `α m`. So `α` is the share of the electron's energy that is outside the loop.

**3. What it gives off.** `square_closes`: the square of a wave closes after one turn. **`gives_off_light`**: between two waves of the loop the change is a wave that closes, with a whole angular momentum, and between the two least it is one.

**4. On the network at 197.** **`electron_ring_is_mobius`**: half way round its ring of ten places the electron's wave has the other sign, and on five places it is a wave of the Möbius ring of five, with the value `−2` that it has on the whole network: it goes round a Möbius ring of five, twice.

**What it teaches.** The spin of the electron does not need a ball that spins. It is the energy of one wave times the radius of the loop that it fills half of.

**What does not come out.** Why the defect of one cell in 429 makes half a turn: the half is put in, as the spinor's. The value of `m`. Any other level: the next waves of this loop have 3, 5, 7 times the energy, and no such electron is known, so the muon and the tau are not overtones of one loop but loops of another size. The magnetic moment: a charge that runs round the loop at the speed of light has half of Bohr's magneton, and the electron has one. What holds the light in the loop: here the loop is a direction beside space.

**Triviality check.** `closes_iff` is the quantisation of a wave on a circle, and `light_is_matter` is Kaluza's mass with Scherk and Schwarz's twist. `field_outside` is one integral at the radius `1/2m`. Any wave that changes its sign from place to place on a ring of ten has the first half of `electron_ring_is_mobius`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real

/-! ## 1. Light on a loop -/

/-- The wave of light with the wave number `k` along a loop. -/
def loopWave (k s : ℝ) : ℂ := Complex.exp ((k * s : ℝ) * Complex.I)

/-- It closes on the loop of radius `R` with the twist `δ`: once round it has gained the phase `2πδ`. -/
def Closes (R δ k : ℝ) : Prop := ∀ s, loopWave k (s + 2 * π * R) = Complex.exp ((2 * π * δ : ℝ) * Complex.I) * loopWave k s

/-- **The waves of a loop with the twist `δ`**: their angular momenta `k R` are `δ` and a whole number. -/
theorem closes_iff {R δ k : ℝ} : Closes R δ k ↔ ∃ j : ℤ, k * R = j + δ := by
  have hp := pi_pos
  constructor
  · intro h
    have h0 := h 0
    simp only [loopWave, zero_add, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
    have e : ((k * (2 * π * R) : ℝ) : ℂ) * Complex.I = ((2 * π * δ + j * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hj]; push_cast; ring
    have e' : k * (2 * π * R) = 2 * π * δ + j * (2 * π) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
    refine ⟨j, ?_⟩
    have : 2 * π * (k * R - (j + δ)) = 0 := by linear_combination e'
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  · rintro ⟨j, hj⟩ s
    rw [loopWave, loopWave, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    have : k * (s + 2 * π * R) = 2 * π * δ + k * s + j * (2 * π) := by linear_combination 2 * π * hj
    rw [this]; push_cast; ring

/-- **Only a defect makes a mass**: a loop has a wave without energy exactly if its twist is a whole number of turns. -/
theorem still_wave_iff (R δ : ℝ) : Closes R δ 0 ↔ ∃ j : ℤ, δ = j := by
  rw [closes_iff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨-j, by push_cast; linarith⟩
  · rintro ⟨j, hj⟩; exact ⟨-j, by push_cast; linarith⟩

/-- **The Möbius loop**: with half a turn every wave has at least the energy `1/2R`, and two have just that, one each way round. -/
theorem mobius_mass {R k : ℝ} (hR : 0 < R) (h : Closes R (1 / 2) k) : 1 / (2 * R) ≤ |k| ∧ (|k| = 1 / (2 * R) ↔ k = 1 / (2 * R) ∨ k = -(1 / (2 * R))) := by
  obtain ⟨j, hj⟩ := closes_iff.1 h
  have hk : k = (j + 1 / 2) / R := by rw [eq_div_iff hR.ne', hj]
  have hj' : (1 / 2 : ℝ) ≤ |(j : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 j with a | a
    · have : (0 : ℝ) ≤ j := by exact_mod_cast a
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  refine ⟨?_, abs_eq (by positivity)⟩
  rw [hk, abs_div, abs_of_pos hR, div_le_div_iff₀ (by positivity) hR]
  nlinarith

theorem mobius_least {R : ℝ} (hR : 0 < R) : Closes R (1 / 2) (1 / (2 * R)) ∧ Closes R (1 / 2) (-(1 / (2 * R))) := by
  constructor <;> rw [closes_iff]
  · exact ⟨0, by field_simp; norm_num⟩
  · exact ⟨-1, by field_simp; norm_num⟩

/-- **It needs two turns to come back**, and no wave of it comes back after one. -/
theorem mobius_two_turns {R k : ℝ} (h : Closes R (1 / 2) k) (s : ℝ) : loopWave k (s + 2 * π * R) = -loopWave k s ∧ loopWave k (s + 2 * (2 * π * R)) = loopWave k s := by
  have a : ∀ s, loopWave k (s + 2 * π * R) = -loopWave k s := fun s => by
    rw [h s, show ((2 * π * (1 / 2) : ℝ) : ℂ) * Complex.I = π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]; ring
  exact ⟨a s, by rw [show s + 2 * (2 * π * R) = s + 2 * π * R + 2 * π * R by ring, a, a, neg_neg]⟩

/-- **The spin is a half, for every size of the loop**: the energy `m` of the least wave, times the radius, is `½`. So the loop of mass `m` has the radius `1/2m`, and two turns of it are one wave length `2π/m`. -/
theorem mobius_spin {R m : ℝ} (hR : 0 < R) (hm : 0 < m) (h : Closes R (1 / 2) m) (least : ∀ k, Closes R (1 / 2) k → m ≤ |k|) : m * R = 1 / 2 ∧ R = 1 / (2 * m) ∧ 2 * (2 * π * R) = 2 * π / m := by
  have e : m = 1 / (2 * R) := by
    refine le_antisymm ?_ ?_
    · have := least _ (mobius_least hR).1; rwa [abs_of_pos (by positivity)] at this
    · have := (mobius_mass hR h).1; rwa [abs_of_pos hm] at this
  subst e
  refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- **The square closes after one turn**: of any wave with the sign `−1` for a turn the round trip, the wave times its conjugate, is the same after one turn (`RH.ThesisCh11.round_trip`: the square is the round trip). -/
theorem square_closes {L : ℝ} {f : ℝ → ℂ} (h : ∀ s, f (s + L) = -f s) (s : ℝ) : (starRingEnd ℂ) (f (s + L)) * f (s + L) = (starRingEnd ℂ) (f s) * f s := by
  rw [h, map_neg]; ring

/-- **What a Möbius loop gives off or takes in is light that closes**: between two of its waves the change is a wave of the loop without twist, with a whole angular momentum; between the two least it is exactly one. -/
theorem gives_off_light {R k k' : ℝ} (hR : 0 < R) (h : Closes R (1 / 2) k) (h' : Closes R (1 / 2) k') : Closes R 0 (k - k') ∧ (∀ s, loopWave (k - k') s = loopWave k s * (starRingEnd ℂ) (loopWave k' s)) ∧ (1 / (2 * R) - -(1 / (2 * R))) * R = 1 := by
  obtain ⟨i, hi⟩ := closes_iff.1 h
  obtain ⟨j, hj⟩ := closes_iff.1 h'
  refine ⟨closes_iff.2 ⟨i - j, by push_cast; linarith⟩, fun s => ?_, by field_simp; norm_num⟩
  rw [loopWave, loopWave, loopWave, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- Light that runs along `x` and round the loop. -/
def lightOn (ω p k t x s : ℝ) : ℂ := Complex.exp ((p * x + k * s - ω * t : ℝ) * Complex.I)

theorem second (c b : ℝ) (t : ℝ) : deriv (deriv fun u : ℝ => Complex.exp ((c * u + b : ℝ) * Complex.I)) t = -(c : ℂ) ^ 2 * Complex.exp ((c * t + b : ℝ) * Complex.I) := by
  have d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.exp ((c * u + b : ℝ) * Complex.I)) (c * Complex.I * Complex.exp ((c * u + b : ℝ) * Complex.I)) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => c * u + b) c u := by simpa using ((hasDerivAt_id u).const_mul c).add_const b
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    exact h2.congr_deriv (by ring)
  rw [show deriv (fun u : ℝ => Complex.exp ((c * u + b : ℝ) * Complex.I)) = fun u => c * Complex.I * Complex.exp ((c * u + b : ℝ) * Complex.I) from funext fun u => (d u).deriv]
  rw [((d t).const_mul (c * Complex.I : ℂ)).deriv]
  linear_combination (c : ℂ) ^ 2 * Complex.exp ((c * t + b : ℝ) * Complex.I) * Complex.I_sq

/-- **Light that goes round is matter to whoever does not see the loop**: it solves the equation of light exactly if its energy and its momentum along `x` are those of a body of mass `|k|`. -/
theorem light_is_matter (ω p k : ℝ) : (∀ t x s, deriv (deriv fun u => lightOn ω p k u x s) t = deriv (deriv fun u => lightOn ω p k t u s) x + deriv (deriv fun u => lightOn ω p k t x u) s) ↔ ω ^ 2 = p ^ 2 + |k| ^ 2 := by
  have a : ∀ t x s, deriv (deriv fun u => lightOn ω p k u x s) t = -(ω : ℂ) ^ 2 * lightOn ω p k t x s := fun t x s => by
    have h := second (-ω) (p * x + k * s) t
    have e : ∀ u : ℝ, p * x + k * s - ω * u = -ω * u + (p * x + k * s) := fun u => by ring
    simp only [lightOn, e]; rw [h]; push_cast; ring
  have b : ∀ t x s, deriv (deriv fun u => lightOn ω p k t u s) x = -(p : ℂ) ^ 2 * lightOn ω p k t x s := fun t x s => by
    have h := second p (k * s - ω * t) x
    have e : ∀ u : ℝ, p * u + k * s - ω * t = p * u + (k * s - ω * t) := fun u => by ring
    simp only [lightOn, e]; rw [h]
  have c : ∀ t x s, deriv (deriv fun u => lightOn ω p k t x u) s = -(k : ℂ) ^ 2 * lightOn ω p k t x s := fun t x s => by
    have h := second k (p * x - ω * t) s
    have e : ∀ u : ℝ, p * x + k * u - ω * t = k * u + (p * x - ω * t) := fun u => by ring
    simp only [lightOn, e]; rw [h]
  have n0 : lightOn ω p k 0 0 0 ≠ 0 := Complex.exp_ne_zero _
  simp only [a, b, c]
  rw [sq_abs]
  constructor
  · intro h
    have h1 : -(ω : ℂ) ^ 2 = -(p : ℂ) ^ 2 + -(k : ℂ) ^ 2 := mul_right_cancel₀ n0 (by rw [h 0 0 0]; ring)
    have h2 : (ω : ℂ) ^ 2 = (p : ℂ) ^ 2 + (k : ℂ) ^ 2 := by linear_combination -h1
    exact_mod_cast h2
  · intro h t x s
    have h2 : (ω : ℂ) ^ 2 = (p : ℂ) ^ 2 + (k : ℂ) ^ 2 := by exact_mod_cast h
    rw [h2]; ring

/-! ## 2. It is large -/

/-- **The loop is the ring of a Kerr hole**: a hole of mass `m` and spin `½` has `a = J/m`, the radius of its ring, equal to the radius of the Möbius loop of mass `m`. For the thesis's electron that is `(27/50) φ^{214}` times the length `Gm` of the hole: far past the greatest spin, so it has no horizon. -/
theorem loop_is_large {G : ℝ} (hG : 0 < G) :
    let m := RH.Pauli.rungMass G
    (1 / 2) / m = 1 / (2 * m) ∧ 1 / (2 * m) / (G * m) = 27 / 50 * goldenRatio ^ 214 ∧ G * m < 1 / (2 * m) := by
  intro m
  have hm : 0 < m := RH.Pauli.rungMass_pos hG
  have hq : G * m ^ 2 = 25 / 27 * (goldenRatio ^ 214)⁻¹ := RH.Pauli.rung_sq hG
  have hX : 1 < goldenRatio ^ 214 * (27 / 50) := by
    have h1 : (1.6 : ℝ) < goldenRatio := by
      have : (2.2 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
      rw [goldenRatio]; linarith
    have h4 : goldenRatio ^ 2 ≤ goldenRatio ^ 214 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h5 : (1.6 : ℝ) ^ 2 < goldenRatio ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith
  clear_value m
  generalize goldenRatio ^ 214 = X at hq hX ⊢
  have X0 : 0 < X := by linarith
  have h2 : 1 / (2 * m) / (G * m) = 27 / 50 * X := by
    have : 1 / (2 * m) / (G * m) = 1 / (2 * (G * m ^ 2)) := by field_simp
    rw [this, hq]; field_simp; norm_num
  exact ⟨by field_simp, h2, (one_lt_div (by positivity)).1 (by rw [h2]; linarith)⟩

/-- **`α` is the share of the electron's energy that is outside the loop.** The electric field of a charge with the strength `α`, `α/2r²` of energy for each length `dr` at the distance `r`, has beyond the radius `1/2m` the energy `α m`. -/
theorem field_outside {α m : ℝ} (hm : 0 < m) : ∫ r in Set.Ioi (1 / (2 * m)), α / (2 * r ^ 2) = α * m := by
  have h0 : 0 < 1 / (2 * m) := by positivity
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) h0
  have e : Set.EqOn (fun r : ℝ => α / (2 * r ^ 2)) (fun r => α / 2 * r ^ (-2 : ℝ)) (Set.Ioi (1 / (2 * m))) := fun r hr => by
    have hr0 : 0 < r := h0.trans hr
    simp only
    rw [rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; push_cast; field_simp
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, MeasureTheory.integral_const_mul, h, show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg h0.le, rpow_one]
  field_simp

/-! ## 3. The electron's ring on the network at 197 -/

open RH.ThesisDirac in
/-- **On its own network the electron goes round a Möbius ring of five places, twice.** Half way round its ring of ten places the wave has the other sign; and on five places it is a wave of the Möbius ring, with the value `−2` that it has on the whole network. -/
theorem electron_ring_is_mobius : (∀ k : Fin 10, eWave (ring (k + 5)) = -eWave (ring k)) ∧ (RH.OpenEnd.Pentagon.rim (-1 : ℤ)).mulVec (fun i : Fin 5 => eWave (ring (Fin.castLE (by norm_num) i))) = (-2 : ℤ) • (fun i : Fin 5 => eWave (ring (Fin.castLE (by norm_num) i))) := by
  refine ⟨by decide +kernel, ?_⟩
  funext i
  fin_cases i <;> decide +kernel

end RH.LightVortex

end

#print axioms RH.LightVortex.closes_iff
#print axioms RH.LightVortex.still_wave_iff
#print axioms RH.LightVortex.mobius_mass
#print axioms RH.LightVortex.mobius_least
#print axioms RH.LightVortex.mobius_two_turns
#print axioms RH.LightVortex.mobius_spin
#print axioms RH.LightVortex.square_closes
#print axioms RH.LightVortex.gives_off_light
#print axioms RH.LightVortex.light_is_matter
#print axioms RH.LightVortex.loop_is_large
#print axioms RH.LightVortex.field_outside
#print axioms RH.LightVortex.electron_ring_is_mobius
