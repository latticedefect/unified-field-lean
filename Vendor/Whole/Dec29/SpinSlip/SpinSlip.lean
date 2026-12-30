import Vendor.Whole.Dec26.RunningElectron.LightTorus
import Vendor.Whole.Dec26.ScratchAlpha.Wobble

/-!
# The spin's slip on the orbit is light's angle, and past `g = 2` the electron is light's torus plus its slip

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. The size of `α` is put in, through the tree's `anomaly`
(Schwinger's one loop); nothing here derives it.

Tom, 2026-12-29: "chase alpha as the defect angle"; "I think light runs at 144 or perfect.. but leptons of mas defects at 137 (alpha)"; "Spin slip in Lean", "Join the electron's slip to the
tree's light angle; α's size stays an input".

**What the tree had**, used here by name: the electron's levels in a magnetic field, `2n + 1 ∓ g/2`, and their sum (`partition`); light's torus with an angle (`light`), the electron's angle
`angle g = π(1 − g/2)` and **`electron_is_light`** for `|g| ≤ 2`; the anomaly `α/2π · η/sinh η` (`anomaly`, `wobble_at_rest`, `wobble`) and `run_and_wobble`. `LightTorus.lean` lists as not there "the levels
past `g = 2`", where the real electron is, `g = 2.0023`.

* **The slip.** `slip g = 2π(g/2 − 1)`. **`after_round`**: a momentum and a spin that turn at the frequencies of Thomas and of Bargmann, Michel and Telegdi (put in) come round together up to `γ · slip g`: the
  momentum closes, the spin is ahead by that angle. **`closes_iff`**: after `n` rounds both close exactly when `n γ · slip g` is a whole number of turns.
* **From the levels.** `pair_phase`: in the time of one orbit the level `n + 1` with spin up gains the phase `slip g` on the level `n` with spin down. `pairs_iff`: the two levels are one exactly when `g = 2`.
* **`slip_angle`**: `slip g = −2 · angle g`: the slip is light's angle, twice and backwards. `no_slip_iff`: no slip, no angle, `g = 2`.
* **`past_the_edge`**: for `2 ≤ g ≤ 6`, the electron is light's torus and one more term, made of the slip alone:
  `x cosh(gx/2)/sinh x = (x/π)² ∫ e^{−(x/π)²A} light(angle g, A) dA + 2x sinh(slip g · x/2π)`.
  **`torus_misses_iff`**: so the torus is the electron, at any one temperature, exactly when nothing slips. `slip_read`: the slip is read off the difference.
* **With `α` put in.** `slip_at_rest`: with `g = 2(1 + anomaly α 0)` the slip is `α` radians. **`electron_alpha`**: the electron is light's torus with the angle `−α/2`, plus `2x sinh(αx/2π)`.
  `whole_turn`: the spin gains one whole turn in a round when `γα = 2π`. `anomaly_is_light`: at a kick `η` the anomaly is `α/2π` times light's torus with the angle `π`.

**What it teaches.** Up to `g = 2` the electron is light with an angle and nothing else. Past it one level, the lowest, has gone below zero; light's torus cannot follow, it has only `|1 − g/2|`, and what is
left over is exactly that level against its mirror image, `e^{ax} − e^{−ax}` with `2πa` the slip. So the part of the electron that is not light is the slip, and to first order the slip is `α`.

**Triviality check.** `slip_angle` is one line, a comparison of two definitions made on different days: one from light's vacuum angle, one from a turning spin; `after_round` and `pair_phase` are why the name is
right. `slip_at_rest` is the tree's `α/2π` times `2π`. The content is `past_the_edge`: the torus does not see the sign of its angle, so past `g = 2` it is the electron with the magnet `4 − g`, and
the two electrons differ by the slip term at every temperature. The slip is the same for every charged lepton at this order: it does not measure the mass.

What is not here: a value for `α`; the second loop, which takes the measured slip to `1/137.24`; the electron past `g = 6`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory RH.RunningElectron

/-! ## The slip -/

/-- What the spin gains on the orbit in one round, at rest: `2π(g/2 − 1)`. -/
def slip (g : ℝ) : ℝ := 2 * π * (g / 2 - 1)

/-- **The slip is light's angle, twice and backwards.** -/
theorem slip_angle (g : ℝ) : slip g = -2 * angle g := by rw [slip, angle]; ring

/-- No slip, no angle, and Dirac's `g = 2` are one condition. -/
theorem no_slip_iff (g : ℝ) : (slip g = 0 ↔ g = 2) ∧ (angle g = 0 ↔ g = 2) := by
  have hp := pi_pos.ne'
  constructor
  · rw [slip, mul_eq_zero, or_iff_right (by positivity)]; constructor <;> intro h <;> linarith
  · rw [angle, mul_eq_zero, or_iff_right hp]; constructor <;> intro h <;> linarith

/-- A quantity that turns at a constant rate. -/
theorem turning {f : ℝ → ℂ} {c : ℂ} (h : ∀ t, HasDerivAt f (c * f t) t) (t : ℝ) : f t = Complex.exp (c * t) * f 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(c * s)) * f s) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => -(c * (s : ℂ))) (-c) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).fun_neg
    refine (h1.cexp.mul (h s)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

section Round

variable {g γ ω : ℝ} {p s : ℝ → ℂ}

/-- **After one round the momentum has closed and the spin is ahead by `γ · slip g`.** The momentum turns at `ω/γ`, the spin at `ω(1/γ + g/2 − 1)` (Thomas; Bargmann, Michel and Telegdi: put in), and
`2πγ/ω` is the time of a round. -/
theorem after_round (hγ : γ ≠ 0) (hω : ω ≠ 0) (hp : ∀ t, HasDerivAt p (((ω / γ : ℝ) : ℂ) * Complex.I * p t) t)
    (hs : ∀ t, HasDerivAt s (((ω * (1 / γ + g / 2 - 1) : ℝ) : ℂ) * Complex.I * s t) t) :
    p (2 * π * γ / ω) = p 0 ∧ s (2 * π * γ / ω) = Complex.exp ((γ * slip g : ℝ) * Complex.I) * s 0 := by
  constructor
  · rw [turning hp, show ((ω / γ : ℝ) : ℂ) * Complex.I * ((2 * π * γ / ω : ℝ) : ℂ) = 2 * π * Complex.I by
      have : ω / γ * (2 * π * γ / ω) = 2 * π := by field_simp
      rw [mul_right_comm, ← Complex.ofReal_mul, this]; push_cast; ring, Complex.exp_two_pi_mul_I, one_mul]
  · rw [turning hs, show ((ω * (1 / γ + g / 2 - 1) : ℝ) : ℂ) * Complex.I * ((2 * π * γ / ω : ℝ) : ℂ) =
        2 * π * Complex.I + (γ * slip g : ℝ) * Complex.I by
      have : ω * (1 / γ + g / 2 - 1) * (2 * π * γ / ω) = 2 * π + γ * slip g := by rw [slip]; field_simp; ring
      rw [mul_right_comm, ← Complex.ofReal_mul, this]; push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- **After `n` rounds the spin has closed too exactly when `n γ · slip g` is a whole number of turns.** -/
theorem closes_iff (n : ℕ) : Complex.exp ((γ * slip g : ℝ) * Complex.I) ^ n = 1 ↔ ∃ k : ℤ, n * (γ * slip g) = 2 * π * k := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have h2 : ((n * (γ * slip g) : ℝ) : ℂ) * Complex.I = ((2 * π * k : ℝ) : ℂ) * Complex.I := by push_cast at h ⊢; linear_combination h
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  · intro h
    have h2 : ((n * (γ * slip g) : ℝ) : ℂ) = ((2 * π * k : ℝ) : ℂ) := congrArg _ h
    push_cast at h2 ⊢; linear_combination Complex.I * h2

end Round

/-! ## The slip from the levels -/

/-- The level `n` with the spin up, in the units of `RH.RunningElectron.partition`. -/
def up (g : ℝ) (n : ℕ) : ℝ := 2 * n + 1 - g / 2

/-- The level `n` with the spin down. -/
def down (g : ℝ) (n : ℕ) : ℝ := 2 * n + 1 + g / 2

/-- They are the levels the tree sums. -/
theorem levels_sum (g : ℝ) {x : ℝ} (hx : 0 < x) : HasSum (fun n => exp (-x * up g n) + exp (-x * down g n)) (cosh (g * x / 2) / sinh x) :=
  partition g hx

/-- **In the time of one orbit the level `n + 1` up gains the phase `slip g` on the level `n` down.** A step of the orbit is 2 in these units, so the time of an orbit is `π`. -/
theorem pair_phase (g : ℝ) (n : ℕ) :
    Complex.exp (-(up g (n + 1) * π : ℝ) * Complex.I) = Complex.exp ((slip g : ℝ) * Complex.I) * Complex.exp (-(down g n * π : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1
  rw [up, down, slip]; push_cast; ring

/-- The two levels are one exactly when `g = 2`. -/
theorem pairs_iff (g : ℝ) (n : ℕ) : up g (n + 1) = down g n ↔ g = 2 := by
  rw [up, down]; push_cast; constructor <;> intro h <;> linarith

/-! ## Past `g = 2` -/

/-- Light's torus does not see the sign of its angle. -/
theorem light_even (θ A : ℝ) : light (-θ) A = light θ A := by simp only [light, mul_neg, cos_neg]

/-- So it cannot tell the magnet `g` from `4 − g`. -/
theorem angle_mirror (g : ℝ) : angle (4 - g) = -angle g := by rw [angle, angle]; ring

/-- Two electrons with the magnets `g` and `4 − g` differ by the slip. -/
theorem mirror_electrons (g : ℝ) {x : ℝ} (hx : 0 < x) :
    cosh (g * x / 2) / sinh x - cosh ((4 - g) * x / 2) / sinh x = 2 * sinh (slip g * x / (2 * π)) := by
  have hs := (sinh_pos_iff.2 hx).ne'
  have hp := pi_pos.ne'
  have e : slip g * x / (2 * π) = (g / 2 - 1) * x := by rw [slip]; field_simp
  rw [e, ← sub_div, div_eq_iff hs, show g * x / 2 = x + (g / 2 - 1) * x by ring, show (4 - g) * x / 2 = x - (g / 2 - 1) * x by ring, cosh_add, cosh_sub]
  ring

/-- **Past the edge the electron is light's torus plus its slip.** -/
theorem past_the_edge {g : ℝ} (h2 : 2 ≤ g) (h6 : g ≤ 6) {x : ℝ} (hx : 0 < x) :
    x * (cosh (g * x / 2) / sinh x) =
      (x / π) ^ 2 * (∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (angle g) A) + 2 * x * sinh (slip g * x / (2 * π)) := by
  have h := electron_is_light (g := 4 - g) (abs_le.2 ⟨by linarith, by linarith⟩) hx
  simp only [angle_mirror, light_even] at h
  rw [← h]
  linear_combination x * mirror_electrons g hx

/-- **The torus is the electron exactly when nothing slips**, at any one temperature. -/
theorem torus_misses_iff {g : ℝ} (h2 : 2 ≤ g) (h6 : g ≤ 6) {x : ℝ} (hx : 0 < x) :
    x * (cosh (g * x / 2) / sinh x) = (x / π) ^ 2 * (∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (angle g) A) ↔ slip g = 0 := by
  rw [past_the_edge h2 h6 hx, add_eq_left, mul_eq_zero, or_iff_right (by positivity), sinh_eq_zero, div_eq_zero_iff,
    or_iff_left (by positivity), mul_eq_zero, or_iff_left hx.ne']

/-- **The slip read off**: from the electron, light's torus and the temperature. -/
theorem slip_read {g : ℝ} (h2 : 2 ≤ g) (h6 : g ≤ 6) {x : ℝ} (hx : 0 < x) :
    slip g = 2 * π / x * arsinh ((x * (cosh (g * x / 2) / sinh x) -
      (x / π) ^ 2 * (∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (angle g) A)) / (2 * x)) := by
  have hp := pi_pos.ne'
  rw [past_the_edge h2 h6 hx, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity), arsinh_sinh]
  field_simp

/-! ## With `α` put in -/

/-- The electron's magnet with the anomaly of one loop, at rest: `2(1 + α/2π)`. The size of `α` is an input. -/
def magnet (α : ℝ) : ℝ := 2 * (1 + anomaly α 0)

/-- **The slip is `α` radians a round.** -/
theorem slip_at_rest (α : ℝ) : slip (magnet α) = α := by
  have hp := pi_pos.ne'
  rw [slip, magnet, wobble_at_rest]; field_simp; ring

/-- And light's angle is `−α/2`. -/
theorem angle_at_rest (α : ℝ) : angle (magnet α) = -(α / 2) := by
  have h := slip_angle (magnet α)
  rw [slip_at_rest] at h; linarith

/-- **The electron with its anomaly is light's torus with the angle `−α/2`, plus `2x sinh(αx/2π)`**, for `0 ≤ α ≤ 4π`. -/
theorem electron_alpha {α : ℝ} (h0 : 0 ≤ α) (h4 : α ≤ 4 * π) {x : ℝ} (hx : 0 < x) :
    x * (cosh (magnet α * x / 2) / sinh x) =
      (x / π) ^ 2 * (∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (-(α / 2)) A) + 2 * x * sinh (α * x / (2 * π)) := by
  have hm : magnet α = 2 + α / π := by
    have hp := pi_pos.ne'
    rw [magnet, wobble_at_rest]; field_simp
  have h2 : 2 ≤ magnet α := by rw [hm]; have : 0 ≤ α / π := by positivity
                               linarith
  have h6 : magnet α ≤ 6 := by
    have : α / π ≤ 4 := (div_le_iff₀ pi_pos).2 h4
    rw [hm]; linarith
  have h := past_the_edge h2 h6 hx
  rwa [slip_at_rest, angle_at_rest] at h

/-- **A whole turn more in a round** when `γα = 2π`. -/
theorem whole_turn {α γ : ℝ} : γ * slip (magnet α) = 2 * π ↔ γ * α = 2 * π := by rw [slip_at_rest]

/-- **At a kick `η` the anomaly is `α/2π` times light's torus with the angle `π`**, over every area. -/
theorem anomaly_is_light (α : ℝ) {η : ℝ} (hη : 0 < η) :
    anomaly α η = α / (2 * π) * ((η / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(η / π) ^ 2 * A) * light π A) := by
  rw [wobble α hη, (run_and_wobble hη).2]

end RH.SpinSlip

end
