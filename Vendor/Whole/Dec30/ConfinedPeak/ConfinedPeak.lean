import Vendor.Whole.Dec28.Hysteresis.Ladder
import Vendor.Whole.Dec29.TrappedLight.TrappedWave

/-!
# Confinement is strongest at `s = ½`, where light is trapped, and lasts until `s = 1`, where light is free

Tom, 2026-12-30: "and light is on the line, and mass is off the line, which is mass and confinement until"; "put the confinement peak at s = ½ in lean"; "prove this all in line explicity".

So the whole chain is proved here from the definitions, each step in place. From the tree come only definitions: the single-letter partition function `RH.HawkingPage.z` and the rung's `RH.HawkingPage.yRung`, the potential `RH.Hysteresis.landau`, `RH.TrappedLight.Trapped`, the event `RH.PenroseSky.event`, and `YangMills.SurfaceGravity.velocity`.

**Already in the tree**, and proved again here only because it was asked for in line: the peak at `D = 2` (`RH.HawkingRungs.polyakovMass_le_one`), the loop's mass (`polyakovMass_low`), the well (`RH.Hysteresis.confined_well_iff`, `rung_confined_iff`), trapped light on the line (`RH.TrappedLight.trapped_iff`), free light (`free_is_vacuum`), the least value (`RH.LightCone.rest_frame`), the turning beam (`RH.TrappedLight.beam_latitude`), two opposite rays as one body (`RH.SpinSlip.mass_of_sides`).

**1. The loop.** `loopMass s` is the Polyakov loop's mass squared on the line `Re = s`, the rung `D = 4s`. With `t = √(4s − 1)`:
* `loss`: `1 − loopMass s = (t − 1)²(t + 2)/2`, a square, so the top is flat. **`peak`**: it is `1` at `s = ½`, at most `1` on `s ≥ ¼`, and `1` only there.
* `closed_form`: `loopMass s = 2 √(4s − 1) (1 − s)`. **`rises`**, **`falls`**: strictly up from `¼` to `½`, strictly down from `½` on. `ends`: `0` at `¼` and at `1`.
* **`confined_until`**: the confined phase is a well exactly while `s < 1`.

**2. One body at a prime.** Take `p^s` and `p^(1−s)` as the energies of two opposite rays.
* **`one_body`**: they add to one body of mass squared `4p`, whatever the real `s`. `moves`: its velocity is `tanh((s − ½) log p)`; **`at_rest`**: it is at rest exactly at `s = ½`.
* `least`: its energy `p^s + p^(1−s)` is at least `2√p`, its mass, with equality exactly at `s = ½`; `grows`: it grows strictly from there; **`free`**: it is free light's `p + 1` exactly at `s = 0` and `s = 1`.

**3. On the line it turns.** `same_mass`: `(p^s + p^(1−s))² − (p^s − p^(1−s))² = 4p` at every complex `s`.
* **`turns`**: at `s = ½ + iγ`, with `θ = γ log p`, the energy is `2√p cos θ` and the momentum is `2√p sin θ · i`, imaginary. `under_its_mass`: the energy is under the mass exactly when `sin θ ≠ 0`.

**4. The chain.** `trapped`: light is trapped exactly when `Re σ = ½`. **`chain`**: light is trapped, and the body is at rest, exactly where the loop is heaviest; past the line the loop gets lighter as the energy grows; and the confined phase ends, and the loop is massless, exactly where the value is free light's.

**What it teaches.** Mass is not what is off the line: the mass is `2√p` at every real `s`, and what `s − ½` adds is motion. The line is where the body is at rest, where light is trapped and where confinement is strongest, and `s = 1` is where confinement ends and the value is free light's.

**Triviality check.** `chain` puts conditions side by side that each hold exactly at `s = ½`, or exactly at `s = 1`. No map is made from the loop to the body. Reading `p^s`, `p^(1−s)` as energies of rays is a choice, and at complex `s` the energy and the momentum are only the sum and the difference.

**What is not here.** The gauge theory is `N = 4` Yang–Mills on `S³` at zero coupling, put on the ladder by `yRung`. Nothing here is about the four-dimensional lattice at weak coupling, where confinement is open, and no zero of `ζ` is placed by it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ConfinedPeak

open Real Set Filter Topology
open RH.PenroseSky (event)
open YangMills.SurfaceGravity (velocity)
open RH.Hysteresis (landau)
open RH.TrappedLight (Trapped)

/-! ## 1. The loop -/

/-- **The mass squared of the Polyakov loop on the line `Re = s`**, the rung `D = 4s` of the ladder. -/
def loopMass (s : ℝ) : ℝ := 1 - RH.HawkingPage.z (RH.HawkingPage.yRung (4 * s))

/-- **What is lost away from the peak**, from the definitions: with `t = √(4s − 1)` the rung has `y = (t − 1)/(t + 1)`, so `1 − y = 2/(t + 1)`, `3 − y = (2t + 4)/(t + 1)`, and `z(y) = 2y²(3 − y)/(1 − y)³` is `(t − 1)²(t + 2)/2`. -/
theorem loss (s : ℝ) : 1 - loopMass s = (√(4 * s - 1) - 1) ^ 2 * (√(4 * s - 1) + 2) / 2 := by
  have ht := Real.sqrt_nonneg (4 * s - 1)
  rw [loopMass, sub_sub_cancel, RH.HawkingPage.z, RH.HawkingPage.yRung]
  generalize √(4 * s - 1) = t at *
  have h1 : t + 1 ≠ 0 := by linarith
  have e1 : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have e3 : 3 - (t - 1) / (t + 1) = (2 * t + 4) / (t + 1) := by field_simp; ring
  rw [e1, e3]; field_simp; ring

/-- In `t = √(4s − 1)` the mass is `t(3 − t²)/2`. -/
theorem in_t (s : ℝ) : loopMass s = √(4 * s - 1) * (3 - √(4 * s - 1) ^ 2) / 2 := by
  linear_combination -(loss s)

/-- And in `s` it is `2 √(4s − 1) (1 − s)`. -/
theorem closed_form {s : ℝ} (hs : 1 / 4 ≤ s) : loopMass s = 2 * √(4 * s - 1) * (1 - s) := by
  rw [in_t, Real.sq_sqrt (by linarith)]; ring

/-- **Confinement is strongest at `s = ½`, and only there.** -/
theorem peak : loopMass (1 / 2) = 1 ∧ IsMaxOn loopMass (Ici (1 / 4)) (1 / 2) ∧ ∀ s, 1 / 4 ≤ s → (loopMass s = 1 ↔ s = 1 / 2) := by
  have h1 : loopMass (1 / 2) = 1 := by
    have h : 1 - loopMass (1 / 2) = 0 := by
      rw [loss, show (4 * (1 / 2) - 1 : ℝ) = 1 by norm_num, Real.sqrt_one]; norm_num
    linarith
  refine ⟨h1, isMaxOn_iff.2 fun s _ => ?_, fun s hs => ⟨fun h => ?_, fun h => by rw [h, h1]⟩⟩
  · -- the loss is a square times a positive number
    have h2 : 0 ≤ 1 - loopMass s := by rw [loss]; positivity
    linarith
  · -- no loss forces `t = 1`, and `t² = 4s − 1`
    have h2 := loss s
    rw [h, sub_self] at h2
    have h3 : 0 < √(4 * s - 1) + 2 := by positivity
    have h4 : (√(4 * s - 1) - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.1 (show (√(4 * s - 1) - 1) ^ 2 * (√(4 * s - 1) + 2) = 0 by linarith) with h5 | h5
      · exact h5
      · exact absurd h5 h3.ne'
    have h5 : √(4 * s - 1) = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]
    have h6 : √(4 * s - 1) ^ 2 = 4 * s - 1 := Real.sq_sqrt (by linarith)
    rw [h5] at h6; linarith

/-- **It rises strictly up to the line**: for `t < u ≤ 1`, `u(3 − u²) − t(3 − t²) = (u − t)(3 − u² − ut − t²) > 0`. -/
theorem rises : StrictMonoOn loopMass (Icc (1 / 4) (1 / 2)) := by
  intro a ha b hb hab
  rw [in_t, in_t]
  have h0 := Real.sqrt_nonneg (4 * a - 1)
  have h1 : √(4 * a - 1) < √(4 * b - 1) := Real.sqrt_lt_sqrt (by linarith [ha.1]) (by linarith)
  have h2 : √(4 * b - 1) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 4 * b - 1 ≤ 1 by linarith [hb.2])
    rwa [Real.sqrt_one] at h
  generalize √(4 * a - 1) = t at *
  generalize √(4 * b - 1) = u at *
  have h3 : 0 < 3 - (u ^ 2 + u * t + t ^ 2) := by nlinarith
  have h4 : 0 < (u - t) * (3 - (u ^ 2 + u * t + t ^ 2)) := mul_pos (sub_pos.2 h1) h3
  have h5 : u * (3 - u ^ 2) - t * (3 - t ^ 2) = (u - t) * (3 - (u ^ 2 + u * t + t ^ 2)) := by ring
  linarith

/-- **It falls strictly from the line on**: for `1 ≤ t < u` the same factor is negative. -/
theorem falls : StrictAntiOn loopMass (Ici (1 / 2)) := by
  intro a ha b hb hab
  have ha' : 1 / 2 ≤ a := ha
  rw [in_t, in_t]
  have h1 : √(4 * a - 1) < √(4 * b - 1) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h2 : 1 ≤ √(4 * a - 1) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 4 * a - 1 by linarith)
    rwa [Real.sqrt_one] at h
  generalize √(4 * a - 1) = t at *
  generalize √(4 * b - 1) = u at *
  have h3 : 0 < u ^ 2 + u * t + t ^ 2 - 3 := by nlinarith
  have h4 : 0 < (u - t) * (u ^ 2 + u * t + t ^ 2 - 3) := mul_pos (sub_pos.2 h1) h3
  have h5 : t * (3 - t ^ 2) - u * (3 - u ^ 2) = (u - t) * (u ^ 2 + u * t + t ^ 2 - 3) := by ring
  linarith

/-- The loop is massless at both ends, `s = ¼` and `s = 1`. -/
theorem ends : loopMass (1 / 4) = 0 ∧ loopMass 1 = 0 := by
  constructor
  · rw [closed_form le_rfl, show (4 * (1 / 4) - 1 : ℝ) = 0 by norm_num, Real.sqrt_zero]; ring
  · rw [closed_form (by norm_num)]; ring

/-- Between them, and only there, its mass squared is positive. -/
theorem massive_iff {s : ℝ} (hs : 1 / 4 < s) : 0 < loopMass s ↔ s < 1 := by
  have ht : 0 < 2 * √(4 * s - 1) := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  rw [closed_form hs.le, mul_pos_iff_of_pos_left ht, sub_pos]

/-- **The potential `m u² − B u⁴` has a well at `u = 0` exactly when `m > 0`.** If `m ≤ 0` every `u ≠ 0` is lower; if `m > 0` it is `u²(m − Bu²) ≥ 0` near `0`. -/
theorem well {m B : ℝ} (hB : 0 < B) : IsLocalMin (landau m B) 0 ↔ 0 < m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), landau m B 0 ≤ landau m B u := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hu0⟩ := (h1.and self_mem_nhdsWithin).exists
    have hu0' : u ≠ 0 := hu0
    have h4 : 0 < u ^ 4 := Even.pow_pos (by decide) hu0'
    have h2 : m * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg u)
    simp only [landau] at hu
    nlinarith [mul_pos hB h4]
  · intro hm
    have ht : Tendsto (fun u : ℝ => B * u ^ 2) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pow 2).const_mul B).tendsto (0 : ℝ)
      simpa using this
    filter_upwards [ht.eventually (gt_mem_nhds hm)] with u hu
    simp only [landau]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu.le)]

/-- **Confined until `s = 1`**: the confined phase is a well exactly while `s < 1`. -/
theorem confined_until {B : ℝ} (hB : 0 < B) {s : ℝ} (hs : 1 / 4 < s) : IsLocalMin (landau (loopMass s) B) 0 ↔ s < 1 :=
  (well hB).trans (massive_iff hs)

/-! ## 2. One body at a prime -/

/-- `p^s = √p e^((s − ½) log p)`. -/
theorem ahead {p : ℝ} (hp : 0 < p) (s : ℝ) : p ^ s = √p * exp ((s - 1 / 2) * log p) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp s, Real.rpow_def_of_pos hp (1 / 2), ← Real.exp_add]
  congr 1; ring

/-- `p^(1−s) = √p e^(−(s − ½) log p)`. -/
theorem behind {p : ℝ} (hp : 0 < p) (s : ℝ) : p ^ (1 - s) = √p * exp (-((s - 1 / 2) * log p)) := by
  rw [ahead hp, show (1 - s - 1 / 2) * log p = -((s - 1 / 2) * log p) by ring]

theorem product {p : ℝ} (hp : 0 < p) (s : ℝ) : p ^ s * p ^ (1 - s) = p := by
  rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]

/-- The energy. -/
theorem energy {p : ℝ} (hp : 0 < p) (s : ℝ) : p ^ s + p ^ (1 - s) = 2 * √p * cosh ((s - 1 / 2) * log p) := by
  rw [ahead hp s, behind hp s, Real.cosh_eq]; ring

/-- The momentum. -/
theorem momentum {p : ℝ} (hp : 0 < p) (s : ℝ) : p ^ s - p ^ (1 - s) = 2 * √p * sinh ((s - 1 / 2) * log p) := by
  rw [ahead hp s, behind hp s, Real.sinh_eq]; ring

/-- **The two rays are one body, and its mass squared is `4p` at every real `s`.** -/
theorem one_body {p : ℝ} (hp : 0 < p) (s : ℝ) :
    event (p ^ s) 0 0 (p ^ s) + event (p ^ (1 - s)) 0 0 (-p ^ (1 - s)) = event (p ^ s + p ^ (1 - s)) 0 0 (p ^ s - p ^ (1 - s)) ∧
      (event (p ^ s + p ^ (1 - s)) 0 0 (p ^ s - p ^ (1 - s))).det = ((4 * p : ℝ) : ℂ) := by
  have h := product hp s
  generalize p ^ s = x at *
  generalize p ^ (1 - s) = y at *
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [event]
  · have hd : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.det = X 0 0 * X 1 1 - X 0 1 * X 1 0 := fun X => by convert Matrix.det_fin_two X
    rw [hd]
    show ((x + y + (x - y) : ℝ) : ℂ) * ((x + y - (x - y) : ℝ) : ℂ) - (((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * (((0 : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) = _
    rw [← h]; push_cast; ring

/-- **Its velocity is `tanh((s − ½) log p)`.** -/
theorem moves {p : ℝ} (hp : 0 < p) (s : ℝ) : velocity (p ^ s) (p ^ (1 - s)) = tanh ((s - 1 / 2) * log p) := by
  have h : 2 * √p ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 hp)).ne'
  rw [velocity, momentum hp, energy hp, mul_div_mul_left _ _ h, Real.tanh_eq_sinh_div_cosh]

/-- **It is at rest exactly on the line.** -/
theorem at_rest {p : ℝ} (hp : 1 < p) (s : ℝ) : velocity (p ^ s) (p ^ (1 - s)) = 0 ↔ s = 1 / 2 := by
  rw [moves (by linarith), Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left (Real.cosh_pos _).ne', Real.sinh_eq_zero,
    mul_eq_zero, or_iff_left (Real.log_pos hp).ne', sub_eq_zero]

/-- **The energy is at least the mass `2√p`, and equal to it exactly on the line.** -/
theorem least {p : ℝ} (hp : 1 < p) (s : ℝ) : 2 * √p ≤ p ^ s + p ^ (1 - s) ∧ (p ^ s + p ^ (1 - s) = 2 * √p ↔ s = 1 / 2) := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < 2 * √p := mul_pos two_pos (Real.sqrt_pos.2 hp0)
  rw [energy hp0]
  refine ⟨le_mul_of_one_le_right hm.le (Real.one_le_cosh _), fun h => ?_, fun h => by rw [h, sub_self, zero_mul, Real.cosh_zero, mul_one]⟩
  by_contra hs
  have h1 : 1 < cosh ((s - 1 / 2) * log p) := Real.one_lt_cosh.2 (mul_ne_zero (sub_ne_zero.2 hs) (Real.log_pos hp).ne')
  exact (lt_mul_of_one_lt_right hm h1).ne' h

/-- **From the line on the energy grows**, at every prime. -/
theorem grows {p : ℝ} (hp : 1 < p) {s s' : ℝ} (hs : 1 / 2 ≤ s) (h : s < s') : p ^ s + p ^ (1 - s) < p ^ s' + p ^ (1 - s') := by
  have hp0 : 0 < p := by linarith
  have hL := Real.log_pos hp
  have hm : 0 < 2 * √p := mul_pos two_pos (Real.sqrt_pos.2 hp0)
  rw [energy hp0, energy hp0]
  refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 ?_) hm
  rw [abs_of_nonneg (mul_nonneg (by linarith) hL.le), abs_of_nonneg (mul_nonneg (by linarith) hL.le)]
  exact mul_lt_mul_of_pos_right (by linarith) hL

/-- **The energy is free light's `p + 1` exactly at `s = 0` and `s = 1`**: `(p^s − 1)(p^(1−s) − 1) = p + 1 − (p^s + p^(1−s))`. -/
theorem free {p : ℝ} (hp : 1 < p) (s : ℝ) : p ^ s + p ^ (1 - s) = p + 1 ↔ s = 0 ∨ s = 1 := by
  have hp0 : 0 < p := by linarith
  have one : ∀ x : ℝ, p ^ x = 1 ↔ x = 0 := fun x => by
    rw [Real.rpow_def_of_pos hp0, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right (Real.log_pos hp).ne']
  have h := product hp0 s
  have e : p ^ s + p ^ (1 - s) = p + 1 ↔ (p ^ s - 1) * (p ^ (1 - s) - 1) = 0 := by
    constructor <;> intro hh <;> linarith
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero, one, one, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-! ## 3. On the line it turns -/

/-- `p^s = √p e^((s − ½) log p)` at every complex `s`. -/
theorem ahead_complex {p : ℝ} (hp : 0 < p) (s : ℂ) : (p : ℂ) ^ s = (√p : ℝ) * Complex.exp ((s - 1 / 2) * (log p : ℝ)) := by
  have hs : ((√p : ℝ) : ℂ) = Complex.exp ((log p : ℝ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; push_cast; rfl
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le, hs, ← Complex.exp_add]
  congr 1; ring

/-- **Energy squared less momentum squared is `4p` at every complex `s`.** -/
theorem same_mass {p : ℝ} (hp : 0 < p) (s : ℂ) : ((p : ℂ) ^ s + (p : ℂ) ^ (1 - s)) ^ 2 - ((p : ℂ) ^ s - (p : ℂ) ^ (1 - s)) ^ 2 = 4 * p := by
  have h : (p : ℂ) ^ s * (p : ℂ) ^ (1 - s) = p := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hp.ne'), add_sub_cancel, Complex.cpow_one]
  linear_combination 4 * h

/-- **On the line it turns**: with `θ = γ log p` the energy is `2√p cos θ`, and the momentum is `2√p sin θ` times `i`. -/
theorem turns {p : ℝ} (hp : 0 < p) (γ : ℝ) :
    (p : ℂ) ^ (1 / 2 + γ * Complex.I) + (p : ℂ) ^ (1 - (1 / 2 + γ * Complex.I)) = ((2 * √p * cos (γ * log p) : ℝ) : ℂ) ∧
      (p : ℂ) ^ (1 / 2 + γ * Complex.I) - (p : ℂ) ^ (1 - (1 / 2 + γ * Complex.I)) = ((2 * √p * sin (γ * log p) : ℝ) : ℂ) * Complex.I := by
  have h1 : (p : ℂ) ^ (1 / 2 + γ * Complex.I) = (√p : ℝ) * (Complex.cos ((γ * log p : ℝ) : ℂ) + Complex.sin ((γ * log p : ℝ) : ℂ) * Complex.I) := by
    rw [ahead_complex hp, ← Complex.exp_mul_I]; congr 2; push_cast; ring
  have h2 : (p : ℂ) ^ (1 - (1 / 2 + γ * Complex.I)) = (√p : ℝ) * (Complex.cos ((γ * log p : ℝ) : ℂ) - Complex.sin ((γ * log p : ℝ) : ℂ) * Complex.I) := by
    have h3 : Complex.cos ((γ * log p : ℝ) : ℂ) - Complex.sin ((γ * log p : ℝ) : ℂ) * Complex.I = Complex.exp (-((γ * log p : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [ahead_complex hp, h3]; congr 2; push_cast; ring
  rw [h1, h2]
  constructor <;> push_cast <;> ring

/-- **There its energy is under its mass, exactly when it has turned**: `(2√p cos θ)² = 4p − 4p sin²θ`. -/
theorem under_its_mass {p : ℝ} (hp : 0 < p) (θ : ℝ) : (2 * √p * cos θ) ^ 2 = 4 * p - 4 * p * sin θ ^ 2 ∧ ((2 * √p * cos θ) ^ 2 < (2 * √p) ^ 2 ↔ sin θ ≠ 0) := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have h : (2 * √p * cos θ) ^ 2 = 4 * p - 4 * p * sin θ ^ 2 := by
    rw [mul_pow, mul_pow, hs, Real.cos_sq']; ring
  refine ⟨h, ?_⟩
  rw [h, mul_pow, hs]
  constructor
  · intro h1 h2
    rw [h2] at h1; linarith
  · intro h1
    have : 0 < 4 * p * sin θ ^ 2 := by positivity
    linarith

/-! ## 4. The chain -/

/-- **Light is trapped exactly on the line**: its focusing `2σ(1 − σ)` has imaginary part `2 Im σ (1 − 2 Re σ)` and real part `2(Re σ (1 − Re σ) + (Im σ)²)`. -/
theorem trapped (σ : ℂ) : Trapped σ ↔ σ.re = 1 / 2 := by
  have e : 2 * RH.SelbergHalf.lap 2 σ = 2 * (σ * (1 - σ)) := by rw [RH.SelbergHalf.lap]; push_cast; ring
  have him : (2 * RH.SelbergHalf.lap 2 σ).im = 2 * σ.im * (1 - 2 * σ.re) := by
    rw [e]; simp [Complex.mul_im, Complex.mul_re]; ring
  have hre : (2 * RH.SelbergHalf.lap 2 σ).re = 2 * (σ.re * (1 - σ.re) + σ.im ^ 2) := by
    rw [e]; simp [Complex.mul_im, Complex.mul_re]; ring
  rw [Trapped, him, hre]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.1 h1 with h3 | h3
    · have h4 : σ.im = 0 := by linarith
      rw [h4] at h2
      have h5 : (σ.re - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h5]
    · linarith
  · intro h
    rw [h]
    exact ⟨by ring, by nlinarith [sq_nonneg σ.im]⟩

/-- **The chain.** At every prime `p` (every real `p > 1`), and for every quartic strength `B > 0`:
1. light is trapped exactly on the rung where confinement is strongest;
2. the body of the two rays is at rest exactly there;
3. from the line on, the loop gets lighter as the energy grows;
4. past the line the confined phase is there exactly until `s = 1`;
5. the loop is massless exactly at `s = 1`;
6. and that is exactly where the energy is free light's, `p + 1`. -/
theorem chain {p : ℝ} (hp : 1 < p) {B : ℝ} (hB : 0 < B) :
    (∀ σ : ℂ, 1 / 4 ≤ σ.re → (Trapped σ ↔ loopMass σ.re = 1)) ∧
      (∀ s : ℝ, 1 / 4 ≤ s → (velocity (p ^ s) (p ^ (1 - s)) = 0 ↔ loopMass s = 1)) ∧
      (∀ s s' : ℝ, 1 / 2 ≤ s → s < s' → loopMass s' < loopMass s ∧ p ^ s + p ^ (1 - s) < p ^ s' + p ^ (1 - s')) ∧
      ∀ s : ℝ, 1 / 2 < s → (IsLocalMin (landau (loopMass s) B) 0 ↔ s < 1) ∧ (loopMass s = 0 ↔ s = 1) ∧ (p ^ s + p ^ (1 - s) = p + 1 ↔ s = 1) := by
  refine ⟨fun σ hσ => (trapped σ).trans (peak.2.2 _ hσ).symm, fun s hs => (at_rest hp s).trans (peak.2.2 _ hs).symm,
    fun s s' hs h => ⟨falls (mem_Ici.2 hs) (mem_Ici.2 (by linarith)) h, grows hp hs h⟩, fun s hs => ⟨confined_until hB (by linarith), ?_, ?_⟩⟩
  · have ht : 2 * √(4 * s - 1) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 (by linarith))).ne'
    rw [closed_form (by linarith), mul_eq_zero, or_iff_right ht, sub_eq_zero, eq_comm]
  · rw [free hp]
    exact ⟨fun h => h.resolve_left (by linarith), Or.inr⟩

end RH.ConfinedPeak
