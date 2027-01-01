import Vendor.Whole.Jan01.LightVortex.ChargeNorm
import Vendor.Whole.Dec30.MassRule.TurnCost

/-!
# The electron as a resonance: light that goes round the three colours and comes back one cell short

Tom, 2027-01-01: "the electron isn't like a quark its a defective phont with a colour defect", "its a resonance of the lattice". His document (`docs/DERIVATION_CHAIN_CLEAN.md`, §3.0.6–3.0.9, §4.1): every cell adds the phase `2π/143`; the photon is a round of `429 = 143 + 143 + 143` cells and closes; the electron is `428 = 142 + 143 + 143`, one short in one colour, does not close, and is trapped.
The tree had the count as arithmetic (`photon_closure_vendored`), and the mass of a mode that goes round the three colours with any phase (`RH.TurnCost.mass_of_phase`, `pair_is_dirac`), with the remark that no count of cells was in it. Here the count is put in.

* **`modeMass`**: half the gap of the two modes of the pair, for a round of `N` cells with turns of size `m`. **`mode_mass`**: it is `√3 · m · sin(2πN/429)`.
* **`light_closes`**: for `m ≠ 0` the mass is zero exactly if `429 ∣ N`. So the photon's 429 is the least round without mass (`light_is_least`).
* **`electron_misses`**: one cell short, `N = 428`, or one over, `N = 430`, the mass is `√3 · m · sin(2π/429)`, with the two signs: not zero, and small, less than `m/39`. **`electron_is_dirac`**: the pair of modes then obeys Dirac's equation with that mass, `E² = M² + |K|²` from its centre.
* **`one_colour`**: 143 more cells, one colour more, do not change the energies: they hand each mode's energy to its neighbour. So a round of one colour, `143`, has the energies of the photon and the modes of a charged one: what it has is not a mass but a colour.
* **`frobenius_mass`**: with an eigenvalue `α` of Frobenius at a prime for the turn, the mass of the pair is `M² = ¾ (4p − a²)`, and is not zero for any elliptic curve over `𝔽_p`. The same `α` moves space-time as the horizon of a hole (`curve_kerr`).

**What it teaches.** The mass of the electron in this picture is a phase that misses, by one cell in 429, and not the place of a charge in a lattice. It is small because one is small beside 429. Light, the electron and one colour are three values of one number, `N` modulo 429.

**What does not come out.** The size `m` of a turn: no mass in any unit. Among all rounds the electron's is not the least: `sin(2πN/429)` is smaller at `N = 214` and `215`, half a round, where the round closes up to a sign (`half_round_is_lighter`); nothing here says why nature would leave those out. That the phase of a cell is `2π/143` is the document's, and is put in.

**Triviality check.** `mode_mass` is the tree's `mass_of_phase` at `Φ = 2πN/143`. The content is which rounds close.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.TurnCost Real

/-- The phase of a round of `N` cells, `2π/143` for each. -/
def roundPhase (N : ℤ) : ℝ := N * (2 * π / 143)

/-- The weight of a turn from one colour to the next, a third of the round. -/
def cellTurn (m : ℝ) (N : ℤ) : ℂ := (m : ℂ) * Complex.exp ((roundPhase N / 3 : ℝ) * Complex.I)

/-- **The mass of a mode of `N` cells**: half the gap of its pair. -/
def modeMass (m : ℝ) (N : ℤ) : ℝ := (restE (cellTurn m N) 2 - restE (cellTurn m N) 1) / 2

theorem mode_mass (m : ℝ) (N : ℤ) : modeMass m N = √3 * (m * sin (2 * π * N / 429)) := by
  rw [modeMass, cellTurn, (mass_of_phase m (roundPhase N)).2]
  congr 3; rw [roundPhase]; ring

/-- **Light closes**: a round has no mass exactly if its cells are a multiple of 429. -/
theorem light_closes {m : ℝ} (hm : m ≠ 0) (N : ℤ) : modeMass m N = 0 ↔ (429 : ℤ) ∣ N := by
  have h3 : √3 ≠ 0 := by positivity
  rw [mode_mass, mul_eq_zero, or_iff_right h3, mul_eq_zero, or_iff_right hm, sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (k : ℝ) * 429 = 2 * N := by
      have := pi_ne_zero
      field_simp at hk
      linarith
    have h2 : k * 429 = 2 * N := by exact_mod_cast h1
    omega
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k, by push_cast; ring⟩

/-- **The photon's 429 is the least round without mass.** -/
theorem light_is_least {m : ℝ} (hm : m ≠ 0) : modeMass m 429 = 0 ∧ ∀ N : ℤ, 0 < N → N < 429 → modeMass m N ≠ 0 :=
  ⟨(light_closes hm _).2 dvd_rfl, fun N h1 h2 h => by have := Int.le_of_dvd h1 ((light_closes hm N).1 h); omega⟩

theorem small_angle : 0 < sin (2 * π / 429) ∧ √3 * sin (2 * π / 429) < 1 / 39 := by
  have hp := pi_pos
  have h1 : 2 * π / 429 < π := by rw [div_lt_iff₀ (by norm_num)]; linarith
  refine ⟨sin_pos_of_pos_of_lt_pi (by positivity) h1, ?_⟩
  have h2 : sin (2 * π / 429) < 2 * π / 429 := sin_lt (by positivity)
  have h3 : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h4 := pi_lt_d4
  have h5 : 0 < √3 := by positivity
  calc √3 * sin (2 * π / 429) < √3 * (2 * π / 429) := mul_lt_mul_of_pos_left h2 h5
    _ < 1 / 39 := by nlinarith

/-- **The electron misses by one cell**: one short or one over, the mass is `√3 · m · sin(2π/429)`, with opposite signs; it is not zero, and less than `m/39`. -/
theorem electron_misses (m : ℝ) : modeMass m 428 = -(√3 * sin (2 * π / 429)) * m ∧ modeMass m 430 = √3 * sin (2 * π / 429) * m ∧ (0 < m → 0 < |modeMass m 428| ∧ |modeMass m 428| < m / 39) := by
  have e1 : modeMass m 428 = -(√3 * sin (2 * π / 429)) * m := by
    rw [mode_mass, show 2 * π * ((428 : ℤ) : ℝ) / 429 = 2 * π - 2 * π / 429 by push_cast; ring, sin_two_pi_sub]; ring
  refine ⟨e1, ?_, fun hm => ?_⟩
  · rw [mode_mass, show 2 * π * ((430 : ℤ) : ℝ) / 429 = 2 * π / 429 + 2 * π by push_cast; ring, sin_add_two_pi]; ring
  · obtain ⟨a, b⟩ := small_angle
    have h5 : 0 < √3 := by positivity
    have h : |modeMass m 428| = √3 * sin (2 * π / 429) * m := by rw [e1, neg_mul, abs_neg, abs_of_pos (by positivity)]
    rw [h]
    exact ⟨by positivity, by nlinarith⟩

/-- **The mode obeys Dirac's equation with its mass**: from its centre, the square of the pair's energy is `M² + |K|²`, for every momentum. -/
theorem electron_is_dirac (m : ℝ) (N : ℤ) (κ : Fin 3 → ℝ) : (pair κ (cellTurn m N) + ((cellTurn m N).re : ℂ) • 1) ^ 2 = ((modeMass m N ^ 2 + ‖mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h : modeMass m N ^ 2 = 3 * (cellTurn m N).im ^ 2 := by
    rw [modeMass, restE_one, restE_two]
    have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    linear_combination (cellTurn m N).im ^ 2 * h3
  rw [(pair_is_dirac κ _).2, h]

/-- **One colour more**: 143 cells more hand the energy of each mode to its neighbour, and change no energy. -/
theorem one_colour (m : ℝ) (N : ℤ) : restE (cellTurn m (N + 143)) 0 = restE (cellTurn m N) 1 ∧ restE (cellTurn m (N + 143)) 1 = restE (cellTurn m N) 2 ∧ restE (cellTurn m (N + 143)) 2 = restE (cellTurn m N) 0 := by
  have hom : om = Complex.exp ((2 * π / 3 : ℝ) * Complex.I) := by
    have hc : cos (2 * π / 3) = -1 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
    have hs : sin (2 * π / 3) = √3 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    apply Complex.ext <;> simp [om]
  have h : cellTurn m (N + 143) = cellTurn m N * om := by
    rw [cellTurn, cellTurn, hom, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    rw [roundPhase, roundPhase]; push_cast; ring
  have h3 := om_cube
  refine ⟨?_, ?_, ?_⟩ <;> simp only [restE, h]
  · rw [pow_zero, mul_one, pow_one]
  · rw [pow_one, mul_assoc, ← sq]
  · rw [mul_assoc, show om * om ^ 2 = 1 by rw [← h3]; ring, pow_zero]

/-- Half a round is lighter: 214 cells have a smaller mass than 428. -/
theorem half_round_is_lighter {m : ℝ} (hm : 0 < m) : 0 < |modeMass m 214| ∧ |modeMass m 214| < |modeMass m 428| := by
  have hp := pi_pos
  have e1 : modeMass m 214 = √3 * sin (π / 429) * m := by
    rw [mode_mass, show 2 * π * ((214 : ℤ) : ℝ) / 429 = π - π / 429 by push_cast; ring, sin_pi_sub]; ring
  have h5 : 0 < √3 := by positivity
  have a : 0 < sin (π / 429) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  have b : sin (π / 429) < sin (2 * π / 429) := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [show 0 < π / 429 by positivity]) (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith) (by rw [div_lt_div_iff_of_pos_right (by norm_num)]; linarith)
  rw [e1, (electron_misses m).1, neg_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by have := small_angle.1; positivity)]
  exact ⟨by positivity, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left b h5) hm⟩

/-- **Frobenius as the turn has a mass**: for an elliptic curve over `𝔽_p` with the trace `a`, the pair of modes whose turn is an eigenvalue `α` of Frobenius obeys Dirac's equation with `M² = ¾ (4p − a²)`, which is positive. -/
theorem frobenius_mass {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ α : ℂ, α + (starRingEnd ℂ) α = W.traceOfFrobenius ∧ α * (starRingEnd ℂ) α = p ∧ 0 < 3 / 4 * (4 * (p : ℝ) - (W.traceOfFrobenius : ℝ) ^ 2) ∧
      ∀ κ : Fin 3 → ℝ, (pair κ α + (α.re : ℂ) • 1) ^ 2 = ((3 / 4 * (4 * (p : ℝ) - (W.traceOfFrobenius : ℝ) ^ 2) + ‖mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨α, -, h1, h2, -⟩ := RH.FreyStitch.spin_circle (p := p) W
  rw [hk] at h2
  have r1 : 2 * α.re = (W.traceOfFrobenius : ℝ) := by
    have := congrArg Complex.re h1
    simp at this; linarith
  have r2 : α.re ^ 2 + α.im ^ 2 = (p : ℝ) := by
    have := congrArg Complex.re h2
    simp at this; linarith
  have hm : 3 / 4 * (4 * (p : ℝ) - (W.traceOfFrobenius : ℝ) ^ 2) = 3 * α.im ^ 2 := by rw [← r1, ← r2]; ring
  refine ⟨α, h1, h2, ?_, fun κ => by rw [(pair_is_dirac κ α).2, hm]⟩
  rw [hm]
  refine mul_pos (by norm_num) (sq_pos_of_ne_zero fun h0 => ?_)
  rw [h0] at r2
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h3 : √(p : ℝ) = |((W.traceOfFrobenius : ℤ) : ℝ) / 2| := by
    rw [← r1, show 2 * α.re / 2 = α.re by ring, ← sqrt_sq_eq_abs]; congr 1; linarith
  exact hp.out.irrational_sqrt ⟨|(W.traceOfFrobenius : ℚ) / 2|, by rw [h3]; push_cast; rfl⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.mode_mass
#print axioms RH.LightVortex.light_closes
#print axioms RH.LightVortex.light_is_least
#print axioms RH.LightVortex.electron_misses
#print axioms RH.LightVortex.electron_is_dirac
#print axioms RH.LightVortex.one_colour
#print axioms RH.LightVortex.half_round_is_lighter
#print axioms RH.LightVortex.frobenius_mass
