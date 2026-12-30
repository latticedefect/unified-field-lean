import Vendor.Whole.Dec30.ConfinedPeak.ConfinedPeak

/-!
# What the peak is: the critical line is the zero-temperature rung, the pole the Hagedorn point

Tom, 2026-12-30: "maybe look a litlte more a th emath", "this is going to be very very deep", "but critical".

`ConfinedPeak.lean` proved that the Polyakov loop is heaviest at `s = ½` and massless at `s = 1`. Read critically, the loop's
mass squared is `1 − z(y)`, with `z` the single-letter partition function of free `N = 4` Yang–Mills on `S³`
(`RH.HawkingPage.z`) and `y = e^{−β/2}` the rung's Boltzmann factor (`RH.HawkingPage.yRung`, at `D = 4s`). Then:

* **`z_nonneg`**: `z(y) ≥ 0` for `y < 1`, and `z(y) = 0` only at `y = 0`: at zero temperature nothing is excited.
* **`zero_temperature`**: `y = 0` exactly at `s = ½`. **`peak_is_zero_temperature`**: so the peak of `peak` is the point
  of zero temperature, and nothing else: the loop is heaviest where no letter is excited.
* `boltz_neg`, `boltz_pos`: below the line `y < 0`, the sector of windings with the fermion sign; above it `y > 0`, a real
  temperature. `boltz_strictMono`: `y` grows with `s`.
* **`pole_is_hagedorn`**: at `s = 1`, `y = 2 − √3`, the free Hagedorn value, where `z = 1` (the tree's
  `RH.HawkingPage.yRung_four`, `RH.HawkingPage.z_yH`, used by name).
* **`strip_is_confined_phase`**: `½ < s < 1` exactly when `0 < y < 2 − √3`: the open strip is the confined phase at a
  real temperature below Hagedorn's.

**What it teaches.** In the tree's dictionary `D = 4s` the critical line is the zero-temperature rung, where the hole's two
horizons merge (an extremal hole, `RH.Hysteresis.ladder_loop`'s lower edge), and the pole is the Hagedorn point. "Confinement
is strongest at `s = ½`" says no more than that a theory is most confined at zero temperature; what is particular to the
ladder is where it puts `T = 0` and `T_H`.

**Triviality check.** `z_nonneg` is the sign of a fraction; `zero_temperature` is `√1 = 1`. The content is the reading:
it shrinks the claim of `RH.ConfinedPeak.chain` to what it is.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ConfinedPeak

open Real

/-- **The rung's Boltzmann factor** `y = e^{−β/2}` on the line `Re = s`. -/
def boltz (s : ℝ) : ℝ := RH.HawkingPage.yRung (4 * s)

theorem loopMass_eq_boltz (s : ℝ) : loopMass s = 1 - RH.HawkingPage.z (boltz s) := rfl

theorem boltz_eq (s : ℝ) : boltz s = (√(4 * s - 1) - 1) / (√(4 * s - 1) + 1) := rfl

theorem boltz_lt_one (s : ℝ) : boltz s < 1 := by
  rw [boltz_eq, div_lt_one (by positivity)]; linarith

/-- **At zero temperature nothing is excited**: `z(y) ≥ 0` for `y < 1`, and `0` only at `y = 0`. -/
theorem z_nonneg {y : ℝ} (hy : y < 1) : 0 ≤ RH.HawkingPage.z y ∧ (RH.HawkingPage.z y = 0 ↔ y = 0) := by
  have hd : 0 < (1 - y) ^ 3 := pow_pos (by linarith) 3
  refine ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) hd.le, ⟨fun h => ?_, fun h => by simp [RH.HawkingPage.z, h]⟩⟩
  rw [RH.HawkingPage.z, div_eq_zero_iff, or_iff_left hd.ne'] at h
  rcases mul_eq_zero.1 h with h | h
  · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h).resolve_left two_ne_zero)
  · linarith

/-- **Zero temperature is exactly the line `s = ½`.** -/
theorem zero_temperature {s : ℝ} (hs : 1 / 4 ≤ s) : boltz s = 0 ↔ s = 1 / 2 := by
  rw [boltz_eq, div_eq_zero_iff, or_iff_left (by positivity : √(4 * s - 1) + 1 ≠ 0), sub_eq_zero]
  constructor
  · intro h
    have h2 : √(4 * s - 1) ^ 2 = 4 * s - 1 := Real.sq_sqrt (by linarith)
    rw [h] at h2; linarith
  · intro h; rw [h]; norm_num

/-- **The peak is the point of zero temperature.** -/
theorem peak_is_zero_temperature {s : ℝ} (hs : 1 / 4 ≤ s) : loopMass s = 1 ↔ boltz s = 0 :=
  (peak.2.2 s hs).trans (zero_temperature hs).symm

/-- `y` grows with `s`. -/
theorem boltz_strictMono : StrictMonoOn boltz (Set.Ici (1 / 4)) := by
  intro a ha b hb hab
  have ha' : 1 / 4 ≤ a := ha
  rw [boltz_eq, boltz_eq]
  have h1 : √(4 * a - 1) < √(4 * b - 1) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h0 := Real.sqrt_nonneg (4 * a - 1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Below the line the factor is negative: the sector with the fermion sign. -/
theorem boltz_neg {s : ℝ} (hs : 1 / 4 ≤ s) (h : s < 1 / 2) : boltz s < 0 := by
  have := boltz_strictMono (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)) h
  rwa [(zero_temperature (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)).2 rfl] at this

/-- Above the line it is a real temperature. -/
theorem boltz_pos {s : ℝ} (h : 1 / 2 < s) : 0 < boltz s := by
  have := boltz_strictMono (Set.mem_Ici.2 (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)) (Set.mem_Ici.2 (by linarith)) h
  rwa [(zero_temperature (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)).2 rfl] at this

/-- **The pole is the Hagedorn point**: `y = 2 − √3` and `z = 1` at `s = 1`. -/
theorem pole_is_hagedorn : boltz 1 = RH.HawkingPage.yH ∧ RH.HawkingPage.z (boltz 1) = 1 := by
  have h : boltz 1 = RH.HawkingPage.yH := by rw [boltz, mul_one]; exact RH.HawkingPage.yRung_four
  exact ⟨h, by rw [h]; exact RH.HawkingPage.z_yH⟩

/-- **The open strip is the confined phase at a real temperature below Hagedorn's.** -/
theorem strip_is_confined_phase {s : ℝ} (hs : 1 / 4 ≤ s) :
    (1 / 2 < s ∧ s < 1) ↔ (0 < boltz s ∧ boltz s < RH.HawkingPage.yH) := by
  rw [← pole_is_hagedorn.1]
  have hm := boltz_strictMono
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨boltz_pos h1, hm (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (by norm_num)) h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      rcases h.lt_or_eq with h | h
      · linarith [boltz_neg hs h]
      · rw [h, (zero_temperature (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)).2 rfl] at h1; exact lt_irrefl 0 h1
    · by_contra h
      push Not at h
      exact absurd h2 (not_lt.2 (hm.monotoneOn (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by linarith)) h))

end RH.ConfinedPeak
