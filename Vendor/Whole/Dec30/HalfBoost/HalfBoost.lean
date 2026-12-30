import Vendor.Whole.Dec28.Hysteresis.Ladder
import Vendor.Whole.Dec29.KerrPhase.KerrPhase

/-!
# The half-boost threshold: the Kerr hole's boost share passes ½ exactly where the AdS hole becomes the stable phase and the confined well is gone

Tom, 2026-12-30: "it moves off the line as it goes through the wick rotation and then falls back towards it but if matter is
spinning fast enough it can't fall back to the 1/2"; then "Wire the threshold. Join KerrPhase and Hysteresis: boost share above
½ ⟺ s > 1 ⟺ stable hole ⟺ no confined well".

One rung `D = 4s` of the fold ladder (`s > ½`) is read three ways in the tree, each with its own theorem, and they had not been
put side by side:

* **the Kerr hole** `M = D/4`, `a = √(D − 1)/2` (`RH.KerrComplexTime`), whose inner horizon has the unit phase
  `κ₋ + iΩ₋ = tanh y + i sech y`, `y = ½ log(D − 1)` (`RH.KerrPhase.complex_surface_gravity_rap`). Its real part `κ₋` is the
  **boost share** (`boost`), its imaginary part `Ω₋` the **twist share** (`twist`); `κ₋ = (D − 2)/D`
  (`RH.KerrComplexTime.foldKerr_kappa`);
* **the hole of `AdS₅`** at the rung's temperature `2^s + 2^(1−s)` (`RH.HorizonWindow.rungTemp`), of radius `2^(s−1)`, with
  free energy `holeF` measured from thermal AdS (`RH.Hysteresis.rung_band`);
* **`N = 4` Yang–Mills on `S³`** at zero coupling, whose Polyakov loop has mass squared `loopMass D = 1 − z(y_D)`
  (`RH.HawkingPage.polyakovMass_rung`), and whose confined phase is the well `u = 0` of `m u² − B u⁴`
  (`RH.Hysteresis.rung_confined_iff`).

**The threshold.**
* `boost_eq`, `boost_tanh`, **`half_lt_boost_iff`**, `half_le_boost_iff`, `boost_eq_half_iff`: the boost share is above `½`
  exactly when `D > 4`.
* `holeF_eq`, **`holeF_neg_iff`**, `holeF_nonpos_iff`, `holeF_eq_zero_iff`: the hole lies below thermal AdS, the stable phase,
  exactly when `D > 4`, and level with it exactly at `D = 4`.
* `loopMass_eq`, **`loopMass_neg_iff`**, `loopMass_eq_zero_iff`, **`no_confined_well_iff`**: the loop is tachyonic exactly when
  `D > 4`, massless exactly at `D = 4`, and the confined well is gone exactly when `D ≥ 4`.
* **`half_boost_threshold`**: for `D > 2` the four conditions *boost share `> ½`*, *`s = D/4 > 1`*, *the hole is the stable
  phase*, *the loop is tachyonic* are each `D > 4`. **`half_boost_closed`**: with `≥` in place of `>`, *no confined well* joins
  them. The two forms differ only at `D = 4`, where the loop is massless, `m u² − B u⁴ = −B u⁴` has no well, and the hole is level.
* **`threshold_s`**, `boost_s` (`κ₋ = 1 − 1/(2s)`), `holeF_s`: the same in the spectral parameter, threshold `s = 1`.
* **`at_threshold`**: at `D = 4` (`s = 1`): `κ₋ = ½`, the hole's free energy `0`, the loop massless, the temperature the trivial
  eigenvalue `q + 1 = 3`, and the gauge side's Boltzmann factor the free Hagedorn value `y_H = 2 − √3`.

**Spin and boost.** `boost_sq_add_twist_sq`: `κ₋² + Ω₋² = 1`. `twist_eq`: `Ω₋ = 2√(D − 1)/D`; `twist_photon`: `Ω₋ = √3/2` at the
threshold; **`twist_lt_iff`**: the twist share is below `√3/2` exactly when `D > 4`. So it is the boost that carries the rung off
the line, and the twist that falls: the line `D = 2` is the limit of the extremal hole (`κ₋ → 0`, `Ω₋ → 1`), and past the
threshold the hole spins *less* per unit of mass, not more.

**The gauge side's Boltzmann factor.** **`boost_boltzmann`**: `κ₋ = 2y/(1 + y²)` with `y = y_D` the single-letter Boltzmann factor
of the rung (`RH.HawkingPage.yRung`), from `RH.HawkingPage.yRung_add_inv`. With `y = tanh(y'/2)` this is `κ₋ = tanh y'`: the
boost share is the Boltzmann factor's rapidity doubled. `half_boost_hagedorn`: `2y_H/(1 + y_H²) = ½`. So boost share `½` is the
Hagedorn point of the gauge theory, read on the Kerr hole.

**What it teaches.** The Wick rotation moves a rung off the critical line by turning twist into boost at fixed modulus `1`. In
the band `½ < s < 1` the boost share is below `½`: the `AdS₅` hole is a well above thermal AdS and the confined gauge theory is
still a well, so both phases are there and the system can fall back (`RH.Hysteresis.ladder_loop`). When the boost share reaches
`½` the hole's free energy is `0`, the loop is massless, and the temperature is the trivial eigenvalue `q + 1`. Past it the hole
is the stable phase and the confined phase has no well: there is nothing to fall back to. The threshold is the pole `s = 1`,
the photon rung, the Hagedorn point, and boost share one half, four names for one rung.

**Triviality check.** Each of the four conditions is shown equivalent to `D > 4` by a theorem already in the tree or one line from
it; what was not in the tree is that they are the same rung, the boost-share formula `κ₋ = 1 − 1/(2s)` in the spectral
parameter, the twist bound, and the identity `κ₋ = 2y/(1 + y²)` tying the Kerr boost to the gauge Boltzmann factor at `y_H`.
The four readings are put on one rung by the tree's own dictionary (`rungTemp`, `yRung`, the Kerr data `M = D/4`,
`a = √(D − 1)/2`); why these three systems share the ladder is not proved here.

**What is not here.** The dynamics of falling back (the jump at the pole is first order, `RH.Hysteresis.latent`, but its rate is
not computed); a coupling `B` on the rungs; any statement about particles. Chapter 11's reading of the muon and the tau at
`s = 7.69, 11.76` puts them past this threshold; that is the chapter's identification, not a theorem here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalfBoost

open Real RH.HorizonHecke RH.HorizonFreeEnergy RH.KerrComplexTime

/-- **The boost share of rung `D`**: the inner surface gravity `κ₋` of the Kerr hole `M = D/4`, `a = √(D − 1)/2`, the real part
of its unit phase `κ₋ + iΩ₋`. -/
def boost (D : ℝ) : ℝ := km (D / 4) (√(D - 1) / 2)

/-- **The twist share of rung `D`**: the inner horizon's angular velocity `Ω₋`, the imaginary part of the unit phase. -/
def twist (D : ℝ) : ℝ := omm (D / 4) (√(D - 1) / 2)

/-- **The free energy of rung `D`'s `AdS₅` hole** of radius `2^(D/4 − 1)` at the rung's temperature, measured from thermal AdS. -/
def holeF (D : ℝ) : ℝ := offShell 4 (RH.HorizonWindow.rungTemp D) ((2 : ℝ) ^ (D / 4 - 1))

/-- **The Polyakov loop's mass squared on rung `D`**: `1 − z(y_D)`. -/
def loopMass (D : ℝ) : ℝ := 1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)

variable {D : ℝ}

/-! ## The boost share -/

theorem boost_eq (hD : 2 < D) : boost D = (D - 2) / D := (foldKerr_kappa hD).1

theorem boost_tanh (hD : 2 < D) : boost D = tanh (Real.log (D - 1) / 2) := RH.KerrPhase.foldKerr_kappa_tanh hD

theorem boost_photon : boost 4 = 1 / 2 := foldKerr_photon_rung.1

theorem boost_pos (hD : 2 < D) : 0 < boost D := by
  rw [boost_eq hD]; exact div_pos (by linarith) (by linarith)

/-- **The boost share is above `½` exactly past the photon rung.** -/
theorem half_lt_boost_iff (hD : 2 < D) : 1 / 2 < boost D ↔ 4 < D := by
  rw [boost_eq hD, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem half_le_boost_iff (hD : 2 < D) : 1 / 2 ≤ boost D ↔ 4 ≤ D := by
  rw [boost_eq hD, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem boost_eq_half_iff (hD : 2 < D) : boost D = 1 / 2 ↔ D = 4 := by
  rw [boost_eq hD, div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-! ## The twist share -/

theorem boost_sq_add_twist_sq (hD : 2 < D) : boost D ^ 2 + twist D ^ 2 = 1 := (foldKerr_phase hD).1

theorem twist_pos (hD : 2 < D) : 0 < twist D := by
  rw [twist, RH.KerrPhase.foldKerr_omega_sech hD]
  exact inv_pos.2 (Real.cosh_pos _)

/-- `Ω₋ = 2√(D − 1)/D`. -/
theorem twist_eq (hD : 2 < D) : twist D = 2 * √(D - 1) / D := by
  have h1 := boost_sq_add_twist_sq hD
  rw [boost_eq hD] at h1
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hD0 : D ≠ 0 := by linarith
  have hsq : twist D ^ 2 = (2 * √(D - 1) / D) ^ 2 := by
    rw [div_pow, mul_pow, hs]
    field_simp at h1 ⊢
    linear_combination h1
  exact (pow_left_inj₀ (twist_pos hD).le (by positivity) two_ne_zero).1 hsq

theorem twist_photon : twist 4 = √3 / 2 := by
  rw [twist_eq (by norm_num), show (4 : ℝ) - 1 = 3 by norm_num]
  ring

/-- **The twist share is below `√3/2` exactly past the photon rung**: off the line the hole turns twist into boost. -/
theorem twist_lt_iff (hD : 2 < D) : twist D < √3 / 2 ↔ 4 < D := by
  rw [← half_lt_boost_iff hD]
  have h1 := boost_sq_add_twist_sq hD
  have hb := boost_pos hD
  have ht := twist_pos hD
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h
    nlinarith [mul_pos ht h3p]
  · intro h
    nlinarith [mul_pos ht h3p]

/-! ## The hole -/

theorem holeF_eq (D : ℝ) : holeF D = freeEnergy 4 ((2 : ℝ) ^ (D / 4 - 1)) / 6 := by
  have hρ : (0 : ℝ) < 2 ^ (D / 4 - 1) := by positivity
  rw [holeF, RH.Hysteresis.rungTemp_eq_hecke, offShell_hecke (d := 4) (by norm_num) hρ]
  norm_num

/-- **The rung's hole is the stable phase exactly past the photon rung.** -/
theorem holeF_neg_iff (D : ℝ) : holeF D < 0 ↔ 4 < D := by
  have hρ : (0 : ℝ) < 2 ^ (D / 4 - 1) := by positivity
  rw [holeF_eq D, div_lt_iff₀ (by norm_num : (0 : ℝ) < 6), zero_mul, freeEnergy_neg_iff hρ]
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (by linarith : D / 4 - 1 ≤ 0)
    linarith
  · intro h
    exact one_lt_rpow (by norm_num) (by linarith)

theorem holeF_nonpos_iff (hD : 2 < D) : holeF D ≤ 0 ↔ 4 ≤ D := by
  have h : 0 < holeF D ↔ D < 4 := (RH.Hysteresis.rung_band hD).2.2
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    linarith [h.2 h2]
  · intro h1
    by_contra h2
    push Not at h2
    linarith [h.1 h2]

theorem holeF_eq_zero_iff (hD : 2 < D) : holeF D = 0 ↔ D = 4 := by
  have h1 := holeF_nonpos_iff hD
  have h2 := holeF_neg_iff D
  constructor
  · intro h
    have a := h1.1 h.le
    by_contra hne
    have : 4 < D := lt_of_le_of_ne a (Ne.symm hne)
    linarith [h2.2 this]
  · intro h
    exact le_antisymm (h1.2 h.ge) (not_lt.1 fun hl => by linarith [h2.1 hl])

/-! ## The gauge side -/

theorem loopMass_eq (hD : 2 < D) : loopMass D = √(D - 1) * (4 - D) / 2 := RH.HawkingPage.polyakovMass_rung hD

/-- **The Polyakov loop is tachyonic exactly past the photon rung.** -/
theorem loopMass_neg_iff (hD : 2 < D) : loopMass D < 0 ↔ 4 < D := by
  rw [loopMass, sub_neg]
  exact RH.HawkingPage.deconfined_iff hD

theorem loopMass_eq_zero_iff (hD : 2 < D) : loopMass D = 0 ↔ D = 4 := by
  rw [loopMass, sub_eq_zero]
  exact eq_comm.trans (RH.HawkingPage.hagedorn_iff_photon_rung hD)

/-- **The confined phase has no well exactly from the photon rung on.** -/
theorem no_confined_well_iff (hD : 2 < D) {B : ℝ} (hB : 0 < B) :
    ¬ IsLocalMin (RH.Hysteresis.landau (loopMass D) B) 0 ↔ 4 ≤ D := by
  rw [loopMass, RH.Hysteresis.rung_confined_iff hD hB, not_lt]

/-! ## The threshold -/

/-- **The half-boost threshold.** For a rung `D > 2`: the Kerr hole's boost share is above `½`, the spectral parameter `D/4` is
above `1`, the `AdS₅` hole is the stable phase, and the Polyakov loop is tachyonic, each exactly when `D > 4`. -/
theorem half_boost_threshold (hD : 2 < D) :
    (1 / 2 < boost D ↔ 4 < D) ∧ (1 < D / 4 ↔ 4 < D) ∧ (holeF D < 0 ↔ 4 < D) ∧ (loopMass D < 0 ↔ 4 < D) :=
  ⟨half_lt_boost_iff hD, ⟨fun h => by linarith, fun h => by linarith⟩, holeF_neg_iff D, loopMass_neg_iff hD⟩

/-- **The threshold, closed**: boost share at least `½`, `D/4 ≥ 1`, the hole at or below thermal AdS, and no confined well, each
exactly when `D ≥ 4`. -/
theorem half_boost_closed (hD : 2 < D) {B : ℝ} (hB : 0 < B) :
    (1 / 2 ≤ boost D ↔ 4 ≤ D) ∧ (1 ≤ D / 4 ↔ 4 ≤ D) ∧ (holeF D ≤ 0 ↔ 4 ≤ D) ∧
      (¬ IsLocalMin (RH.Hysteresis.landau (loopMass D) B) 0 ↔ 4 ≤ D) :=
  ⟨half_le_boost_iff hD, ⟨fun h => by linarith, fun h => by linarith⟩, holeF_nonpos_iff hD, no_confined_well_iff hD hB⟩

/-- `κ₋ = 1 − 1/(2s)` on the rung `D = 4s`. -/
theorem boost_s {s : ℝ} (hs : 1 / 2 < s) : boost (4 * s) = 1 - 1 / (2 * s) := by
  have hs0 : 0 < s := by linarith
  rw [boost_eq (by linarith)]
  field_simp
  ring

/-- The hole of rung `4s` is the hole of radius `2^(s−1)` at the temperature `2^s + 2^(1−s)`. -/
theorem holeF_s (s : ℝ) : holeF (4 * s) = offShell 4 ((2 : ℝ) ^ s + 2 ^ (1 - s)) ((2 : ℝ) ^ (s - 1)) := by
  have h : 4 * s / 4 = s := by ring
  simp only [holeF, RH.HorizonWindow.rungTemp, h]

/-- **The threshold in the spectral parameter**: for `s > ½`, boost share above `½`, the hole stable, and the loop tachyonic are
each `s > 1`; the confined well is gone exactly when `s ≥ 1`. -/
theorem threshold_s {s : ℝ} (hs : 1 / 2 < s) {B : ℝ} (hB : 0 < B) :
    (1 / 2 < boost (4 * s) ↔ 1 < s) ∧ (holeF (4 * s) < 0 ↔ 1 < s) ∧ (loopMass (4 * s) < 0 ↔ 1 < s) ∧
      (¬ IsLocalMin (RH.Hysteresis.landau (loopMass (4 * s)) B) 0 ↔ 1 ≤ s) := by
  have hD : 2 < 4 * s := by linarith
  refine ⟨(half_lt_boost_iff hD).trans ?_, (holeF_neg_iff (4 * s)).trans ?_, (loopMass_neg_iff hD).trans ?_,
    (no_confined_well_iff hD hB).trans ?_⟩ <;> constructor <;> intro h <;> linarith

/-! ## The Boltzmann factor -/

/-- **The boost share is the gauge side's Boltzmann factor doubled through `tanh`**: `κ₋ = 2y/(1 + y²)`, `y = y_D`. -/
theorem boost_boltzmann (hD : 2 < D) :
    boost D = 2 * RH.HawkingPage.yRung D / (1 + RH.HawkingPage.yRung D ^ 2) := by
  have hy := RH.HawkingPage.yRung_pos hD
  have hk := boost_pos hD
  have h : RH.HawkingPage.yRung D + (RH.HawkingPage.yRung D)⁻¹ = 2 / boost D := RH.HawkingPage.yRung_add_inv hD
  have h2 : boost D * (RH.HawkingPage.yRung D + (RH.HawkingPage.yRung D)⁻¹) = 2 := by
    rw [h]
    field_simp
  have hyy : RH.HawkingPage.yRung D * (RH.HawkingPage.yRung D)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  rw [eq_div_iff (by positivity)]
  linear_combination RH.HawkingPage.yRung D * h2 - boost D * hyy

/-- At the free Hagedorn value `y_H = 2 − √3`, `2y/(1 + y²) = ½`. -/
theorem half_boost_hagedorn : 2 * RH.HawkingPage.yH / (1 + RH.HawkingPage.yH ^ 2) = 1 / 2 := by
  rw [div_eq_iff (by positivity)]
  linear_combination (-1 / 2 : ℝ) * RH.HawkingPage.yH_quad

/-- **At the threshold** `D = 4`, `s = 1`: boost share `½`, twist share `√3/2`, the hole level with thermal AdS, the loop
massless, the temperature the trivial eigenvalue `q + 1`, and the Boltzmann factor the free Hagedorn value. -/
theorem at_threshold :
    boost 4 = 1 / 2 ∧ twist 4 = √3 / 2 ∧ holeF 4 = 0 ∧ loopMass 4 = 0 ∧
      RH.HorizonWindow.rungTemp 4 = degree 4 + 1 ∧ RH.HawkingPage.yRung 4 = RH.HawkingPage.yH :=
  ⟨boost_photon, twist_photon, (holeF_eq_zero_iff (by norm_num)).2 rfl, (loopMass_eq_zero_iff (by norm_num)).2 rfl,
    RH.Hysteresis.photon_rung.1, RH.HawkingPage.yRung_four⟩

end RH.HalfBoost
