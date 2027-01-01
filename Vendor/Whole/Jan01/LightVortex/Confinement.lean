import Vendor.Whole.Jan01.LightVortex.WaveMasses
import Vendor.Whole.Jan01.QuarkFirst.EveryCoupling
import Vendor.Whole.Dec23.ChemicalPotential.ColourCharge
import Vendor.Whole.Dec31.FamilyCoupling.Phase

/-!
# The phase and confinement: the masses do not see a third of a turn, and confinement sees nothing else

Tom, 2027-01-01: "I think you'll find a relationship between phase and confinement".

**What the tree had**, used by name: the levels of a turn and that `μ³` is the weight of one round of the triangle (`RH.TurnCost.loop_product`, `RH.FamilyCoupling.levels_roots`, `fair_quantity`); that `3Q` is minus the colour digit for every vector of `E₈` (`RH.FourColours.charge_colour`, `fractional_iff`) and that a full electric turn is the square of the centre on both quarks
(`RH.ChemicalPotential.electric_turn`); that a state twisted by the centre pays one link in every layer (`RH.ColourOrbits.twist_colour`), and the quark's number on one link of `SU(3)` at every coupling (`RH.QuarkFirst.one_quark_su3`).

**1. What the masses see of a phase.**
* **`third_is_frame`**: to turn `μ` by a third is to change the frame of the three cells by the phases `1, ω, ω²`. So it is a gauge turn.
* **`same_levels_iff`**: two weights have the same three levels exactly if they are equal up to thirds of a turn and the exchange of the two hands. So the masses read `|μ|` and the phase of the whole round `μ³`, and a third of a turn is exactly what the round forgets.

**2. What confinement sees of a phase.** `om_is_centre`: the third of a turn `ω` is the centre of the colour group `SU(3)`. Let `elec y` be the phase that one full electric turn gives to a state `y` of `E₈`.
* **`elec_is_centre`**: it is `ω^(2d)`, `d` the colour digit: always a whole number of thirds. `elec_closes_iff`: it is 1 exactly if there is no colour, exactly if the charge is whole. `elec_turns`: if it is not 1, its three turns add to zero.
* **`confined_iff`**: on the torus of side `L`, in the step on the links, at every `β ≥ 0`: the states that carry this phase across a plane all fall by `quarkLink^L` or more **exactly if** the phase is not 1. `line_pays`: the straight quark line carries it and pays exactly that. So the cost grows with the length for a phase that does not close, and for one that closes there is none.
* `leptons_close`: the phase of the electron, the muon and the tau is 1.

**What it teaches.** A phase is whole thirds and a rest. The thirds cost length and no mass; the rest sets the masses and costs no length. A quark is a state whose phase does not close on its own, and three of them do.

**What does not come out.** This is the step on the links. With the plaquettes in, the cost per unit of side is proved at strong coupling (`Dec27/ColourClimb/TwistGrows.lean`), and at weak coupling it is open. The round `μ³` of the masses and the electric turn are two different phases: what they share is the `ω` by which both are counted. What the rest `δ` is, for the leptons or the quarks, is not derived.

**Triviality check.** `same_levels_iff` is that a cubic has its coefficients. `elec_is_centre` is `charge_colour` in the exponent. The content is `confined_iff`, where the same `ω` decides whether a length is paid.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix Complex RH.TurnCost RH.ColourGlue RH.FourColours StatementsV3 RH.TransferOperator RH.ColourOrbits
open RH.FamilyCoupling (V8 Lat levels_roots fair_quantity)
open RH.PrimeOrbits (GaugeInv Lk steps nrm st)

/-! ## 1. What the masses see -/

/-- The frame that turns the three cells by `1, ω, ω²`. -/
def clock : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, om, om ^ 2]

/-- **A third of a turn is a change of frame.** -/
theorem third_is_frame (μ : ℂ) : clockᴴ * clock = 1 ∧ clockᴴ * RH.TurnCost.turn μ * clock = RH.TurnCost.turn (μ * om) := by
  have c := om_conj
  have h := om_cube
  have e : clockᴴ = diagonal ![1, om ^ 2, om] := by
    rw [clock, diagonal_conjTranspose]; congr 1; funext i
    fin_cases i
    · simp
    · simpa using c
    · show (starRingEnd ℂ) (om ^ 2) = om
      rw [map_pow, c]; linear_combination om * h
  rw [e]
  constructor
  · rw [clock, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    fin_cases i
    · simp
    · show om ^ 2 * om = 1; linear_combination h
    · show om * om ^ 2 = 1; linear_combination h
  · ext i j
    rw [clock, mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [RH.TurnCost.turn, c] <;> first | ring1 | linear_combination (μ * om) * h

/-- **The masses see the phase only up to thirds and the hand.** -/
theorem same_levels_iff (μ ν : ℂ) : (∀ x : ℝ, (x - restE ν 0) * (x - restE ν 1) * (x - restE ν 2) = (x - restE μ 0) * (x - restE μ 1) * (x - restE μ 2)) ↔
    ∃ k : ℕ, ν = μ * om ^ k ∨ ν = (starRingEnd ℂ) μ * om ^ k := by
  have cubes : ∀ a b : ℂ, b ^ 3 = a ^ 3 → ∃ k : ℕ, b = a * om ^ k := fun a b h => by
    have f : (b - a * om ^ 0) * ((b - a * om ^ 1) * (b - a * om ^ 2)) = 0 := by
      linear_combination h + (-b ^ 2 * a + b * a ^ 2 * om) * om_sum - a ^ 3 * om_cube
    rcases mul_eq_zero.1 f with f | f
    · exact ⟨0, sub_eq_zero.1 f⟩
    · rcases mul_eq_zero.1 f with f | f
      exacts [⟨1, sub_eq_zero.1 f⟩, ⟨2, sub_eq_zero.1 f⟩]
  simp only [levels_roots]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have r : (ν ^ 3).re = (μ ^ 3).re := by linarith
    have n : normSq ν = normSq μ := by linarith
    have n3 : normSq (ν ^ 3) = normSq (μ ^ 3) := by rw [map_pow, map_pow, n]
    rw [normSq_apply, normSq_apply, r] at n3
    have i : ((ν ^ 3).im - (μ ^ 3).im) * ((ν ^ 3).im + (μ ^ 3).im) = 0 := by linear_combination n3
    rcases mul_eq_zero.1 i with i | i
    · obtain ⟨k, hk⟩ := cubes μ ν (Complex.ext r (by linarith))
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨-, a, b⟩ := fair_quantity μ
      obtain ⟨k, hk⟩ := cubes ((starRingEnd ℂ) μ) ν (Complex.ext (r.trans a.symm) (by rw [b]; linarith))
      exact ⟨k, Or.inr hk⟩
  · have o : ∀ k : ℕ, (om ^ k) ^ 3 = 1 := fun k => by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
    have s : ∀ k : ℕ, normSq (om ^ k) = 1 := fun k => by
      have h : normSq (om ^ k) ^ 3 = 1 := by rw [← map_pow, o, map_one]
      exact (pow_eq_one_iff_of_nonneg (normSq_nonneg _) (by norm_num)).1 h
    rintro ⟨k, rfl | rfl⟩ x
    · rw [mul_pow, o, mul_one, normSq_mul, s, mul_one]
    · rw [mul_pow, o, mul_one, normSq_mul, s, mul_one, normSq_conj, (fair_quantity μ).2.1]

/-! ## 2. The phase of an electric turn -/

/-- **The third of a turn is the centre of the colour group.** -/
theorem om_is_centre : om = root 3 := by
  have h : (2 * Real.pi * I / (3 : ℕ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have s : Real.sin (2 * Real.pi / 3) = √3 / 2 := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [root, h]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, c]; rfl
  · rw [exp_ofReal_mul_I_im, s]; rfl

/-- The phase that a full electric turn gives to the state `y`. -/
def elec (y : V8) : ℂ := cexp (2 * Real.pi * I * (charge y : ℂ))

/-- **The electric phase is a power of the centre**, the one of the colour digit. -/
theorem elec_is_centre {y : V8} (hy : Lat y) : elec y = root 3 ^ (2 * (digit 1 y).val) := by
  obtain ⟨n, h1, h2⟩ := charge_colour hy
  have hd : ((digit 1 y).val : ZMod 3) = digit 1 y := ZMod.natCast_zmod_val _
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ n - 2 * (digit 1 y).val := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
    push_cast
    rw [hd, h2]
    have t : (3 : ZMod 3) = 0 := by decide
    linear_combination -digit 1 y * t
  have c : (charge y : ℂ) = ((2 * (digit 1 y).val : ℕ) : ℂ) / 3 + m := by
    have q : (3 : ℚ) * charge y = 2 * (digit 1 y).val + 3 * m := by
      rw [h1]; have : n = 2 * (digit 1 y).val + 3 * m := by linarith
      rw [this]; push_cast; ring
    have q' : (3 : ℂ) * (charge y : ℂ) = 2 * (digit 1 y).val + 3 * m := by exact_mod_cast congrArg (fun r : ℚ => (r : ℂ)) q
    push_cast; linear_combination q' / 3
  rw [elec, c, root, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

/-- **The electric phase closes exactly for a state without colour**, exactly for a whole charge. -/
theorem elec_closes_iff {y : V8} (hy : Lat y) : (elec y = 1 ↔ digit 1 y = 0) ∧ (elec y = 1 ↔ ∃ m : ℤ, charge y = m) := by
  have a : elec y = 1 ↔ digit 1 y = 0 := by
    rw [elec_is_centre hy, (root_primitive (N := 3)).pow_eq_one_iff_dvd]
    generalize digit 1 y = d
    revert d; decide
  exact ⟨a, by rw [a]; exact not_iff_not.1 (fractional_iff hy).symm⟩

/-- After three turns it is closed; and if it does not close at once, the three turns add to zero. -/
theorem elec_turns {y : V8} (hy : Lat y) : elec y ^ 3 = 1 ∧ (elec y ≠ 1 → 1 + elec y + elec y ^ 2 = 0) := by
  have h : elec y ^ 3 = 1 := by rw [elec_is_centre hy, ← pow_mul, mul_comm, pow_mul, (root_primitive (N := 3)).pow_eq_one, one_pow]
  refine ⟨h, fun n => (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 n)⟩
  linear_combination h

/-- The electron, the muon and the tau close. -/
theorem leptons_close (k : Fin 3) : elec (lepton k) = 1 :=
  (elec_closes_iff ((RH.FamilyCoupling.root_iff _).1 (lepton_root k)).1).1.2 (lepton_facts k).2.2.2.1

/-! ## 3. What it costs -/

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- A gauge invariant state that takes the phase `z` when the links that cross a plane are turned by the centre. -/
def Carries (z : ℂ) (f : C(Lk L → SUN 3, ℝ)) : Prop :=
  GaugeInv f ∧ ∃ g : (Lk L → SUN 3) → ℂ, (∀ U, f U = (g U).re) ∧ ∀ (k : ℕ) U, g (RH.PrimeOrbits.flip (centre 3 ^ k) U) = z ^ k * g U

/-- A state whose phase does not close is twisted by the centre. -/
theorem carries_twisted {z : ℂ} (hz : 1 + z + z ^ 2 = 0) {f : C(Lk L → SUN 3, ℝ)} (h : Carries z f) : Twisted (centre 3) 3 f := by
  obtain ⟨-, g, hg, ht⟩ := h
  intro U
  simp only [hg, ht, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [zero_add, ← add_re, ← add_re, show z ^ 0 * g U + z ^ 1 * g U + z ^ 2 * g U = (1 + z + z ^ 2) * g U by ring, hz, zero_mul, zero_re]

/-- The step leaves the constant as it is. -/
theorem steps_one (β : ℝ) (l : List (Lk L)) : steps (sunHaar 3) (wt 3 β) l (1 : C(Lk L → SUN 3, ℝ)) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [steps, ih]
    ext z
    rw [RH.PrimeOrbits.st_apply]
    simp only [ContinuousMap.one_apply, mul_one]
    exact integral_wt

/-- **A length is paid exactly for a phase that does not close.** At every coupling `β ≥ 0`, in the step on the links: the states that carry the electric phase of `y` all fall by `quarkLink^L` or more if and only if `y` has colour. -/
theorem confined_iff (hβ : 0 ≤ β) {y : V8} (hy : Lat y) :
    (∀ f : C(Lk L → SUN 3, ℝ), Carries (elec y) f → nrm (sunHaar 3) (steps (sunHaar 3) (wt 3 β) Finset.univ.toList f) ≤ (quarkLink 3 β ^ L) ^ 2 * nrm (sunHaar 3) f) ↔ digit 1 y ≠ 0 := by
  obtain ⟨q0, q1⟩ := RH.QuarkFirst.quarkLink_mem hβ
  constructor
  · intro h h0
    have e : elec y = 1 := (elec_closes_iff hy).1.2 h0
    have k := h 1 ⟨fun _ _ => rfl, fun _ => 1, fun _ => by simp, fun _ _ => by rw [e]; simp⟩
    have n : nrm (sunHaar 3) (1 : C(Lk L → SUN 3, ℝ)) = 1 := by simp [nrm]
    rw [steps_one, n, mul_one] at k
    have : (quarkLink 3 β ^ L) ^ 2 < 1 := pow_lt_one₀ (pow_nonneg q0 _) (pow_lt_one₀ q0 q1 (NeZero.ne L)) two_ne_zero
    linarith
  · intro h f hf
    exact twist_colour integral_wt q0 q1.le (RH.QuarkFirst.one_quark_su3 hβ) centre_comm (by norm_num) hf.1
      (carries_twisted ((elec_turns hy).2 fun e => h ((elec_closes_iff hy).1.1 e)) hf)

/-- The centre multiplies the trace of a quark by its root. -/
theorem quark_power (k : ℕ) (g : SUN 3) : (quark 3).char (centre 3 ^ k * g) = root 3 ^ k * (quark 3).char g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, char_centre nality_quark, ih, pow_one, pow_succ']; ring

/-- **The straight quark line pays exactly that**: for every state with colour there is one that carries its phase, is not zero, and falls by `quarkLink^L`. -/
theorem line_pays (β : ℝ) {y : V8} (hy : Lat y) (hc : digit 1 y ≠ 0) :
    ∃ f : C(Lk L → SUN 3, ℝ), Carries (elec y) f ∧ 0 < nrm (sunHaar 3) f ∧ steps (sunHaar 3) (wt 3 β) Finset.univ.toList f = quarkLink 3 β ^ L • f := by
  have t : ∀ (k : ℕ) (z : Lk L → SUN 3), (quark 3).char (RH.PrimeOrbits.hol (RH.PrimeOrbits.flip (centre 3 ^ k) z) (RH.PrimeOrbits.linePath L L)) = root 3 ^ k * (quark 3).char (RH.PrimeOrbits.hol z (RH.PrimeOrbits.linePath L L)) := fun k z => by
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have := RH.PrimeOrbits.hol_line_flip (centre 3 ^ k) z n (by omega)
    rw [← hn] at this
    rw [this, quark_power]
  have r3 := (root_primitive (N := 3)).pow_eq_one
  have rc : (starRingEnd ℂ) (root 3) = root 3 ^ 2 := by rw [← om_is_centre]; exact om_conj
  refine ⟨RH.PrimeOrbits.loop (qt 3) (RH.PrimeOrbits.linePath L L), ⟨RH.PrimeOrbits.gaugeInv_line qt_conj, ?_⟩, RH.PrimeOrbits.nrm_loop_pos qt_one_ne _, ?_⟩
  · have d : digit 1 y = 1 ∨ digit 1 y = 2 := by
      revert hc; generalize digit 1 y = d; revert d; decide
    rcases d with d | d
    · have e : elec y = root 3 ^ 2 := by rw [elec_is_centre hy, d]; rfl
      refine ⟨fun U => (starRingEnd ℂ) ((quark 3).char (RH.PrimeOrbits.hol U (RH.PrimeOrbits.linePath L L))), fun U => (conj_re _).symm, fun k U => ?_⟩
      show (starRingEnd ℂ) _ = _
      rw [t, map_mul, map_pow, rc, e]
    · have e : elec y = root 3 := by
        rw [elec_is_centre hy, d]
        show root 3 ^ 4 = root 3
        linear_combination root 3 * r3
      exact ⟨fun U => (quark 3).char (RH.PrimeOrbits.hol U (RH.PrimeOrbits.linePath L L)), fun U => rfl, fun k U => by rw [e]; exact t k U⟩
  · have := quark_orbit (N := 3) β (RH.PrimeOrbits.linePath_nodup (L := L) le_rfl)
    rwa [RH.PrimeOrbits.linePath_length] at this

end RH.LightVortex

end

#print axioms RH.LightVortex.third_is_frame
#print axioms RH.LightVortex.same_levels_iff
#print axioms RH.LightVortex.om_is_centre
#print axioms RH.LightVortex.elec_is_centre
#print axioms RH.LightVortex.elec_closes_iff
#print axioms RH.LightVortex.elec_turns
#print axioms RH.LightVortex.leptons_close
#print axioms RH.LightVortex.carries_twisted
#print axioms RH.LightVortex.steps_one
#print axioms RH.LightVortex.confined_iff
#print axioms RH.LightVortex.quark_power
#print axioms RH.LightVortex.line_pays
