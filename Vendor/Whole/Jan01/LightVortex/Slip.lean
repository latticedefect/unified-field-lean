import Vendor.Whole.Jan01.LightVortex.Confinement

/-!
# The electron's missing cell cannot be held by colour, so it closes by going round: 429 times

Tom, 2027-01-01: "the electron solves its tiny colour defect by twisting, why it has higher periodicity".

**What the tree had**, used by name: the electron's round of `428 = 142 + 143 + 143` cells, one short in one colour, beside light's 429 (`RH.LightVortex.electron_misses`, `light_closes`); the loop with a twist (`Closes`, `Mobius.lean`); the spin matrix of a round (`spin_round`); light in `8k` dimensions (`rung_turn`); the states that carry a phase across a plane (`Carries`, `confined_iff`, `Confinement.lean`).

**1. Colour holds whole thirds and nothing else.** **`only_thirds_are_held`**: a state of the links that is not zero can carry a phase `z` only if `z³ = 1`. **`defect_is_not_held`**: so no state carries the phase of the electron's missing cell. A quark's third can be held, at a price that grows with the length; the electron's defect is too small to be held at any price.

**2. What is not held closes by going round.** **`comes_back_iff`**: on a loop with the twist `δ` a wave is back after `n` rounds exactly if `nδ` is whole. **`period_is_denominator`**: for a twist `p/q` in lowest terms, exactly if `q` divides `n`. So a twist of a half needs two rounds, a third needs three.
* **`periods`**: light is back after one round, one colour after three, and the electron after **429** and not before. `misses_add_to_zero`: over those rounds its phases add to zero.
* **`slips_through_the_colours`**: every round it slips by one cell. After 143 rounds it has slipped by one whole colour, its phase is `ω²`, and the spinor is back; at no round before is its phase a whole number of thirds, and at no round before is the spinor back. After three times 143 it has been through all three colours.

**3. A long period is a small mass.** **`longer_is_lighter`**: on a loop of radius `R` with the twist `1/q` the least energy is `1/(qR)`.

**4. The dimensions.** **`rung_period`**: light on an even lattice of `8k` dimensions is back after `n` turns of its time exactly if `3 ∣ kn`. So 8 and 16 need three turns, and 24 needs one.

**What it teaches.** A phase that does not close has two ways out. A whole third can be closed by others, two more quarks, or be held by a string. A smaller one can only be closed by its own repetition. Both are one rule, that the number of pieces is the denominator. The electron has the longest period that 429 cells allow.

**What does not come out.** That a cell is `1/429` of light's round is the document's and is put in, so 429 is not a prediction of a number. No period of 429 rounds is known in nature. The electron's turn of 720° is a twist of a half (`mobius_two_turns`) and is another twist than this one: how the missing cell forces the half is `FlipTurn.lean`. Part 4 has one period for 8 and for 16, so it does not tell the electron from the muon.

**Triviality check.** `periods` is the order of 428 modulo 429, and any number of cells prime to 429 has the same. `period_is_denominator` is a fraction in lowest terms. The content is `only_thirds_are_held` beside them: which phases can be held, and which have to go round.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real RH.TurnCost RH.ColourGlue StatementsV3
open RH.PrimeOrbits (Lk)

/-! ## 1. What colour can hold -/

section held

variable {L : ℕ} [NeZero L]

/-- **Colour holds whole thirds and nothing else**: a state that is not zero carries `z` only if `z³ = 1`. -/
theorem only_thirds_are_held {z : ℂ} {f : C(Lk L → SUN 3, ℝ)} (h : Carries z f) (hf : f ≠ 0) : z ^ 3 = 1 := by
  obtain ⟨-, g, hg, ht⟩ := h
  by_contra hz
  refine hf (ContinuousMap.ext fun U => ?_)
  have e : RH.PrimeOrbits.flip (centre 3 ^ 3) U = U := by
    rw [centre_pow]; funext l; simp [RH.PrimeOrbits.flip, RH.PrimeOrbits.two]
  have k := ht 3 U
  rw [e] at k
  have k' : (z ^ 3 - 1) * g U = 0 := by linear_combination -k
  rw [hg, (mul_eq_zero.1 k').resolve_left (sub_ne_zero.2 hz)]; rfl

end held

/-! ## 2. Going round -/

/-- A phase of `x` turns is closed exactly if `x` is whole. -/
theorem turns_closed (x : ℝ) : Complex.exp ((2 * π * x : ℝ) * Complex.I) = 1 ↔ ∃ j : ℤ, x = j := by
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have a : ((2 * π * x : ℝ) : ℂ) * Complex.I = ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [h]; push_cast; ring
  have b : 2 * π * x = m * (2 * π) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero a
  have c : 2 * π * (x - m) = 0 := by linear_combination b
  linarith [(mul_eq_zero.1 c).resolve_left (by positivity)]

/-- **A wave on a twisted loop is back after `n` rounds exactly if `n` times the twist is whole.** -/
theorem comes_back_iff {R δ k : ℝ} (h : Closes R δ k) (n : ℕ) : (∀ s, loopWave k (s + n * (2 * π * R)) = loopWave k s) ↔ ∃ j : ℤ, n * δ = j := by
  obtain ⟨j, hj⟩ := closes_iff.1 h
  have e : ∀ s, loopWave k (s + n * (2 * π * R)) = loopWave k s * Complex.exp ((2 * π * (n * δ) : ℝ) * Complex.I) := fun s => by
    rw [loopWave, loopWave, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n * j, ?_⟩
    have : k * (s + n * (2 * π * R)) = k * s + 2 * π * (n * δ) + n * j * (2 * π) := by linear_combination 2 * π * n * hj
    rw [this]; push_cast; ring
  rw [← turns_closed]
  constructor
  · intro g
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (((e 0).symm.trans (g 0)).trans (mul_one _).symm)
  · intro g s; rw [e, g, mul_one]

/-- **The period is the denominator of the twist.** -/
theorem period_is_denominator {R k : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q) (hp : IsCoprime (q : ℤ) p) (h : Closes R (p / q) k) (n : ℕ) : (∀ s, loopWave k (s + n * (2 * π * R)) = loopWave k s) ↔ q ∣ n := by
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [comes_back_iff h]
  constructor
  · rintro ⟨j, hj⟩
    have a : (n : ℝ) * p = q * j := by field_simp at hj; linarith
    have b : (n : ℤ) * p = q * j := by exact_mod_cast a
    exact_mod_cast hp.dvd_of_dvd_mul_right ⟨j, b⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m * p, by push_cast; field_simp⟩

/-- The phase by which a round of `N` cells turns the three colours, `1/429` of a turn for each cell. -/
def cellPhase (N : ℤ) : ℂ := Complex.exp ((2 * π * (N / 429) : ℝ) * Complex.I)

/-- It is the phase of the turn that gives the electron its mass. -/
theorem cellPhase_is_turn (m : ℝ) (N : ℤ) : cellTurn m N = m * cellPhase N := by
  rw [cellTurn, cellPhase, roundPhase]; congr 4; ring

theorem cellPhase_pow (N : ℤ) (n : ℕ) : cellPhase N ^ n = cellPhase (N * n) := by
  rw [cellPhase, cellPhase, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem cellPhase_one (N : ℤ) : cellPhase N = 1 ↔ (429 : ℤ) ∣ N := by
  rw [cellPhase, turns_closed]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by have : (N : ℝ) = 429 * j := by linarith
                 exact_mod_cast this⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, by push_cast; ring⟩

/-- **How many rounds until it is back**: light one, one colour three, the electron 429. -/
theorem periods (n : ℕ) : cellPhase 429 ^ n = 1 ∧ (cellPhase 143 ^ n = 1 ↔ 3 ∣ n) ∧ (cellPhase 428 ^ n = 1 ↔ 429 ∣ n) := by
  simp only [cellPhase_pow, cellPhase_one]
  exact ⟨⟨n, rfl⟩, by omega, by omega⟩

/-- Over its 429 rounds the electron's phases add to zero. -/
theorem misses_add_to_zero : ∑ n ∈ Finset.range 429, cellPhase 428 ^ n = 0 := by
  have h : IsPrimitiveRoot (cellPhase 428) 429 := ⟨(periods 429).2.2.2 dvd_rfl, fun n h => (periods n).2.2.1 h⟩
  exact h.geom_sum_eq_zero (by norm_num)

/-- **The phase of the electron's missing cell is not held by any state of the links.** -/
theorem defect_is_not_held {L : ℕ} [NeZero L] {f : C(Lk L → SUN 3, ℝ)} (h : Carries (cellPhase 428) f) : f = 0 := by
  by_contra hf
  have := (periods 3).2.2.1 (only_thirds_are_held h hf)
  omega

/-- The spinor of a round of `N` cells is back exactly if `286 ∣ N`. -/
theorem spin_back_iff (N : ℤ) : RH.PenroseSky.boost (Complex.I * (roundPhase N : ℝ)) = 1 ↔ (286 : ℤ) ∣ N := by
  have e : Complex.exp ((roundPhase N / 2 : ℝ) * Complex.I) = 1 ↔ (286 : ℤ) ∣ N := by
    rw [show roundPhase N / 2 = 2 * π * (N / 286) by rw [roundPhase]; ring, turns_closed]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by have : (N : ℝ) = 286 * j := by linarith
                   exact_mod_cast this⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, by push_cast; ring⟩
  rw [← e, spin_round]
  constructor
  · intro h; simpa using congrFun (congrFun h 0) 0
  · intro h
    rw [Complex.exp_neg, h]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **The electron slips through the three colours**: its phase is a whole number of thirds exactly after a multiple of 143 rounds, and so is the spinor back; after 143 it is `ω²`, one whole colour. -/
theorem slips_through_the_colours (n : ℕ) : ((cellPhase 428 ^ n) ^ 3 = 1 ↔ 143 ∣ n) ∧ (RH.PenroseSky.boost (Complex.I * (roundPhase (428 * n) : ℝ)) = 1 ↔ 143 ∣ n) ∧ cellPhase 428 ^ 143 = om ^ 2 := by
  refine ⟨by rw [← pow_mul, (periods _).2.2]; omega, by rw [spin_back_iff]; omega, ?_⟩
  rw [cellPhase_pow, cellPhase, om_is_centre, root, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨142, by push_cast; ring⟩

/-! ## 3. A long period is a small mass -/

/-- **The longer the period, the lighter**: with the twist `1/q` the least energy on the loop is `1/(qR)`. -/
theorem longer_is_lighter {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : 2 ≤ q) : Closes R (1 / q) (1 / (q * R)) ∧ ∀ k, Closes R (1 / q) k → 1 / (q * R) ≤ |k| := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have i0 : 0 < 1 / (q : ℝ) := by positivity
  have i2 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) q2
  refine ⟨closes_iff.2 ⟨0, by field_simp; norm_num⟩, fun k h => ?_⟩
  obtain ⟨j, hj⟩ := closes_iff.1 h
  have a : 1 / (q : ℝ) ≤ |(j : ℝ) + 1 / q| := by
    rcases le_or_gt 0 j with a | a
    · have : (0 : ℝ) ≤ j := by exact_mod_cast a
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  rw [← hj, abs_mul, abs_of_pos hR] at a
  rw [show 1 / (q * R) = 1 / q / R by field_simp, div_le_iff₀ hR]; exact a

/-! ## 4. The dimensions -/

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN in
/-- **Light in `8k` dimensions is back after `n` turns of its time exactly if `3 ∣ kn`**: three turns for 8 and 16, one for 24. -/
theorem rung_period {d k : ℕ} (hd : d = 8 * k) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] (hE : EvenNormSq L) (n : ℕ) :
    (∀ τ, lightZ L (τ + n) = lightZ L τ) ↔ 3 ∣ k * n := by
  have e : ∀ (n : ℕ) τ, lightZ L (τ + n) = om ^ (2 * k * n) * lightZ L τ := fun n => by
    induction n with
    | zero => intro τ; simp
    | succ n ih => intro τ; rw [show τ + ((n + 1 : ℕ) : ℂ) = τ + n + 1 by push_cast; ring, rung_turn L hd hE, ih]; ring
  have p : om ^ (2 * k * n) = 1 ↔ 3 ∣ k * n := by
    rw [om_is_centre, (root_primitive (N := 3)).pow_eq_one_iff_dvd, mul_assoc]
    generalize k * n = a; omega
  rw [← p]
  exact ⟨fun h => mul_right_cancel₀ (lightZ_ne_zero L) (by rw [← e, h, one_mul]), fun h τ => by rw [e, h, one_mul]⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.only_thirds_are_held
#print axioms RH.LightVortex.turns_closed
#print axioms RH.LightVortex.comes_back_iff
#print axioms RH.LightVortex.period_is_denominator
#print axioms RH.LightVortex.cellPhase_is_turn
#print axioms RH.LightVortex.cellPhase_pow
#print axioms RH.LightVortex.cellPhase_one
#print axioms RH.LightVortex.periods
#print axioms RH.LightVortex.misses_add_to_zero
#print axioms RH.LightVortex.defect_is_not_held
#print axioms RH.LightVortex.spin_back_iff
#print axioms RH.LightVortex.slips_through_the_colours
#print axioms RH.LightVortex.longer_is_lighter
#print axioms RH.LightVortex.rung_period
