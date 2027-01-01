import Vendor.Whole.Jan01.LightVortex.Resonance
import Vendor.Whole.Jan01.LightVortex.FourSpace
import Vendor.Whole.Dec30.MassRule.TurnHand
import Vendor.Whole.Dec31.ThesisCh6.EtaCharacter
import Vendor.Whole.Dec24.ThetaEveryRank.Weighted

/-!
# The twisted photon and its three levels: 8, 16, 24, and 32 is 8 again

Tom, 2027-01-01: "the electron is a defect photon it can take on multiple energy levels and its twisted", "the higher levels muon, and tau higher energy exicitationg 16, 24 etc.", "32 is when it reset the cycle". His document: a turn of 360° gives the electron the sign −1, and only 720° gives it back (`docs/DERIVATION_CHAIN_CLEAN.md`, §3.0.7).

**1. The twist.** `Resonance.lean` gave the electron the whole turn of a round, as light has it. A spinor has half of it: the spin matrix of a turn by `θ` has the phases `± θ/2` (`RH.PenroseSky.boost`, as for Frobenius in `curve_moves`).
* **`one_round_flips`**: after the 429 cells of light space-time is back and the spinor has the sign −1; after twice as many both are back.
* **`twist_mass`**: with the spinor's phase the mass of a round of `N` cells is `√3 · m · sin(πN/429)`. `twist_closes`: it is zero exactly for the multiples of 429, as before.
* **`electron_is_lightest`**: now **no round shorter than light's is lighter than 428 cells**, and only the round of one cell is as light. With the whole turn the half round of 214 cells was lighter (`half_round_is_lighter`); with the twist it is the heaviest.
* **`twist_top`**: no round has more than 140 times the mass of 428 cells. So the muon, 207 times the electron, is not a round with another number of cells.

**2. The levels.** Light on an even lattice `L` of `n` dimensions has the partition function `θ_L/ηⁿ` (`lightZ`).
* **`light_turn`**: one turn of its time, `τ ↦ τ + 1`, multiplies it by `e^(−2πi n/24)`. **`rung_turn`**: in `8k` dimensions this is `ω^(2k)`, a whole number of thirds of a turn. **`rung_phase`**: and no other number, because the partition function is not zero (`lightZ_ne_zero`). Every even self-dual lattice has such a rung (`every_lattice_has_a_rung`).
* **`reset`**: two rungs `j, k` have the same phase exactly if `j ≡ k (mod 3)`. So 8, 16 and 24 differ, 24 closes, and **32 is 8 again**.
* **`rung_is_colour`**: this phase is what a third of a turn of the colours (`RH.TurnHand.third_turn`) does to the colour wave `2k`. **`level_reset`**: so the level of the rung `k` in `RH.TurnCost` is that of `k + 3`, and there are three levels, whose sum is zero.

**What it teaches.** Three is the number of steps of 8 in 24, and 24 is the one in `η = q^(1/24) ∏ (1 − qⁿ)`. The same three thirds of a turn are the three colour waves.

**What does not come out.** That the electron, the muon and the tau are these three: it is Tom's reading and is put in. Any three numbers are the levels of some turn with a common part added (`RH.FamilyCoupling`), so three masses do not test it. Nor does a fourth lepton contradict the arithmetic: it says that the phases repeat, not that nothing lives at 32.

**Triviality check.** `light_turn` is the law of `η` and that an even lattice has whole energies; physicists know it as the central charge modulo 24. `electron_is_lightest` is that the sine rises up to a quarter turn. The content is the join of both to the turns of the colours.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open RH.TurnCost Real
open scoped Matrix

/-! ## 1. The twist -/

/-- The weight of a turn to the next colour with the spinor's phase, half that of the round. -/
def spinTurn (m : ℝ) (N : ℤ) : ℂ := (m : ℂ) * Complex.exp ((roundPhase N / 2 / 3 : ℝ) * Complex.I)

/-- The mass of a twisted round of `N` cells. -/
def twistMass (m : ℝ) (N : ℤ) : ℝ := (restE (spinTurn m N) 2 - restE (spinTurn m N) 1) / 2

theorem twist_mass (m : ℝ) (N : ℤ) : twistMass m N = √3 * (m * sin (π * N / 429)) := by
  rw [twistMass, spinTurn, (mass_of_phase m (roundPhase N / 2)).2]
  congr 3; rw [roundPhase]; ring

/-- The spin matrix of a round of `N` cells: the phases are half of the round's. -/
theorem spin_round (N : ℤ) : RH.PenroseSky.boost (Complex.I * (roundPhase N : ℝ)) = !![Complex.exp ((roundPhase N / 2 : ℝ) * Complex.I), 0; 0, Complex.exp (-((roundPhase N / 2 : ℝ) * Complex.I))] := by
  have e : Complex.I * (roundPhase N : ℝ) / 2 = ((roundPhase N / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [RH.PenroseSky.boost, e]

/-- **After one round of light space-time is back and the spinor has the sign −1; after two rounds both are back.** -/
theorem one_round_flips : RH.PenroseSky.boost (Complex.I * (roundPhase 429 : ℝ)) = -1 ∧ (∀ X, RH.PenroseSky.move (RH.PenroseSky.boost (Complex.I * (roundPhase 429 : ℝ))) X = X) ∧ RH.PenroseSky.boost (Complex.I * (roundPhase 858 : ℝ)) = 1 := by
  have h1 : RH.PenroseSky.boost (Complex.I * (roundPhase 429 : ℝ)) = -1 := by
    have e : ((roundPhase 429 / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + 2 * π * Complex.I := by rw [roundPhase]; push_cast; ring
    have e1 : Complex.exp (((roundPhase 429 / 2 : ℝ) : ℂ) * Complex.I) = -1 := by rw [e, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]
    rw [spin_round, Complex.exp_neg, e1]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨h1, fun X => by rw [h1, RH.PenroseSky.move]; simp, ?_⟩
  have e : Complex.I * (roundPhase 858 : ℝ) = Complex.I * (roundPhase 429 : ℝ) + Complex.I * (roundPhase 429 : ℝ) := by rw [roundPhase, roundPhase]; push_cast; ring
  rw [e, ← boost_mul, h1]; simp

/-- **Light still closes, and nothing else.** -/
theorem twist_closes {m : ℝ} (hm : m ≠ 0) (N : ℤ) : twistMass m N = 0 ↔ (429 : ℤ) ∣ N := by
  have h3 : √3 ≠ 0 := by positivity
  rw [twist_mass, mul_eq_zero, or_iff_right h3, mul_eq_zero, or_iff_right hm, sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (k : ℝ) * 429 = N := by
      have := pi_ne_zero
      field_simp at hk
      linarith
    exact ⟨k, by have : k * 429 = N := by exact_mod_cast h1
                 omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem sin_cell_pos : 0 < sin (π / 429) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith [pi_pos])

theorem twist_electron {m : ℝ} (hm : 0 < m) : |twistMass m 428| = √3 * m * sin (π / 429) := by
  have h3 : 0 < √3 := by positivity
  have := sin_cell_pos
  rw [twist_mass, show π * ((428 : ℤ) : ℝ) / 429 = π - π / 429 by push_cast; ring, sin_pi_sub, abs_of_pos (by positivity)]; ring

/-- The sine at one cell is the least of the sines up to light's round, and is met only at the two ends. -/
theorem sin_least {N : ℤ} (h1 : 0 < N) (h2 : N < 429) : sin (π / 429) ≤ sin (π * N / 429) ∧ (sin (π * N / 429) = sin (π / 429) → N = 1 ∨ N = 428) := by
  have hp := pi_pos
  have low : ∀ M : ℤ, 1 < M → M ≤ 214 → sin (π / 429) < sin (π * M / 429) := by
    intro M a b
    have a' : (1 : ℝ) < M := by exact_mod_cast a
    have b' : (M : ℝ) ≤ 214 := by exact_mod_cast b
    refine sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [show 0 < π / 429 by positivity]) ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    · rw [div_lt_div_iff_of_pos_right (by norm_num)]; nlinarith
  have flip : sin (π * N / 429) = sin (π * ((429 - N : ℤ) : ℝ) / 429) := by
    rw [← sin_pi_sub]; congr 1; push_cast; ring
  rcases lt_trichotomy N 1 with h | h | h
  · omega
  · subst h
    exact ⟨by simp, fun _ => Or.inl rfl⟩
  · rcases le_or_gt N 214 with h' | h'
    · have := low N h h'
      exact ⟨this.le, fun e => absurd e this.ne'⟩
    · rcases eq_or_ne N 428 with rfl | h''
      · refine ⟨by rw [flip]; norm_num, fun _ => Or.inr rfl⟩
      · have := low (429 - N) (by omega) (by omega)
        rw [← flip] at this
        exact ⟨this.le, fun e => absurd e this.ne'⟩

/-- **With the twist the electron is the lightest round**: no round shorter than light's has a smaller mass than that of 428 cells, and only the round of one cell has the same. -/
theorem electron_is_lightest {m : ℝ} (hm : 0 < m) {N : ℤ} (h1 : 0 < N) (h2 : N < 429) : |twistMass m 428| ≤ |twistMass m N| ∧ (|twistMass m N| = |twistMass m 428| ↔ N = 1 ∨ N = 428) := by
  have h3 : 0 < √3 := by positivity
  obtain ⟨a, b⟩ := sin_least h1 h2
  have c := sin_cell_pos
  have e : |twistMass m N| = √3 * m * sin (π * N / 429) := by
    rw [twist_mass, abs_of_nonneg (by have := c.le.trans a; positivity)]; ring
  rw [twist_electron hm, e]
  refine ⟨mul_le_mul_of_nonneg_left a (by positivity), fun h => b (mul_left_cancel₀ (by positivity) h), ?_⟩
  rintro (rfl | rfl)
  · simp
  · rw [show π * ((428 : ℤ) : ℝ) / 429 = π - π / 429 by push_cast; ring, sin_pi_sub]

/-- **No round is 140 times as heavy as the electron.** -/
theorem twist_top {m : ℝ} (hm : 0 < m) (N : ℤ) : |twistMass m N| < 140 * |twistMass m 428| := by
  have h3 : 0 < √3 := by positivity
  have hp := pi_gt_d4
  have hp' := pi_lt_d4
  have a : 1 < 140 * sin (π / 429) := by
    have h := sin_gt_sub_cube (x := π / 429) (by positivity)
    have h4 : (0.00732 : ℝ) < π / 429 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    have h5 : π / 429 < 0.00733 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    have h6 : (π / 429) ^ 3 < 0.00733 ^ 3 := pow_lt_pow_left₀ h5 (by positivity) (by norm_num)
    norm_num at h6 h4 ⊢
    linarith
  rw [twist_electron hm, twist_mass, abs_mul, abs_mul, abs_of_pos h3, abs_of_pos hm]
  calc √3 * (m * |sin (π * N / 429)|) ≤ √3 * (m * 1) := by gcongr; exact abs_sin_le_one _
    _ < √3 * m * (140 * sin (π / 429)) := by rw [mul_one]; exact lt_mul_of_one_lt_right (by positivity) a
    _ = _ := by ring

/-! ## 2. The levels -/

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN RH.ThetaEveryRank

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))

/-- **The partition function of light on the lattice `L`**: the sum over its charges, over `η` for each direction. -/
def lightZ (τ : ℂ) : ℂ := thetaSeries L τ / ModularForm.eta τ ^ n

/-- **One turn of the time**: the partition function of light on an even lattice of `n` dimensions is multiplied by `e^(−2πi n/24)`. -/
theorem light_turn (hE : EvenNormSq L) (τ : ℂ) : lightZ L (τ + 1) = Complex.exp (-(2 * π * Complex.I * n / 24)) * lightZ L τ := by
  have h1 : thetaSeries L (τ + 1) = thetaSeries L τ := by rw [← wSeries_one, ← wSeries_one, wSeries_add_one L hE]
  have h2 : Complex.exp (2 * π * Complex.I / 24) ^ n = Complex.exp (2 * π * Complex.I * n / 24) := by rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [lightZ, lightZ, h1, RH.ThesisCh6.EtaCharacter.eta_add_one, mul_pow, h2, Complex.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The phase of the rung `k` is `ω^(2k)`. -/
theorem third_phase (k : ℕ) : Complex.exp (-(2 * π * Complex.I * ((8 * k : ℕ) : ℂ) / 24)) = om ^ (2 * k) := by
  have h : Complex.exp (-(2 * π * Complex.I / 3)) = om ^ 2 := by
    have e : Complex.exp (2 * π * Complex.I / 3) = om := by rw [← RH.TurnHand.exp_third]; congr 1; push_cast; ring
    rw [Complex.exp_neg, e]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact om_cube)
  rw [pow_mul, ← h, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- **In `8k` dimensions the phase of one turn is a whole number of thirds of a turn.** -/
theorem rung_turn {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (τ : ℂ) : lightZ L (τ + 1) = om ^ (2 * k) * lightZ L τ := by
  subst hn
  rw [light_turn L hE, ← third_phase]

/-- **The partition function is not zero**: at the time `τ = i` it is a sum of positive numbers over one that is not zero. -/
theorem lightZ_ne_zero [DiscreteTopology L] [IsZLattice ℝ L] : lightZ L Complex.I ≠ 0 := by
  exact div_ne_zero (theta_I_ne_zero L) (pow_ne_zero _ (ModularForm.eta_ne_zero (by simp : 0 < (Complex.I : ℂ).im)))

/-- **The rung `k` has the phase `ω^(2k)` and no other.** -/
theorem rung_phase [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (c : ℂ) : (∀ τ, lightZ L (τ + 1) = c * lightZ L τ) ↔ c = om ^ (2 * k) :=
  ⟨fun h => mul_right_cancel₀ (lightZ_ne_zero L) ((h _).symm.trans (rung_turn L hn hE _)), fun h τ => h ▸ rung_turn L hn hE τ⟩

/-- **Every even self-dual lattice stands on a rung**: its dimension is `8k`, and the light on it has the phase `ω^(2k)`. -/
theorem every_lattice_has_a_rung [DiscreteTopology L] [IsZLattice ℝ L] (hE : EvenNormSq L) (hU : Unimodular L) : ∃ k, n = 8 * k ∧ ∀ τ, lightZ L (τ + 1) = om ^ (2 * k) * lightZ L τ := by
  obtain ⟨k, hk⟩ := dvd_eight_of_theta L hE hU
  exact ⟨k, hk, rung_turn L hk hE⟩

/-- **The cycle**: two rungs have the same phase exactly if they differ by a multiple of three. So the phases at 8, 16, 24 are different, at 24 it is 1, and 32 has that of 8. -/
theorem reset (j k : ℕ) : om ^ (2 * j) = om ^ (2 * k) ↔ j ≡ k [MOD 3] := by
  have hp : IsPrimitiveRoot om 3 := by
    have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have e : Complex.exp (2 * π * Complex.I / (3 : ℕ)) = om := by rw [← RH.TurnHand.exp_third]; congr 1; push_cast; ring
    rwa [e] at h
  rw [(hp.isOfFinOrder (by norm_num)).pow_eq_pow_iff_modEq, ← hp.eq_orderOf]
  constructor
  · intro h; exact Nat.ModEq.cancel_left_of_coprime (by norm_num) h
  · intro h; exact h.mul_left 2

theorem eight_sixteen_twentyfour : om ^ (2 * 1) ≠ om ^ (2 * 2) ∧ om ^ (2 * 2) ≠ om ^ (2 * 3) ∧ om ^ (2 * 1) ≠ om ^ (2 * 3) ∧ om ^ (2 * 3) = 1 ∧ om ^ (2 * 4) = om ^ (2 * 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, (reset 4 1).2 (by decide)⟩
  · exact absurd ((reset 1 2).1 h) (by decide)
  · exact absurd ((reset 2 3).1 h) (by decide)
  · exact absurd ((reset 1 3).1 h) (by decide)
  · rw [pow_mul', om_cube, one_pow]

/-- **One turn of the light on the rung `k` is a third of a turn of the colours** on the colour wave `2k`. -/
theorem rung_is_colour (k : ℕ) : NormedSpace.exp (((2 * π / 3 : ℝ) * Complex.I : ℂ) • RH.TurnHand.spinL) *ᵥ RH.TurnCost.wave (2 * k) = om ^ (2 * k) • RH.TurnCost.wave (2 * k) := by
  rw [RH.TurnHand.third_turn, wave_eq]
  have h : (om ^ (2 * k)) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
  generalize om ^ (2 * k) = z at h
  ext c
  fin_cases c <;> simp [RH.TurnHand.carry, Matrix.mulVec, dotProduct]
  · ring
  · linear_combination -h

/-- **There are three levels, and the fourth is the first**, for every turn `μ`; their sum is zero. -/
theorem level_reset (μ : ℂ) : (∀ k, restE μ (2 * (k + 3)) = restE μ (2 * k)) ∧ restE μ (2 * 1) + restE μ (2 * 2) + restE μ (2 * 3) = 0 := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [restE, restE, (reset (k + 3) k).2 (by simp [Nat.ModEq])]
  · have h1 : om ^ (2 * 2) = om := by linear_combination om * om_cube
    have h2 : om ^ (2 * 3) = 1 := by rw [pow_mul', om_cube, one_pow]
    have h3 : (μ * om ^ 2 + μ * om + μ * 1).re = 0 := by rw [show μ * om ^ 2 + μ * om + μ * 1 = μ * (1 + om + om ^ 2) by ring, om_sum]; simp
    simp only [restE, h1, h2, mul_one] at h3 ⊢
    simp only [Complex.add_re] at h3
    linarith

end RH.LightVortex

end

#print axioms RH.LightVortex.twist_mass
#print axioms RH.LightVortex.spin_round
#print axioms RH.LightVortex.one_round_flips
#print axioms RH.LightVortex.twist_closes
#print axioms RH.LightVortex.electron_is_lightest
#print axioms RH.LightVortex.twist_top
#print axioms RH.LightVortex.light_turn
#print axioms RH.LightVortex.rung_turn
#print axioms RH.LightVortex.lightZ_ne_zero
#print axioms RH.LightVortex.rung_phase
#print axioms RH.LightVortex.every_lattice_has_a_rung
#print axioms RH.LightVortex.reset
#print axioms RH.LightVortex.eight_sixteen_twentyfour
#print axioms RH.LightVortex.rung_is_colour
#print axioms RH.LightVortex.level_reset
