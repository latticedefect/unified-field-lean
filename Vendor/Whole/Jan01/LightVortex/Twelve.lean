import Vendor.Whole.Jan01.LightVortex.Slip
import Vendor.Whole.Dec30.TwinLink.BetweenChain

/-!
# Where the 143 comes from: the twelve contacts, gone through twice

Tom, 2027-01-01: "429 is 143 × 3, we should have something", "look for it".

**What the tree had.** The thesis (ch. 4 §4.3.4) has the phase period as `Z_A² − 1 = 143`, the 144 pairs of the twelve contacts less the one pattern that nothing moves, and light as `lcm(3, 143) = 429` (`RH.ThesisCh4`'s `phase_period`, `photon_closure`: the arithmetic). `RH.TwinLink.between_twin_chain` has the count: 144 pairs of contacts, and 143 harmonics when the singlet is taken out. Both count patterns. Neither says why a phase should come back after so many cells, and a count is not a period.

**What gives a period.**
* **`twice_twelve_iff`**: take a phase twelvefold, and the result twelvefold again. It is the phase again exactly if 143 of it are a whole number of turns. So 143 cells close for the phases that two passes through the twelve contacts bring back.
* **`same_hand_iff`**, **`other_hand_iff`**: one pass brings a phase back to itself exactly if 11 of it close, and to its mirror image exactly if 13 do. **`two_hands`**: every phase of the 143 is one of each, in one way, and one pass keeps the first and turns over the second. So `143 = 11 · 13` is what the pass keeps, times what it turns over, and the turning over is why it takes two.
* **`smallest_cell`**: among cells of `1/M` of a turn, two passes bring the phase back exactly if `M` divides 143; so `1/143` is the smallest.
* **`pairs_are_one_colour`**: in the turn of the colours a cell is `1/429` (`cellPhase`), and as many cells as there are pairs of contacts, 144, are one cell and one colour more. So the three in `3 · 143` is the colours.

**Three clocks.** **`three_clocks`**: a round of cells is back exactly if it is back on a clock of 3, one of 11 and one of 13. **`who_is_open`**: one colour is open on the clock of 3 only. The electron is one short on all three.

**What it teaches.** The 143 is not a number beside the 12: it is the 12 with the rule that two passes are the identity. That is a flip, like the spinor's: once through turns a part of the phase over, twice brings it back.

**What does not come out.** The rule itself; the reason for the two is the mirror in time, `NodePass.lean`. That a pass through the contacts takes a phase twelvefold, and that two of them are the identity, is put in where 143 was put in before. The gain is that what is put in is now the number of contacts and a flip. The rule asks for `M` to divide 143, and the smallest cell is taken. That this flip is the electron's half turn is `FlipTurn.lean`.

**Triviality check.** `z^144 = z` and `z^143 = 1` are one equation, and the rest is the Chinese remainder theorem. The content is the join to the count of contacts and to the cells of the electron's round.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real RH.TurnCost

/-! ## The pass through the twelve -/

/-- **Two passes bring a phase back exactly if 143 of it close.** The 12 is the number of contacts in the close packing. -/
theorem twice_twelve_iff {z : ℂ} (hz : z ≠ 0) :
    ((z ^ (RH.TwelveRound.contacts 2).card) ^ (RH.TwelveRound.contacts 2).card = z ↔ z ^ 143 = 1) ∧ (RH.TwelveRound.contacts 2).card = 12 := by
  have c : (RH.TwelveRound.contacts 2).card = 12 := RH.TwelveRound.ringing_seven.1
  rw [c, ← pow_mul, show 12 * 12 = 143 + 1 from rfl, pow_succ]
  exact ⟨⟨fun h => mul_right_cancel₀ hz (by rw [h, one_mul]), fun h => by rw [h, one_mul]⟩, rfl⟩

/-- One pass keeps a phase exactly if 11 of it close. -/
theorem same_hand_iff {z : ℂ} (hz : z ≠ 0) : z ^ 12 = z ↔ z ^ 11 = 1 := by
  rw [show 12 = 11 + 1 from rfl, pow_succ]
  exact ⟨fun h => mul_right_cancel₀ hz (by rw [h, one_mul]), fun h => by rw [h, one_mul]⟩

/-- One pass turns a phase over exactly if 13 of it close. -/
theorem other_hand_iff {z : ℂ} (hz : z ≠ 0) : z ^ 12 = z⁻¹ ↔ z ^ 13 = 1 := by
  have e : z ^ 13 = z ^ 12 * z := pow_succ z 12
  rw [e]
  exact ⟨fun h => by rw [h, inv_mul_cancel₀ hz], eq_inv_of_mul_eq_one_left⟩

/-- **The two hands**: a phase of which 143 close is, in one way, a phase that one pass keeps times one that it turns over. -/
theorem two_hands {z : ℂ} (hz : z ^ 143 = 1) : ∃! p : ℂ × ℂ, p.1 ^ 11 = 1 ∧ p.2 ^ 13 = 1 ∧ z = p.1 * p.2 ∧ z ^ 12 = p.1 * p.2⁻¹ := by
  have z0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have h144 : z ^ 144 = z := by rw [show 144 = 143 + 1 from rfl, pow_succ, hz, one_mul]
  refine ⟨(z ^ 78, z ^ 66), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (z ^ 78) ^ 11 = 1
    rw [← pow_mul, show 78 * 11 = 143 * 6 from rfl, pow_mul, hz, one_pow]
  · show (z ^ 66) ^ 13 = 1
    rw [← pow_mul, show 66 * 13 = 143 * 6 from rfl, pow_mul, hz, one_pow]
  · show z = z ^ 78 * z ^ 66
    rw [← pow_add, h144]
  · show z ^ 12 = z ^ 78 * (z ^ 66)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ z0), ← pow_add]
  · rintro ⟨u, v⟩ ⟨hu, hv, e, -⟩
    simp only at hu hv e
    have a : z ^ 78 = u := by
      rw [e, mul_pow, show 78 = 13 * 6 from rfl, pow_mul v, hv, one_pow, mul_one, show 13 * 6 = 11 * 7 + 1 from rfl, pow_succ, pow_mul, hu, one_pow, one_mul]
    have b : z ^ 66 = v := by
      rw [e, mul_pow, show 66 = 11 * 6 from rfl, pow_mul u, hu, one_pow, one_mul, show 11 * 6 = 13 * 5 + 1 from rfl, pow_succ, pow_mul, hv, one_pow, one_mul]
    rw [a, b]

/-- **The smallest cell**: a cell of `1/M` of a turn is brought back by two passes exactly if `M` divides 143. -/
theorem smallest_cell {M : ℕ} (hM : 0 < M) : ((Complex.exp ((2 * π * (1 / M) : ℝ) * Complex.I)) ^ 12) ^ 12 = Complex.exp ((2 * π * (1 / M) : ℝ) * Complex.I) ↔ M ∣ 143 := by
  have c := RH.TwelveRound.ringing_seven.1
  have h := (twice_twelve_iff (Complex.exp_ne_zero ((2 * π * (1 / M) : ℝ) * Complex.I))).1
  rw [c] at h
  have M0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [h, ← Complex.exp_nat_mul, show ((143 : ℕ) : ℂ) * ((2 * π * (1 / M) : ℝ) * Complex.I) = ((2 * π * (143 / M) : ℝ) : ℂ) * Complex.I by push_cast; ring, turns_closed]
  constructor
  · rintro ⟨j, hj⟩
    have a : (143 : ℝ) = M * j := by field_simp at hj; linarith
    have b : (143 : ℤ) = M * j := by exact_mod_cast a
    exact Int.natCast_dvd_natCast.1 ⟨j, by exact_mod_cast b⟩
  · rintro ⟨j, hj⟩
    have a : (143 : ℝ) = M * j := by exact_mod_cast hj
    exact ⟨j, by rw [a]; push_cast; field_simp⟩

/-! ## The cells of a round -/

/-- **As many cells as pairs of contacts are one cell and one colour more.** -/
theorem pairs_are_one_colour : cellPhase (((RH.TwelveRound.contacts 2).card : ℤ) ^ 2) = om * cellPhase 1 ∧ cellPhase 143 = om := by
  have h : cellPhase 143 = om := by
    rw [cellPhase, ← RH.TurnHand.exp_third]; congr 3; push_cast; ring
  refine ⟨?_, h⟩
  rw [RH.TwelveRound.ringing_seven.1, ← h, cellPhase, cellPhase, cellPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Three clocks**: a round is back exactly if it is back on the clocks of 3, 11 and 13. -/
theorem three_clocks (N : ℤ) : cellPhase N = 1 ↔ (3 : ℤ) ∣ N ∧ (11 : ℤ) ∣ N ∧ (13 : ℤ) ∣ N := by
  rw [cellPhase_one]; omega

/-- **Who is open where**: one colour on the clock of 3 only; the electron is one short on all three. -/
theorem who_is_open : (¬ (3 : ℤ) ∣ 143 ∧ (11 : ℤ) ∣ 143 ∧ (13 : ℤ) ∣ 143) ∧ ((3 : ℤ) ∣ 428 + 1 ∧ (11 : ℤ) ∣ 428 + 1 ∧ (13 : ℤ) ∣ 428 + 1) := by omega

end RH.LightVortex

end

#print axioms RH.LightVortex.twice_twelve_iff
#print axioms RH.LightVortex.same_hand_iff
#print axioms RH.LightVortex.other_hand_iff
#print axioms RH.LightVortex.two_hands
#print axioms RH.LightVortex.smallest_cell
#print axioms RH.LightVortex.pairs_are_one_colour
#print axioms RH.LightVortex.three_clocks
#print axioms RH.LightVortex.who_is_open
