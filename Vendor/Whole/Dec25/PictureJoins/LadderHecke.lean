import Theorems.Thm_RH_DLadder_Low_two_squares_count
import Theorems.Thm_RH_DLadder_rE8_eq
import Vendor.Nov02.DLadderFour

/-!
# One Hecke eigenvalue up the ladder of number systems: Gaussian integers, Hurwitz quaternions, `E8`

Tom, 2026-12-25: "it the same heck, but we are doing from intergers, to gausian, the quaterinons to octavians as we go up
the dimensions ladder".

The three counts are in the tree as three theorems of three files, proved by three methods, and no statement named them
together:
* `RH.DLadder.Low.two_squares_count` (`Theorems/Thm_RH_DLadder_Low_two_squares_count.lean`): the Gaussian integers of norm
  `n` number `4 ∑_{d ∣ n} χ₄(d)`, by multiplicativity in `ℤ[i]`;
* `RH.DLadder.Four.card_S_prime'`, `card_S_one` (`Vendor/Nov02/DLadderFour.lean`): the Hurwitz quaternions of an odd prime
  norm `p` number `24 (p + 1)`, by the reduction of the order to `M₂(𝔽_p)`; there are `24` units;
* `RH.DLadder.rE8_eq` (`Theorems/Thm_RH_DLadder_rE8_eq.lean`): the vectors of `E8` of norm `2n` number `240 σ₃(n)`, from
  `Θ_{E8} = E₄`.

**`ladder_hecke`**: at an odd prime `p`, in ranks `D = 2, 4, 8`, the elements of norm `p` number the elements of norm `1`
times `1 + χ(p) p^{D/2 − 1}`: `4 (1 + χ₄(p))`, `24 (1 + p)`, `240 (1 + p³)`. The factor is the eigenvalue of the Hecke
operator at `p` on the Eisenstein series of weight `D/2`, the weight of the rung's theta series.

Triviality: this is the three counts read at a prime, side by side. Nothing is proved here that the three files do not
prove; what is new is the one statement, with the units as the count at norm `1`.
-/

namespace RH.PictureJoins

/-- The Gaussian integers of norm `n`, counted in `ℤ`. -/
noncomputable def gaussCount (n : ℕ) : ℤ := (Nat.card {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)} : ℤ)

/-- `σ₃(p) = 1 + p³` at a prime. -/
theorem sigma_three_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 3 p = 1 + p ^ 3 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  simp

/-- The units of the three rungs: `4`, `24`, `240`. -/
theorem ladder_units :
    gaussCount 1 = 4 ∧ (RH.DLadder.Four.S 1).card = 24 ∧ RH.DLadder.rE8 1 = 240 := by
  refine ⟨?_, RH.DLadder.Four.card_S_one, ?_⟩
  · unfold gaussCount
    rw [RH.DLadder.Low.two_squares_count 1 one_pos]
    simp
  · rw [RH.DLadder.rE8_eq 1 le_rfl]
    simp

/-- **One Hecke eigenvalue up the ladder.** At an odd prime `p` the elements of norm `p` of the Gaussian integers, of the
Hurwitz quaternions and of `E8` number the units times `1 + χ₄(p)`, `1 + p`, `1 + p³`: the eigenvalue
`1 + χ(p) p^{D/2 − 1}` of the Hecke operator at `p` in weight `D/2`, at `D = 2, 4, 8`. -/
theorem ladder_hecke {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gaussCount p = gaussCount 1 * (1 + ZMod.χ₄ (p : ZMod 4)) ∧
      (RH.DLadder.Four.S p).card = (RH.DLadder.Four.S 1).card * (1 + p) ∧
      RH.DLadder.rE8 p = RH.DLadder.rE8 1 * (1 + p ^ 3) := by
  obtain ⟨h2, h4, h8⟩ := ladder_units
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    unfold gaussCount
    rw [RH.DLadder.Low.two_squares_count p hp.pos, hp.divisors, Finset.sum_pair hp.one_lt.ne]
    simp
  · rw [h4, RH.DLadder.Four.card_S_prime' hp hp2, add_comm]
  · rw [h8, RH.DLadder.rE8_eq p hp.one_le, sigma_three_prime hp]

end RH.PictureJoins

#print axioms RH.PictureJoins.ladder_units
#print axioms RH.PictureJoins.ladder_hecke
