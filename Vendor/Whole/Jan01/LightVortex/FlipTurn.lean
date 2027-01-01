import Vendor.Whole.Jan01.LightVortex.Twelve
import Vendor.Whole.Dec26.HalfTurns.HalfTurns

/-!
# The flip in the 143 is the electron's half turn: two passes bring back the phase and give the spinor the sign −1

Tom, 2027-01-01: "now join the flip to the electron's half turn".

**What the tree had**, used by name: the rule of the 143, that two passes through the twelve contacts bring a phase back, and that one pass turns over the part that closes with 13 (`twice_twelve_iff`, `two_hands`, `Twelve.lean`); the three half-turns of space, whose squares on a spinor are `−1` (`RH.HalfTurns.crossM`, `sheetM`, `dualM`, `sheetM_eq_boost`), which the racket's flip is (`RH.SpinningTop.flip_is_half_turn`); the Möbius loop (`Closes R (1/2)`, `mobius_two_turns`).

**1. A pass is an exchange.** Put a phase `z` and its twelvefold side by side, the pair `(z, z^12)` (`both`).
* **`pass_exchanges`**: for a phase of which 143 close, the twelvefold of the pair is the pair exchanged; and the tree's half-turn `crossM` carries the one to the other.

**2. An exchange is a half-turn, and its square is −1.**
* **`exchange_squares`**: whatever matrix `A` carries a pair of two different phases to the pair exchanged, `A² = −det A`. So a turn of space (`det A = 1`) has the square `−1`, always. A matrix with `det A = −1` has `+1`; it moves space as the turn `iA` does, so it is no mirror (`number_moves_nothing`, `TwoPasses.lean`).
* **`exchange_is_half_turn`**: such a turn is, in some frame, the turn of space by `180°`, `boost (iπ)`. So two passes are `360°`, and the spinor has the sign `−1`; four are `720°`, and it is back (`four_passes`).

**3. Who needs it.**
* **`sign_forced_iff`**: for a phase of which 143 close, every turn that makes the pass has the square `−1` exactly if the phase is open on the clock of 13, that is if 11 of it do not close. If 11 do, then not to turn at all will do.
* **`electron_forced`**: the electron's round of 428 cells is open there. Light's 429 is not.

**4. It is the Möbius loop, and Frobenius.** **`round_of_two_passes`**: on a loop where once round is two passes the waves are exactly those of the Möbius loop, `Closes R (1/2)`. **`scaled_flip`**: with the scale `√12` the square of a pass is `−12`, as that of a Frobenius of trace 0 at `p` is `−p` (`all_turned_iff`).

**What it teaches.** The half turn does not have to be put in beside the missing cell. A phase that a pass turns over can be brought back by two passes only if the thing that is turned gets the sign `−1`. So the electron needs `720°` because it misses, and light does not need it because it closes.

**What does not come out.** Put in here: the rule of two passes (`Twelve.lean`), the determinant one, and that the electron is the pair of a phase and its twelvefold; `TwoPasses.lean` gets all three from one relation, and `NodePass.lean` has the reason: a pass is the mirror in time. That its loop is two passes long is put in and stays so. A round of one colour, 143 cells, closes on the clock of 13, so this says nothing of the spin of a quark, which is a half as well. At a prime `p` in the place of 12 the exchange of `z` and `z^p` is what Frobenius does to the two characters of a supersingular curve (known, not proved here); 12 is not a prime, and no curve is given.

**Triviality check.** `exchange_squares` is that a two-by-two matrix without a diagonal squares to minus its determinant. The content is `sign_forced_iff`: that the sign is forced for the phases that miss, and for no others.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.HalfTurns

/-! ## 1. A pass is an exchange -/

/-- A phase and its twelvefold, side by side. -/
def both (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![z, z ^ 12]

/-- The matrix `A` makes the pass: it carries the pair to its twelvefold. -/
def MakesPass (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Prop := A * both z = both z ^ 12 * A

theorem both_pass {z : ℂ} (hz : z ^ 143 = 1) : both z ^ 12 = diagonal ![z ^ 12, z] := by
  have h : z ^ 144 = z := by rw [show 144 = 143 + 1 from rfl, pow_succ, hz, one_mul]
  rw [both, diagonal_pow]; congr 1; funext i
  fin_cases i
  · rfl
  · show (z ^ 12) ^ 12 = z
    rw [← pow_mul]; exact h

/-- **One pass exchanges the two**, and the tree's half-turn `w ↦ −1/w` makes it. -/
theorem pass_exchanges {z : ℂ} (hz : z ^ 143 = 1) : both z ^ 12 = diagonal ![z ^ 12, z] ∧ MakesPass crossM z ∧ crossM.det = 1 ∧ (RH.TwelveRound.contacts 2).card = 12 := by
  refine ⟨both_pass hz, ?_, by rw [det_fin_two]; simp [crossM], RH.TwelveRound.ringing_seven.1⟩
  rw [MakesPass, both_pass hz, both]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [crossM]

/-! ## 2. An exchange is a half-turn -/

/-- A matrix that exchanges two different numbers has no diagonal. -/
theorem exchange_shape {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hxy : x ≠ y) (h : A * diagonal ![x, y] = diagonal ![y, x] * A) : A 0 0 = 0 ∧ A 1 1 = 0 := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 1) 1
  rw [mul_diagonal, diagonal_mul] at a b
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b
  refine ⟨(mul_eq_zero.1 (?_ : (x - y) * A 0 0 = 0)).resolve_left (sub_ne_zero.2 hxy), (mul_eq_zero.1 (?_ : (x - y) * A 1 1 = 0)).resolve_left (sub_ne_zero.2 hxy)⟩
  · linear_combination a
  · linear_combination -b

/-- **The square of an exchange is minus its determinant**: `−1` for a turn, which has determinant one. -/
theorem exchange_squares {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hxy : x ≠ y) (h : A * diagonal ![x, y] = diagonal ![y, x] * A) : A * A = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a, b⟩ := exchange_shape hxy h
  have d : -A.det = A 0 1 * A 1 0 := by rw [det_fin_two, a, b]; ring
  rw [d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, mul_comm]

/-- **A turn that exchanges is the turn of space by 180°, in some frame.** -/
theorem exchange_is_half_turn {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hxy : x ≠ y) (h : A * diagonal ![x, y] = diagonal ![y, x] * A) (hA : A.det = 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ A * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) := by
  obtain ⟨a, b⟩ := exchange_shape hxy h
  have d : A 0 1 * A 1 0 = -1 := by rw [det_fin_two, a, b] at hA; linear_combination -hA
  have n : A 0 1 ≠ 0 := fun e => by rw [e, zero_mul] at d; norm_num at d
  refine ⟨!![A 0 1, A 0 1; Complex.I, -Complex.I], ?_, ?_⟩
  · rw [det_fin_two_of]
    have : A 0 1 * -Complex.I - A 0 1 * Complex.I = -(2 * A 0 1 * Complex.I) := by ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero n) Complex.I_ne_zero)
  · rw [← sheetM_eq_boost]
    have i2 := Complex.I_mul_I
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sheetM, Matrix.mul_apply, Fin.sum_univ_two, a, b]
    · linear_combination d
    · linear_combination d

/-- **Two passes give the sign `−1`, and four bring the spinor back.** -/
theorem four_passes {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hxy : x ≠ y) (h : A * diagonal ![x, y] = diagonal ![y, x] * A) (hA : A.det = 1) : A ^ 2 = -1 ∧ A ^ 4 = 1 := by
  have e : A ^ 2 = -1 := by rw [sq, exchange_squares hxy h, hA, neg_smul, one_smul]
  exact ⟨e, by rw [show 4 = 2 * 2 from rfl, pow_mul, e, sq, neg_mul_neg, one_mul]⟩

/-! ## 3. Who needs it -/

/-- **The sign is forced exactly for a phase that one pass does not keep.** -/
theorem sign_forced_iff {z : ℂ} (hz : z ^ 143 = 1) : (∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → MakesPass A z → A * A = -1) ↔ z ^ 11 ≠ 1 := by
  have z0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  constructor
  · intro h h11
    have e : z ^ 12 = z := (same_hand_iff z0).2 h11
    have k := h 1 det_one (by rw [MakesPass, both_pass hz, both, e, one_mul, mul_one])
    have := congrFun (congrFun k 0) 0
    norm_num at this
  · intro h A hA hp
    rw [MakesPass, both_pass hz, both] at hp
    have := exchange_squares (fun e => h ((same_hand_iff z0).1 e.symm)) hp
    rw [this, hA, neg_smul, one_smul]

/-- The phase of a round of `N` cells, `1/143` of a turn for each. -/
def roundTurn (N : ℤ) : ℂ := Complex.exp ((roundPhase N : ℝ) * Complex.I)

theorem roundTurn_pow (N : ℤ) (n : ℕ) : roundTurn N ^ n = 1 ↔ (143 : ℤ) ∣ N * n := by
  rw [roundTurn, ← Complex.exp_nat_mul, show (n : ℂ) * ((roundPhase N : ℝ) * Complex.I) = ((2 * Real.pi * (N * n / 143) : ℝ) : ℂ) * Complex.I by rw [roundPhase]; push_cast; ring, turns_closed]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by have : (N : ℝ) * n = 143 * j := by linarith
                 exact_mod_cast this⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by have : (N : ℝ) * n = 143 * j := by exact_mod_cast hj
                 rw [this]; ring⟩

/-- **The electron's round forces the sign, and light's does not.** -/
theorem electron_forced : (∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → MakesPass A (roundTurn 428) → A * A = -1 ∧ A ^ 4 = 1) ∧ MakesPass 1 (roundTurn 429) ∧ roundTurn 429 = 1 := by
  have h143 : roundTurn 428 ^ 143 = 1 := (roundTurn_pow _ _).2 (by norm_num)
  have h11 : roundTurn 428 ^ 11 ≠ 1 := fun h => by have := (roundTurn_pow _ _).1 h; omega
  have l : roundTurn 429 = 1 := by have := (roundTurn_pow 429 1).2 (by norm_num); rwa [pow_one] at this
  refine ⟨fun A hA hp => ?_, ?_, l⟩
  · have e := (sign_forced_iff h143).2 h11 A hA hp
    exact ⟨e, by rw [show 4 = 2 * 2 from rfl, pow_mul, sq A, e, sq, neg_mul_neg, one_mul]⟩
  · rw [l, MakesPass, both_pass (one_pow _), both, one_mul, mul_one, one_pow]

/-! ## 4. The Möbius loop, and Frobenius -/

/-- **A round of two passes is a Möbius loop**: the waves that one round carries as two passes do are those with half a twist. -/
theorem round_of_two_passes {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = -1) (R k : ℝ) : Closes R (1 / 2) k ↔ ∀ s (v : Fin 2 → ℂ), loopWave k (s + 2 * Real.pi * R) • v = (A * A) *ᵥ (loopWave k s • v) := by
  have e : Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I) = -1 := by
    rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [hA]
  constructor
  · intro h s v
    rw [h s, e, neg_mulVec, one_mulVec, neg_one_mul, neg_smul]
  · intro h s
    have := congrFun (h s ![1, 0]) 0
    rw [neg_mulVec, one_mulVec] at this
    rw [e, neg_one_mul]
    simpa using this

/-- **With its scale the square of a pass is `−12`**, as that of a Frobenius of trace zero at `p` is `−p`. -/
theorem scaled_flip {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = -1) : (((√(12 : ℝ) : ℝ) : ℂ) • A) * (((√(12 : ℝ) : ℝ) : ℂ) • A) = (-12 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have s : ((√(12 : ℝ) : ℝ) : ℂ) * ((√(12 : ℝ) : ℝ) : ℂ) = 12 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [smul_mul_smul_comm, s, hA, smul_neg, neg_smul]

end RH.LightVortex

end

#print axioms RH.LightVortex.both_pass
#print axioms RH.LightVortex.pass_exchanges
#print axioms RH.LightVortex.exchange_shape
#print axioms RH.LightVortex.exchange_squares
#print axioms RH.LightVortex.exchange_is_half_turn
#print axioms RH.LightVortex.four_passes
#print axioms RH.LightVortex.sign_forced_iff
#print axioms RH.LightVortex.roundTurn_pow
#print axioms RH.LightVortex.electron_forced
#print axioms RH.LightVortex.round_of_two_passes
#print axioms RH.LightVortex.scaled_flip
