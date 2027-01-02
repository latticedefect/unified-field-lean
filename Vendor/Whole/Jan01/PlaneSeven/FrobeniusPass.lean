import Vendor.Whole.Jan01.PlaneSeven.ResidueFrobenius
import Vendor.Whole.Jan01.LightVortex.FlipTurn

/-!
# The Frobenius at 167 makes the electron's pass

Tom, 2027-01-01: "Prove the join", after the question what the electron is. The join asked for: that the Frobenius at 167 makes the pass in the sense of
`RH.LightVortex.FlipTurn`, where a pass exchanges the two components `(z, z¹²)` of the electron's phase, and any turn that makes it squares to `−1`.

**Used by name.** `RH.LightVortex.MakesPass`, `pass_exchanges` (the tree's half-turn `crossM`, `w ↦ −1/w`, makes the pass for every phase of which 143 close),
`four_passes`, `exchange_is_half_turn`, `electron_forced`; `RH.HalfTurns.crossM`, `sheetM`, `dualM`, `quaternion_relations`; `RH.PlaneSeven.qmat`, `qmat_mul`,
`frobenius_reverses_loop`, `lamBar_conj`, `residue_frobenius`, `loop_frobenius`, `frobenius_is_pi`.

**Proved here.**
* `loop_diag`: in the 2×2 picture the loop is `diag(λ₊, λ₋)`, `λ± = (1 ± √−7)/2`, its two characters, and its reverse is `diag(λ₋, λ₊)`; `lp_ne_lm`: they differ.
* **`frobenius_is_crossM`**: the Frobenius at 167, normalised, `π/√167`, is `−crossM = [[0, 1], [−1, 0]]`: the tree's half-turn of the sky, up to sign.
  **`sqrt_neg_seven_is_sheetM`**: `√−7/√7 = sheetM`, and `sheet_frobenius`: their product is `dualM`. So the algebra `(−7, −167)` of cell 12, normalised, is the tree's three half-turns.
* **`frobenius_exchanges`**: `π/√167` exchanges the loop's two characters, `F · diag(λ₊, λ₋) = diag(λ₋, λ₊) · F`, determinant 1. So by `FlipTurn`: `F² = −1`, `F⁴ = 1`, and `F`
  is, in some frame, the turn by `180°` (`frobenius_half_turn`).
* **`frobenius_makes_the_pass`**: for every phase `z` with `z¹⁴³ = 1`, `F` makes the pass `(z, z¹²) ↦ (z¹², z)`. In particular it makes the electron's
  (`roundTurn 428`), and there its square `−1` is forced (`electron_forced`).
* **`the_pass_is_frobenius`**: the statements together, with the residue field: on `O/πO = 𝔽_{167²}` the same `π` is `z ↦ z¹⁶⁷`, and it sends `λ` to `λ̄ = λ¹⁶⁷`.

**What it teaches.** One matrix does both jobs. The half-turn that makes the electron's pass, whose square gives its spinor the sign `−1`, is the Frobenius of the `−7` curve at
167, divided by `√167`. What the pass exchanges for the electron, a phase and its twelvefold, the Frobenius exchanges for the loop, its two characters `λ, λ̄`; and on the residue
field of the shtuka's ideal that exchange is the 167th power.

**What does not come out.** The pass takes a phase to its twelvefold, the Frobenius to its 167th power: 12 is not 167, and nothing here makes the 12 a Frobenius. What is joined is
the matrix that makes the exchange, not the exponent. The electron's 428 cells are put in, as in `FlipTurn`.

**Triviality check.** `frobenius_is_crossM` is that `π = −j` in the algebra, so its matrix is antidiagonal. The content is the join: the tree's `crossM`, built from the sky's
half-turns and used for the electron, is the normalised Frobenius of the curve at 167, acting on the loop's characters as the pass acts on the electron's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Matrix QuaternionAlgebra RH.LevelTheta WeierstrassCurve
open scoped Quaternion

/-- `λ₊ = (1 + √−7)/2`, the first character of the loop. -/
def lp : ℂ := qmat (emb lamv) 0 0

/-- `λ₋ = (1 − √−7)/2`, the second. -/
def lm : ℂ := qmat (emb lamv) 1 1

theorem s7_pos : 0 < √(7 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem s167_pos : 0 < √(167 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem lp_ne_lm : lp ≠ lm := by
  intro h
  have := congrArg Complex.im h
  simp [lp, lm, qmat, YMCentre.StrongCoupling.quatMat, emb, lamv] at this
  linarith [s7_pos]

/-- **The loop is diagonal**: `diag(λ₊, λ₋)`, and its reverse `diag(λ₋, λ₊)`. -/
theorem loop_diag : qmat (emb lamv) = diagonal ![lp, lm] ∧ qmat (emb lamBar) = diagonal ![lm, lp] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lp, lm, qmat, YMCentre.StrongCoupling.quatMat, emb, lamv, lamBar] <;> ring

/-- The Frobenius at 167, normalised: `π/√167`. -/
def frobMat : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √(167 : ℝ) : ℝ) : ℂ) • qmat (emb piv)

/-- **The normalised Frobenius is the tree's half-turn** `−crossM`. -/
theorem frobenius_is_crossM : frobMat = -RH.HalfTurns.crossM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [frobMat, qmat, YMCentre.StrongCoupling.quatMat, emb, piv, RH.HalfTurns.crossM]
  all_goals (try field_simp)
  all_goals (try rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 167)])
  all_goals norm_num

/-- **`√−7/√7` is `sheetM`.** -/
theorem sqrt_neg_seven_is_sheetM : ((1 / √(7 : ℝ) : ℝ) : ℂ) • qmat (2 * emb lamv - 1) = RH.HalfTurns.sheetM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat, emb, lamv, RH.HalfTurns.sheetM]
  all_goals (try field_simp)
  all_goals (try rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])
  all_goals norm_num

/-- **Their product is `dualM`**: the algebra of cell 12, normalised, is the tree's three half-turns. -/
theorem sheet_frobenius : RH.HalfTurns.sheetM * frobMat = RH.HalfTurns.dualM := by
  rw [frobenius_is_crossM, mul_neg, RH.HalfTurns.quaternion_relations.2.2.2.2, neg_neg]

/-- **The Frobenius exchanges the loop's two characters**, with determinant 1. -/
theorem frobenius_exchanges : frobMat * diagonal ![lp, lm] = diagonal ![lm, lp] * frobMat ∧ frobMat.det = 1 := by
  refine ⟨?_, by rw [frobenius_is_crossM, Matrix.det_fin_two]; simp [RH.HalfTurns.crossM]⟩
  have h := congrArg qmat frobenius_reverses_loop.1
  rw [← lamBar_conj.1, qmat_mul (by norm_num) (by norm_num), qmat_mul (by norm_num) (by norm_num), loop_diag.1, loop_diag.2] at h
  rw [frobMat, smul_mul_assoc, h, mul_smul_comm]

/-- **So it is a half-turn**: `F² = −1`, `F⁴ = 1`, and in some frame `F` is the turn by `180°`. -/
theorem frobenius_half_turn : frobMat ^ 2 = -1 ∧ frobMat ^ 4 = 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ frobMat * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) :=
  ⟨(RH.LightVortex.four_passes lp_ne_lm frobenius_exchanges.1 frobenius_exchanges.2).1,
    (RH.LightVortex.four_passes lp_ne_lm frobenius_exchanges.1 frobenius_exchanges.2).2,
    RH.LightVortex.exchange_is_half_turn lp_ne_lm frobenius_exchanges.1 frobenius_exchanges.2⟩

/-- **The Frobenius at 167 makes the pass** for every phase of which 143 close, the electron's among them. -/
theorem frobenius_makes_the_pass {z : ℂ} (hz : z ^ 143 = 1) : RH.LightVortex.MakesPass frobMat z := by
  have h := (RH.LightVortex.pass_exchanges hz).2.1
  rw [RH.LightVortex.MakesPass] at h ⊢
  rw [frobenius_is_crossM, neg_mul, mul_neg, h]

/-- **The pass is the Frobenius.** The normalised Frobenius of the `−7` curve at 167 is the tree's half-turn `−crossM`; it exchanges the loop's two characters, as the pass
exchanges the electron's two components; it makes the electron's pass, where its square `−1` is forced; and on the residue field of the shtuka's ideal the same `π` is `z ↦ z¹⁶⁷`,
sending the loop to its reverse. -/
theorem the_pass_is_frobenius :
    frobMat = -RH.HalfTurns.crossM ∧
    (frobMat * diagonal ![lp, lm] = diagonal ![lm, lp] * frobMat ∧ lp ≠ lm ∧ frobMat.det = 1) ∧
    (frobMat ^ 2 = -1 ∧ frobMat ^ 4 = 1) ∧
    RH.LightVortex.MakesPass frobMat (RH.LightVortex.roundTurn 428) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → RH.LightVortex.MakesPass A (RH.LightVortex.roundTurn 428) → A * A = -1) ∧
    (conjv lamv = lamBar ∧ rho lamBar = rho lamv ^ 167 ∧ rr ^ 167 = 1 - rr) ∧
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167]
      (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167]), Function.Injective θ →
      Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) →
      θ ⟨frob7, frob7_mem⟩ = emb piv ∨ θ ⟨frob7, frob7_mem⟩ = -emb piv) := by
  have h428 : RH.LightVortex.roundTurn 428 ^ 143 = 1 := (RH.LightVortex.roundTurn_pow _ _).2 (by norm_num)
  refine ⟨frobenius_is_crossM, ⟨frobenius_exchanges.1, lp_ne_lm, frobenius_exchanges.2⟩,
    ⟨frobenius_half_turn.1, frobenius_half_turn.2.1⟩, frobenius_makes_the_pass h428,
    fun A hA hp => (RH.LightVortex.electron_forced.1 A hA hp).1, ?_, fun _ _ _ _ _ θ hθ hr => frobenius_is_pi θ hθ hr⟩
  refine ⟨loop_frobenius.1, ?_, loop_frobenius.2.2⟩
  rw [loop_frobenius.2.1, rho_loop]

end RH.PlaneSeven
