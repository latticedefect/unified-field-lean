import Vendor.Whole.Dec30.ShannonGravity.Travel
import Vendor.Whole.Dec26.HalfTurns.HalfTurns
import Vendor.Whole.Dec25.ToricCode.WalshDual
import Vendor.Whole.Dec29.ThroatLattice.CodeWalsh

/-!
# The flip is the spin of a qubit, and a code is what the flip leaves alone

Tom, 2026-12-31: "the flip is the j", "h/2=j", "its a quibit", "that's what the codes are likely", "everything is really small here and quantized but that it".

Units with `ħ = 1`, so `h = 2π`.

* **A qubit.** `J = ½ (0, −i; i, 0)` is a spin: `J² = ¼` (`J_sq`), so it has the two values `½` and `−½` and no other (**`two_values`**).
* **`flip_is_J`**: the flip `z ↦ −1/z`, the matrix `(0, −1; 1, 0)`, is `−i · 2J`. It is the spin itself, in units of its value, but for the phase `−i`. On a cell that is even or odd the flip is the Hadamard gate (`cell_flip`, the tree's hole over `√2`), and that is `2J'` for the spin `J'` about another axis, with no phase
  (**`cell_flip_is_J`**).
* **`every_matrix`** (Tom: "at the matrixs spin and flip"): every `2 × 2` matrix of determinant one but the twists is a part that stays and a part that is a flip, `U = c + s · (−i · 2J)`, `c² + s² = 1`: a turn when `s` is real, a boost when it is imaginary.
* **`turn_generated`**, `turn_flip`: `J` turns the qubit, `turn θ = e^{−iθJ}`, and the flip is its half turn (the tree has it as a half turn of space about an axis, `RH.HalfTurns`).
* **`round_is_half_h`**: once round, `2π`, a qubit of spin `½` has gone through the action `2π J = h/2`, and `h/2` is the least action that changes a sign (`flip_is_half_h`): **`turn_round`**, `turn 2π = −1`, and twice round is `1`. This is `h/2 = 2πJ`.
* **`closed_hole_of_a_flip`**: the closed hole of spin `J = ½` has a quarter of its area equal to `2πJ = h/2`: one flip.
* **A code.** On `n` cells the flip is the tree's `walshOn`, the tensor power of one hole. **`code_rests_iff`**: the state of a linear code, all its words alike, is kept by the flip but for a factor exactly when the code is its own dual. `e8_rests`: so the sixteen words of `E₈`'s code are such a state. In the law of the flip what is
  at rest is what the flip leaves in place; on qubits these are the codes that are their own duals.

**Used by name.** `crossM`, `walshOn_indicator`, `perp`, `flip_is_half_h`, `rowCode_eq_ker`, `area`, `angMom`.

**Triviality check.** `flip_is_J` is one line: a half turn of a spin `½` is `−2iJ`. That a half turn of a spin `½` squares to `−1` was in the tree. `code_rests_iff` is `walshOn_indicator` read both ways. New are the two statements themselves: that the flip and the spin are one matrix, and that self-dual codes are the flip's rest states.

**Where it is written.** `scripts/explainer/STORYBOARD_3B1B.md`. IV.1: every motion is a zoom and a turn, one complex number `η + iθ` (`RH.PenroseSky` `boost_sky`, `boost_event`, `sky_moebius`), which is `every_matrix`. V.5: "the code is what the flip can't see", for the tetracode and the Golay code by their weights (`tetracode_flip`,
`crystals_are_E8`), which `code_rests_iff` says for binary codes as states.

What is not here: that the cells of the ring of shapes are such qubits; states of the cells that are not a code and that the flip keeps too.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.FlipIsJ

open Matrix
open RH.FrobeniusAxes (planckH flip_is_half_h)
open RH.ToricCode (walshOn perp walshOn_indicator mem_perp)
open RH.FabricEntropy (area angMom)

/-! ## 1. The spin of a qubit -/

/-- **The spin** about the axis of the flip, `ħ = 1`. -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]

theorem J_sq : J * J = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring

/-- **It has two values**: a qubit. -/
theorem two_values : (∀ (m : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → J *ᵥ v = m • v → m = 1 / 2 ∨ m = -(1 / 2)) ∧ J *ᵥ ![1, Complex.I] = (1 / 2 : ℂ) • ![1, Complex.I] ∧ J *ᵥ ![1, -Complex.I] = (-(1 / 2) : ℂ) • ![1, -Complex.I] := by
  refine ⟨fun m v hv h => ?_, ?_, ?_⟩
  · have h1 : J *ᵥ (J *ᵥ v) = (m * m) • v := by rw [h, Matrix.mulVec_smul, h, smul_smul]
    rw [Matrix.mulVec_mulVec, J_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (m - 1 / 2) * (m + 1 / 2) = 0 := by
      have h4 := mul_right_cancel₀ hi h2
      linear_combination -h4
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.1 h4)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h4)
  · ext i
    fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;> simp <;> norm_num
  · ext i
    fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;> simp <;> norm_num

/-- **The flip is the spin**, in units of its value, but for the phase `−i`. -/
theorem flip_is_J : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = -Complex.I • ((2 : ℂ) • J) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J] <;> ring_nf <;> simp

/-- The flip on a cell that is even or odd: the Hadamard gate, the tree's hole over `√2`. -/
def cellFlip : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => ((√2 : ℝ) : ℂ)⁻¹ * RH.OpenAIERH.Tensor.hole ℂ (a, b)

/-- The spin about its axis. -/
def J' : Matrix (Fin 2) (Fin 2) ℂ := (((√2 : ℝ) : ℂ)⁻¹ / 2) • !![1, 1; 1, -1]

/-- **On a cell the flip is `2J'`**, for a spin with the same two values. -/
theorem cell_flip_is_J : cellFlip = (2 : ℂ) • J' ∧ J' * J' = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cellFlip, J', RH.OpenAIERH.Tensor.hole] <;> ring
  · rw [J', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 1; 1, -1] = (2 : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [h, smul_smul]
    congr 1
    linear_combination (1 / 2) * hs

/-- **Every matrix spins and flips**: a `2 × 2` matrix of determinant one, with half its trace `c ≠ ±1`, is `c` times the one plus `s` times a flip `−i · 2J`, for a spin `J` with the same two values, `s² = 1 − c²`. For `c = cos (θ/2)`, `s` real, it is a turn by `θ`; for `c = cosh`, `s` imaginary, a boost. What is left out,
`c = ±1`, is the one, its negative and the twists. -/
theorem every_matrix (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det = 1) (h : (U.trace / 2) ^ 2 ≠ 1) :
    ∃ (s : ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ), s ^ 2 = 1 - (U.trace / 2) ^ 2 ∧ s ≠ 0 ∧ K * K = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ U = (U.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • (-Complex.I • ((2 : ℂ) • K)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 - (U.trace / 2) ^ 2 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have h0 : s ≠ 0 := by
    rintro rfl
    exact h (by linear_combination hs)
  have hC : (U - (U.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (U - (U.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (-(s ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hs]
    rw [Matrix.det_fin_two] at hU
    rw [Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -hU | ring1
  refine ⟨s, (Complex.I / (2 * s)) • (U - (U.trace / 2) • 1), hs, h0, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hC, smul_smul]
    congr 1
    field_simp
    linear_combination (-4) * Complex.I_sq
  · rw [smul_smul, smul_smul, smul_smul]
    have e : s * (-Complex.I * 2 * (Complex.I / (2 * s))) = 1 := by field_simp; linear_combination (-1) * Complex.I_sq
    have e' : s * -Complex.I * 2 * (Complex.I / (2 * s)) = 1 := by rw [← e]; ring
    first
      | rw [e, one_smul]; abel
      | rw [e', one_smul]; abel

/-! ## 2. The turn -/

/-- The turn of the qubit by the angle `θ`. -/
def turn (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ); (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- **The spin makes the turn**: `turn 0 = 1` and `turn' = −iJ turn`, so `turn θ = e^{−iθJ}`. -/
theorem turn_generated : turn 0 = 1 ∧ ∀ (θ : ℝ) (i j : Fin 2), HasDerivAt (fun θ => turn θ i j) ((-Complex.I • (J * turn θ)) i j) θ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turn]
  · intro θ i j
    have h : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have hc : HasDerivAt (fun θ : ℝ => ((Real.cos (θ / 2) : ℝ) : ℂ)) ((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ) θ := h.cos.ofReal_comp
    have hs : HasDerivAt (fun θ : ℝ => ((Real.sin (θ / 2) : ℝ) : ℂ)) ((Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ) θ := h.sin.ofReal_comp
    have hI := Complex.I_mul_I
    fin_cases i <;> fin_cases j
    · refine hc.congr_deriv ?_
      simp only [J, turn, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      linear_combination ((Complex.sin (θ / 2)) / 2) * hI
    · refine hs.neg.congr_deriv ?_
      simp only [J, turn, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      linear_combination ((Complex.cos (θ / 2)) / 2) * hI
    · refine hs.congr_deriv ?_
      simp only [J, turn, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      linear_combination ((Complex.cos (θ / 2)) / 2) * hI
    · refine hc.congr_deriv ?_
      simp only [J, turn, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      linear_combination (-(Complex.sin (θ / 2)) / 2) * hI

/-- **The flip is the half turn.** -/
theorem turn_flip : turn Real.pi = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn]

/-- **Once round changes the sign, twice round brings it back.** -/
theorem turn_round : turn (2 * Real.pi) = -1 ∧ turn (4 * Real.pi) = 1 := by
  have h1 : 2 * Real.pi / 2 = Real.pi := by ring
  have h2 : 4 * Real.pi / 2 = 2 * Real.pi := by ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, h1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, h2]

/-- **`h/2 = 2πJ`**: a qubit of spin `½` that goes once round has gone through the action `h/2`, and that is the least action that changes a sign. -/
theorem round_is_half_h : 2 * Real.pi * (1 / 2) = planckH / 2 ∧ IsLeast {S : ℝ | 0 < S ∧ Complex.exp (S * Complex.I) = -1} (2 * Real.pi * (1 / 2)) := by
  have h : 2 * Real.pi * (1 / 2) = planckH / 2 := by unfold planckH; ring
  exact ⟨h, by rw [h]; exact flip_is_half_h⟩

/-- **The closed hole of spin `½` is one flip**: a quarter of its area is `2πJ = h/2`. -/
theorem closed_hole_of_a_flip {a : ℝ} (hJ : angMom a a = 1 / 2) : area a a / 4 = 2 * Real.pi * angMom a a ∧ area a a / 4 = planckH / 2 := by
  have hr : RH.KerrComplexTime.rp a a = a := by unfold RH.KerrComplexTime.rp RH.KerrComplexTime.D; simp
  have h1 : area a a / 4 = 2 * Real.pi * angMom a a := by unfold area angMom; rw [hr]; ring
  exact ⟨h1, by rw [h1, hJ, round_is_half_h.1]⟩

/-! ## 3. Codes -/

section code
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The state of a code: all its words alike. -/
def codeState (C : Submodule (ZMod 2) (ι → ZMod 2)) [DecidablePred (· ∈ C)] : (ι → ZMod 2) → ℝ := fun x => if x ∈ C then 1 else 0

/-- **The flip keeps a code's state, but for a factor, exactly when the code is its own dual.** -/
theorem code_rests_iff (C : Submodule (ZMod 2) (ι → ZMod 2)) [DecidablePred (· ∈ C)] [DecidablePred (· ∈ perp C)] :
    (∃ c : ℝ, c ≠ 0 ∧ walshOn ℝ (codeState C) = c • codeState C) ↔ perp C = C := by
  have hc : (Nat.card C : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hw : ∀ y, walshOn ℝ (codeState C) y = if y ∈ perp C then (Nat.card C : ℝ) else 0 := fun y => by
    have h := walshOn_indicator ℝ two_ne_zero C y
    unfold codeState
    convert h using 1
    · refine congrArg (fun T => walshOn ℝ T y) (funext fun x => ?_)
      split_ifs <;> rfl
    · split_ifs <;> rfl
  constructor
  · rintro ⟨c, h0, h⟩
    ext y
    have h1 := congrFun h y
    rw [hw, Pi.smul_apply, smul_eq_mul, codeState] at h1
    by_cases a : y ∈ perp C <;> by_cases b : y ∈ C
    · simp [a, b]
    · simp only [a, b, if_true, if_false, mul_zero] at h1; exact absurd h1 hc
    · simp only [a, b, if_true, if_false, mul_one] at h1; exact absurd h1.symm h0
    · simp [a, b]
  · intro h
    refine ⟨Nat.card C, hc, funext fun y => ?_⟩
    rw [hw, Pi.smul_apply, smul_eq_mul, codeState]
    have : y ∈ perp C ↔ y ∈ C := by rw [h]
    by_cases b : y ∈ C <;> simp [this, b]

end code

/-- `E₈`'s code is its own dual. -/
theorem e8_perp : perp (RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen) = RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen := by
  have hs : RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen = Submodule.span (ZMod 2) (Set.range RH.CodeLadder.hamGen) := _root_.range_vecMulLinear _
  ext u
  conv_lhs => rw [hs]
  rw [← RH.ThroatLattice.mulVec_eq_zero_iff_mem_perp, RH.CodeLadder.rowCode_eq_ker RH.CodeLadder.hamGen RH.CodeLadder.hamR RH.CodeLadder.ham_orth RH.CodeLadder.ham_R (by norm_num)]
  simp

/-- **The sixteen words of `E₈`'s code are a state the flip keeps.** -/
theorem e8_rests [DecidablePred (· ∈ RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen)] [DecidablePred (· ∈ perp (RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen))] :
    ∃ c : ℝ, c ≠ 0 ∧ walshOn ℝ (codeState (RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen)) = c • codeState (RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen) :=
  (code_rests_iff _).2 e8_perp

end RH.FlipIsJ

end
