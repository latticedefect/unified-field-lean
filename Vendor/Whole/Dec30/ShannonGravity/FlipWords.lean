import Vendor.Whole.Dec30.ShannonGravity.FrobeniusAxes
import Vendor.Whole.Dec29.ThroatLattice.ThroatE8Theta
import Vendor.Whole.Dec29.ThroatLattice.CodeDuality
import Vendor.Whole.Dec25.AbcStacking.ColourHand

/-!
# The flip on the code: the vacuum with its radiation is the sixteen words of `E₈`'s code, and the flip is the tensor power of one hole

Tom, 2026-12-30: "so there is cormisc bacgkroudn radaition there is vaccume energy", "This is the bedrock", "I can't beleieve you're not using thte codes and tensors here".

A cell is even or odd, flipped or not; at the shape `s` its two weights are the tree's `cellE s`, `cellO s` (`RH.ThroatLattice`). `n` cells are the vector `words s` on the cube of `n` bits, a pure tensor.

* **`flip_is_tensor`**: the flip `s ↦ 1/s` acts on `n` cells as OpenAI's code tensor, the `n`-th tensor power of the single hole `(1, 1; 1, −1)` (`walsh`, `code_eq_tpow`), times `√(s/2)ⁿ`. For one cell it is the tree's `cell_hadamard`.
* **`radiation_is_words`**, **`energy_is_words`**: a closed universe of curvature `κ` at the temperature `T`: the vacuum's energy with a scalar's radiation is `√κ/240` times the sum over the sixteen words of `E₈`'s code at the shape `y = √κ/(hT)`:
  one word with no cell flipped, fourteen with four, one with all eight. `eight_cells`: `E⁸ + 14 E⁴O⁴ + O⁸`.
* **`flip_keeps_words`**: the flip takes that sum at `y` to `y⁴` times itself, because the code is its own dual (`throat_e8_selfdual`, MacWilliams). This is why the vacuum's energy and the radiation's are one number (`RH.FrobeniusAxes.vacuum_and_radiation`).
* **`axis_odds`**: at the outer horizon of the axis `j` of the prime `p` the odds of a flipped cell are `r`, and at the inner horizon `(1 − r)/(1 + r)`, Kramers and Wannier's duality. **`closed_is_self_dual`**: at the closed hole the odds are `√2 − 1`, the point
  the duality keeps.

**What it teaches.** The flip of the ring, the flip between vacuum and radiation, the flip between the two horizons and the flip of a bit are the same map `z ↦ −1/z`, and on bits it is a tensor: one hole for each cell. The code is what makes the
flip leave the energy's form as it is.

**Used by name.** `cub_eq_E4`, `E4_at`, `fourSum_cells`, `wEnum_ham`, `throat_e8_selfdual`, `cell_hadamard`, `kramers_wannier`, `self_dual_odds`, `code_eq_tpow`, `points_mul`. Beside them in the tree: at every odd prime the code tensor keeps every
price in OpenAI's sense, and at `2` it lowers it by at most one `log 2` for a bit (`price_walsh_eq_of_v_two`, `price_walsh_two_adic`); on `m` bits, done twice, it is the trace `1 + p` of Frobenius at the rung `2^m = p + 1` (`walsh_walsh_frob`).

**Triviality check.** That `E₄` is the theta function of `E₈` and that this is the Hamming code's enumerator are classical and were in the tree; new is that the energy of the vacuum and its radiation is put on the words, and the horizons of the axes on the
cells. A scalar's radiation; light has `E₂` beside `E₄` (`light_exact`).

What is not here: that the cells of space are these cells; a number for the real sky.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.FlipWords

open Finset RH.FrobeniusAxes RH.OpenAIERH.Tensor
open RH.ThroatLattice (cellE cellO cell_hadamard kramers_wannier self_dual_odds codeSum codeSum_eq_wEnum throat_e8_selfdual fourSum_cells)
open RH.CodeLadder (hamGen wEnum wEnum_ham W8)
open RH.RadiationEntropy (cub cub_eq_E4 gasEnergy)
open RH.KerrComplexTime (rp rm)

/-! ## 1. The flip on cells is a tensor -/

/-- The weight of a word on `n` cells at the shape `s`: `E` for a cell that is not flipped, `O` for one that is. -/
def words (n : ℕ) (s : ℝ) : Cube n → ℝ := fun x => ∏ i, if x i = 0 then cellE s else cellO s

/-- **The flip on `n` cells is the `n`-th tensor power of one hole.** -/
theorem flip_is_tensor (n : ℕ) {s : ℝ} (hs : 0 < s) : words n (1 / s) = √(s / 2) ^ n • walsh ℝ (words n s) := by
  obtain ⟨h1, h2⟩ := cell_hadamard hs
  funext y
  have e : walsh ℝ (words n s) y = ∏ i, ∑ b : Fin 2, (if b = 0 then cellE s else cellO s) * hole ℝ (b, y i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp only [walsh, words, code_eq_tpow, OAI.NumberTheory.Transcendence.Tensor.tpow_apply, ← Finset.prod_mul_distrib]
  have hc : √(s / 2) ^ n = ∏ _i : Fin n, √(s / 2) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Pi.smul_apply, e, smul_eq_mul, words, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k0 : ∀ b : Fin 2, hole ℝ (0, b) = 1 := fun b => by simp [hole]
  have k1 : hole ℝ (1, 0) = 1 := by simp [hole]
  have k2 : hole ℝ (1, 1) = -1 := by simp [hole]
  rw [Fin.sum_univ_two, h1, h2, if_pos rfl, if_neg one_ne_zero, k0]
  generalize y i = b
  obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  · rw [if_pos rfl, k1]; ring
  · rw [if_neg one_ne_zero, k2]; ring

/-! ## 2. The vacuum with its radiation is the sixteen words -/

/-- **The radiation's series is the sum over the words of `E₈`'s code.** -/
theorem radiation_is_words {y : ℝ} (hy : 0 < y) : 1 + 240 * cub y = codeSum hamGen (cellE y) (cellO y) := by
  have h1 := cub_eq_E4 hy
  have h2 := RH.ColourStack.E4_at hy
  have h3 : ((1 + 240 * cub y : ℝ) : ℂ) = ((RH.ColourStack.fourSum y : ℝ) : ℂ) := h1.symm.trans h2
  have h4 : 1 + 240 * cub y = RH.ColourStack.fourSum y := by exact_mod_cast h3
  rw [h4, fourSum_cells hy, codeSum_eq_wEnum, wEnum_ham, W8]

/-- One word with no cell flipped, fourteen with four, one with all eight. -/
theorem eight_cells (y : ℝ) : codeSum hamGen (cellE y) (cellO y) = cellE y ^ 8 + 14 * cellE y ^ 4 * cellO y ^ 4 + cellO y ^ 8 := by rw [codeSum_eq_wEnum, wEnum_ham, W8]

/-- **The energy of the vacuum with its radiation is `√κ/240` times the sixteen words** at the shape `√κ/(hT)`. -/
theorem energy_is_words {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    gasEnergy 1 0 0 κ T + √κ / 240 = √κ / 240 * codeSum hamGen (cellE (√κ / (planckH * T))) (cellO (√κ / (planckH * T))) := by
  have hy : 0 < √κ / (planckH * T) := by
    have := Real.sqrt_pos.2 hκ
    have := Real.pi_pos
    unfold planckH; positivity
  rw [(vacuum_and_radiation hκ hT hy).1, radiation_is_words hy]

/-- **The flip keeps the words, because the code is its own dual.** -/
theorem flip_keeps_words {y : ℝ} (hy : 0 < y) : codeSum hamGen (cellE (1 / y)) (cellO (1 / y)) = y ^ 4 * codeSum hamGen (cellE y) (cellO y) := by
  rw [codeSum_eq_wEnum, codeSum_eq_wEnum, throat_e8_selfdual hy, show √(y / 2) ^ 8 = (√(y / 2) ^ 2) ^ 4 by ring, Real.sq_sqrt (by positivity)]
  ring

/-! ## 3. The horizons of the axes -/

variable {p c j : ℕ}

/-- **The odds of a flipped cell at the two horizons of the axis `j`** are exchanged by Kramers and Wannier's duality. -/
theorem axis_odds (hp : 1 < p) (h0 : 0 < j) (hj : j ≤ c) :
    cellO (rm (holeM p c j) (holeA p c) / holeA p c) / cellE (rm (holeM p c j) (holeA p c) / holeA p c) =
      (1 - cellO (rp (holeM p c j) (holeA p c) / holeA p c) / cellE (rp (holeM p c j) (holeA p c) / holeA p c)) /
        (1 + cellO (rp (holeM p c j) (holeA p c) / holeA p c) / cellE (rp (holeM p c j) (holeA p c) / holeA p c)) := by
  have hs := outer_pos hp hj
  have e : rm (holeM p c j) (holeA p c) / holeA p c = 1 / (rp (holeM p c j) (holeA p c) / holeA p c) := by
    rw [eq_div_iff hs.ne', mul_comm]
    exact RH.HoleComplexTime.points_mul ((open_iff hp hj).2 h0).le (holeA_pos hp c)
  rw [e]
  exact kramers_wannier hs

/-- **The closed hole is the self-dual point**: there a cell is flipped with the odds `√2 − 1`. -/
theorem closed_is_self_dual (hp : 1 < p) (c : ℕ) :
    cellO (rp (holeM p c 0) (holeA p c) / holeA p c) / cellE (rp (holeM p c 0) (holeA p c) / holeA p c) = √2 - 1 := by
  rw [outer_shape hp (Nat.zero_le c), pow_zero, self_dual_odds]

end RH.FlipWords

end
