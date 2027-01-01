import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Nov01.BrandtCharpoly
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec30.OneRule.GoldenPlane

/-!
# Thesis chapter 4 (September text): the golden sector's energies, the Weyl–Ricci split, the Fricke cells and the 12-core

Tom, 2026-12-31: "just stick with what I have, the eigenvalues and the logic, and see if you can apply them in lean".

Source: `thesis_final/04_substrate/chapter.md` at `df9e46f0c` (25 September 2026). Each item is the chapter's statement, on the
tree's `B₂(167)` (`RH.Connect.BrandtGolden.brandt167`), its golden vectors `gold1 = e₄ − e₆`, `gold2 = e₇ − e₈` and the golden
block `goldBlock = [[0, −1], [−1, −1]]` (the action of `B₂` on them, `brandt_on_golden_vendored`).

* **§4.5.6 point 5 (the perfect square on the golden sector).** With `H = 3I − B`, the golden sector's two-derivative energy
  `Σ(3 − λ) = 7 = b` and its four-derivative energy `Σ(3 − λ)² = 27 = n_c³` (`golden_energy_two`, `golden_energy_four`).
* **§4.5.2c (the Weyl–Ricci decomposition).** `R(q) = (q² − 3q + 1) + N(a_q)`. The Weyl part is the golden polynomial read on
  the squared block: `det(q − M_g²) = q² − 3q + 1 = T² + T − 1` at `T = q − 2` (`weyl_det`). The Ricci part is the determinant of
  `T_q` on the golden plane: `−1` at `q = 2` (`goldBlock_det_vendored`), and at `q = 3`, where `B₃(167)` acts on the plane as
  `−1 − M_g` (`b3_on_golden`), also `−1` (`ricci_three`). So `R(2) = −2` and **`R(3) = 0`, the strong scale Ricci-flat**
  (`weyl_ricci_two`, `weyl_ricci_three`), because `a₃` is the Galois conjugate of `a₂`.
* **§1150–1950 (xi), the seam.** The golden vectors vanish on the four CM cells `0, 11, 12, 14` (`j = 1728, 0, −3375, 8000`) and
  live on `{4, 6, 7, 8}` (`golden_off_cm`).
* **§4.5.6 / §4.5.7 (the 13 + 2 split).** The Fricke permutation `(4 6)(7 8)` fixes eleven cells (`frob_fixed_eleven`), commutes
  with `B₂` (`frob167_comm_vendored`) and is `−1` exactly on the golden plane (`frob_on_golden`).
* **§4.6.6–4.6.7 (the surgery core).** On the twelve-vertex core `{1, …, 10, 13, 14}` the restricted `B₂` has trace `1` and the
  shed cells `{0, 11, 12}` carry trace `3` (`core_trace`, `shed_trace`), and **the golden pair survives into the core**: the
  restricted golden vectors span a plane on which the core acts by the same block (`core_golden`).
* `same_matrix`: the tree's two copies of `B₂(167)` (`BrandtCharpoly`, `BrandtGolden`) are one matrix, so `OrbitThreshold` and
  this file speak of one operator.

**Used by name.** `brandt_on_golden_vendored`, `goldBlock_det_vendored`, `frob167_comm_vendored`, `RH.OneRule.two_and_three`,
`RH.Thesis.Framework.Brandt.B3_167`.

**Not here.** `det(core) = 21` (a 12 × 12 determinant by kernel evaluation is out of reach this way), `R(5) = 12` and
`R(7) = 34` (the tree has no `B₅(167)`, `B₇(167)`), the Schur determinant `36q²(29q² − 165)` (it needs receipt 173's charge `Q`).
-/

set_option autoImplicit false

namespace RH.ThesisCh4

open Matrix RH.Connect.BrandtGolden

/-- The tree's two copies of `B₂(167)` are one matrix. -/
theorem same_matrix : RH.Connect.BrandtCharpoly.brandt167 = brandt167 := by decide +kernel

/-! ## The perfect square on the golden sector -/

/-- **`Σ(3 − λ) = 7` on the golden pair**: the trace of `3 − M_g`. -/
theorem golden_energy_two : ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock).trace = 7 := by decide

/-- **`Σ(3 − λ)² = 27` on the golden pair**: the trace of `(3 − M_g)²`. -/
theorem golden_energy_four : (((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock) ^ 2).trace = 27 := by decide

/-! ## The Weyl–Ricci decomposition -/

/-- **The Weyl part is the golden polynomial on the squared block**: `det(q − M_g²) = q² − 3q + 1`, for every `q`. -/
theorem weyl_det (q : ℤ) : (!![q, 0; 0, q] - goldBlock ^ 2).det = q ^ 2 - 3 * q + 1 := by
  simp [Matrix.det_fin_two, goldBlock, sq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `q² − 3q + 1` is `T² + T − 1` at `T = q − 2`. -/
theorem weyl_shift (q : ℤ) : q ^ 2 - 3 * q + 1 = (q - 2) ^ 2 + (q - 2) - 1 := by ring

/-- **`B₃(167)` acts on the golden plane as `−1 − M_g`**: `B₃ gold1 = −gold1 + gold2`, `B₃ gold2 = gold1`. -/
theorem b3_on_golden :
    RH.Thesis.Framework.Brandt.B3_167 *ᵥ gold1 = -gold1 + gold2 ∧ RH.Thesis.Framework.Brandt.B3_167 *ᵥ gold2 = gold1 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- The block of `B₃` on the plane, in the basis `gold1, gold2`, is `−1 − M_g`. -/
theorem b3_block : (-1 - goldBlock : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; 1, 0] := by decide

/-- The Ricci part at `q = 3`: `det(−1 − M_g) = −1`. -/
theorem ricci_three : (-1 - goldBlock : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by decide

/-- **`R(2) = −2`**: Weyl `−1` plus Ricci `det M_g = −1`. -/
theorem weyl_ricci_two : ((2 : ℤ) ^ 2 - 3 * 2 + 1) + goldBlock.det = -2 := by
  rw [goldBlock_det_vendored]
  norm_num

/-- **`R(3) = 0`: the strong scale is Ricci-flat**, Weyl `+1` cancelled by Ricci `−1`. -/
theorem weyl_ricci_three : ((3 : ℤ) ^ 2 - 3 * 3 + 1) + (-1 - goldBlock : Matrix (Fin 2) (Fin 2) ℤ).det = 0 := by
  rw [ricci_three]
  norm_num

/-! ## The golden pair, the CM cells and the Fricke cells -/

/-- **The golden vectors vanish on the four CM cells** `0, 11, 12, 14` and live on `{4, 6, 7, 8}`. -/
theorem golden_off_cm : (∀ i : Fin 15, i ≠ 4 → i ≠ 6 → gold1 i = 0) ∧ (∀ i : Fin 15, i ≠ 7 → i ≠ 8 → gold2 i = 0) ∧
    gold1 0 = 0 ∧ gold1 11 = 0 ∧ gold1 12 = 0 ∧ gold1 14 = 0 ∧ gold2 0 = 0 ∧ gold2 11 = 0 ∧ gold2 12 = 0 ∧ gold2 14 = 0 := by
  decide

/-- **The Fricke permutation `(4 6)(7 8)` fixes eleven cells.** -/
theorem frob_fixed_eleven : (Finset.univ.filter fun i : Fin 15 => frob167 i = i).card = 11 := by decide

/-- **It is `−1` on the golden plane**: it negates `gold1` and `gold2`. -/
theorem frob_on_golden : (fun i => gold1 (frob167 i)) = -gold1 ∧ (fun i => gold2 (frob167 i)) = -gold2 := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

/-! ## The surgery core -/

/-- The twelve core vertices `{1, …, 10, 13, 14}`. -/
def coreIdx : Fin 12 → Fin 15 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]

/-- `B₂(167)` restricted to the core. -/
def core : Matrix (Fin 12) (Fin 12) ℤ := brandt167.submatrix coreIdx coreIdx

/-- **The core keeps one unit of trace** (the loop at vertex 14). -/
theorem core_trace : core.trace = 1 := by decide +kernel

/-- **The shed cells `{0, 11, 12}` carry the other three.** -/
theorem shed_trace : brandt167 0 0 + brandt167 11 11 + brandt167 12 12 = 3 := by decide

/-- **The golden pair survives into the core**: on the restricted golden vectors the core acts by the golden block, so
`1/φ` and `−φ` are eigenvalues of the core. -/
theorem core_golden :
    core *ᵥ (gold1 ∘ coreIdx) = -(gold2 ∘ coreIdx) ∧ core *ᵥ (gold2 ∘ coreIdx) = -(gold1 ∘ coreIdx) - (gold2 ∘ coreIdx) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end RH.ThesisCh4
