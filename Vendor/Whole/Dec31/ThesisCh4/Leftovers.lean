import Mathlib
import Vendor.Whole.Nov01.E8Theta
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins3
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text): the small items left on the list

From `docs/thesis_ch4_substrate_september_2026-09-25.md`, on the tree's objects:

* **§4.1.8, the E₈ moments (item 39)**, on the tree's roots `RH.Thesis.PackingE8.e8RootsDbl` (doubled coordinates, so
  each sum carries a power of 2): `Σ_β β_iβ_j = 60δ_ij`, the fourth moment `12(δδ + δδ + δδ)` on its two kinds of entries,
  whence `Σ_β (α·β)⁴ = 12·3|α|⁴ = 144` at every root (`e8_second_moment`, `e8_fourth_moment`): the roots are a
  spherical 5-design, so the 240-point stencil is isotropic to fourth order.
* **§4.2, the plaquette (item 50)**: three roots at pairwise inner product 1 have Gram `I + 𝟏𝟏ᵀ`, determinant 4, and
  `‖r₁ + r₂ + r₃‖² = 12` (`plaquette_gram`).
* **The Ward operator (item 37)**: `L = D(A) − A` kills `𝟏` for every weighting (`ward_kills_constants`).
* **§4.6.6 (item 155)**: the photon's ℓ² weight on the twelve-cell core is `12/15 = 4/5` (`photon_core_weight`).
* **§4.6.7 (item 156)**: the core is not regular, its degrees are 2 and 3 (`core_degrees`), and its characteristic polynomial
  has a root in `(2.9005, 2.9006)` (`core_top_root`).
* **Seam (x) (item 157)**: the loops of `B₂(167)` sit at `{0, 12, 14}` with weights `(1, 2, 1)`, and `B − Bᵀ` is supported on
  `{0, 1, 2, 11}` (`loop_support`, `asymmetry_support`).
-/

namespace RH.ThesisCh4.Leftovers

open Matrix Polynomial RH.Thesis.PackingE8

/-! ## The E₈ moments -/

/-- **`Σ_β β_iβ_j = 60 δ_ij`** (doubled coordinates: `4 · 60 = 240`). -/
theorem e8_second_moment : ∀ i j : Fin 8, ∑ β ∈ e8RootsDbl, β i * β j = if i = j then 240 else 0 := by
  decide +kernel

/-- **The fourth moment `12(δδ + δδ + δδ)`** on its entries `iiii` (`36`) and `iijj`, `i ≠ j` (`12`); doubled: `16 · 36`,
`16 · 12`. -/
theorem e8_fourth_moment :
    (∀ i : Fin 8, ∑ β ∈ e8RootsDbl, β i ^ 4 = 16 * 36) ∧
      ∀ i j : Fin 8, i ≠ j → ∑ β ∈ e8RootsDbl, β i ^ 2 * β j ^ 2 = 16 * 12 := by
  constructor <;> decide +kernel

/-! ## The plaquette -/

/-- Three E₈ roots at pairwise inner product 1 (doubled: 4). -/
def r₁ : Fin 8 → ℤ := ![2, 2, 0, 0, 0, 0, 0, 0]
def r₂ : Fin 8 → ℤ := ![2, 0, 2, 0, 0, 0, 0, 0]
def r₃ : Fin 8 → ℤ := ![2, 0, 0, 2, 0, 0, 0, 0]

/-- The three are E₈ roots (the lattice condition `InE8` and norm `8` in doubled coordinates).
**The plaquette's Gram matrix is `I + 𝟏𝟏ᵀ`**, determinant 4, and `‖r₁ + r₂ + r₃‖² = 2 + 2 + 2 + 2·3 = 12`. -/
theorem plaquette_gram :
    InE8 r₁ ∧ InE8 r₂ ∧ InE8 r₃ ∧ r₁ ⬝ᵥ r₁ = 8 ∧ r₂ ⬝ᵥ r₂ = 8 ∧ r₃ ⬝ᵥ r₃ = 8 ∧ r₁ ⬝ᵥ r₂ = 4 ∧ r₁ ⬝ᵥ r₃ = 4 ∧ r₂ ⬝ᵥ r₃ = 4 ∧
      (!![2, 1, 1; 1, 2, 1; 1, 1, 2] : Matrix (Fin 3) (Fin 3) ℤ).det = 4 ∧
      (r₁ + r₂ + r₃) ⬝ᵥ (r₁ + r₂ + r₃) = 4 * 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | decide +kernel | (unfold InE8; decide)

/-! ## The Ward operator -/

/-- **`L = D(A) − A` kills the constants, for every weighting `A`.** -/
theorem ward_kills_constants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal (fun i => ∑ j, A i j) - A) *ᵥ (fun _ => 1) = 0 := by
  ext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-! ## The core -/

/-- **The photon's ℓ² weight on the core is `12/15 = 4/5`**: the constant vector puts twelve of its fifteen unit squares on
the core cells. -/
theorem photon_core_weight :
    ((Finset.univ.image RH.ThesisCh4.coreIdx).card : ℚ) / (Fintype.card (Fin 15) : ℚ) = 4 / 5 := by
  rw [show (Finset.univ.image RH.ThesisCh4.coreIdx).card = 12 by decide]
  norm_num

/-- **The core is not regular**: every row sum of the twelve-cell core is 2 or 3, and both occur. -/
theorem core_degrees :
    (∀ i : Fin 12, (∑ j, RH.ThesisCh4.core i j) = 2 ∨ (∑ j, RH.ThesisCh4.core i j) = 3) ∧
      (∃ i : Fin 12, (∑ j, RH.ThesisCh4.core i j) = 2) ∧ ∃ i : Fin 12, (∑ j, RH.ThesisCh4.core i j) = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The core's top root lies in `(2.9005, 2.9006)`**: the characteristic polynomial of the core changes sign there. -/
theorem core_top_root :
    ∃ x ∈ Set.Ioo (29005 / 10000 : ℝ) (29006 / 10000), (RH.ThesisCh4.cpCoreExp.map (Int.castRingHom ℝ)).eval x = 0 := by
  apply RH.ThesisCh4.Krylov.ivt_root _ (by norm_num)
  simp only [RH.ThesisCh4.cpCoreExp, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    eval_ofNat, eval_one]
  norm_num

/-! ## Loops and asymmetry -/

/-- **The loops of `B₂(167)`**: the diagonal is nonzero exactly at cells `0, 12, 14`, with `(1, 2, 1)`. -/
theorem loop_support :
    (Finset.univ.filter fun i : Fin 15 => RH.Thesis.Framework.Brandt.B167 i i ≠ 0) = {0, 12, 14} ∧
      RH.Thesis.Framework.Brandt.B167 0 0 = 1 ∧ RH.Thesis.Framework.Brandt.B167 12 12 = 2 ∧
      RH.Thesis.Framework.Brandt.B167 14 14 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`B − Bᵀ` is supported on `{0, 1, 2, 11}`**: the cells whose automorphism group is larger (the CM cells `j = 1728`,
`j = 0` and their neighbours), where the mass weights are unequal. -/
theorem asymmetry_support :
    ∀ i : Fin 15, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 11) ↔
      (fun j => RH.Thesis.Framework.Brandt.B167 i j - RH.Thesis.Framework.Brandt.B167 j i) ≠ 0 := by
  decide +kernel

end RH.ThesisCh4.Leftovers
