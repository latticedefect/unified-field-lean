import Vendor.Whole.Dec14.Turyn.Turyn

/-!
# The slot cycle of Turyn's Leech lattice

`RH.Turyn.leechT` is `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}` on three copies of the tree's `E8`, with
`A = had(E8)`, `B = w(A)` and `A ∩ B = 2E8` (`RH.Turyn.leech_from_three_E8`). The slot cycle `(u, v, w) ↦ (v, w, u)`
(`cyc3`) is a symmetry of `Λ` of order 3:
- it has order 3 and keeps the dot product (`cyc3_cube`, `dot_cyc3`);
- `2E8 ⊆ B` (`two_mem_latB`, the twisted doubling's companion of `RH.Turyn.two_mem_latA`);
- it maps `Λ` into `Λ` (`cyc3_mem_leechT`): `(b + x, a + b + x, a + x)` is the Turyn vector of
  `a' = −b`, `b' = a − b`, `x' = x + 2b`, and `2b ∈ 2E8 ⊆ B`; with its cube it maps `Λ` onto `Λ` (`cyc3_mem_leechT_iff`).

Why it is here: the rank-24 rung is three `E8` slots glued mod 2 (`A ∩ B = 2E8` is what removes the roots,
`RH.Turyn.leechT_min`), and this is the order-3 symmetry that cycles the slots, as the three glue classes of `D₄` enter
`E8 = D₄ ⊕ D₄` symmetrically (`RH.HawkingPage.e8_glue_three`).
-/

set_option autoImplicit false

namespace RH.Turyn

open Matrix RH.OpenAIERH.Tensor RH.CodeLadder

/-- The slot cycle `(u, v, w) ↦ (v, w, u)` on three blocks of length `n`. -/
def cyc3 {R : Type} {n : ℕ} (y : Fin (3 * n) → R) : Fin (3 * n) → R := glue3 (blk 1 y) (blk 2 y) (blk 0 y)

/-- A vector on three blocks is the glue of its blocks. -/
theorem glue3_blk {R : Type} {n : ℕ} (y : Fin (3 * n) → R) : glue3 (blk 0 y) (blk 1 y) (blk 2 y) = y := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 3).surjective t
  rw [glue3_apply]
  fin_cases j <;> rfl

/-- The slot cycle on glued blocks: `cyc3 (u, v, w) = (v, w, u)`. -/
theorem cyc3_glue3 {R : Type} {n : ℕ} (u v w : Fin n → R) : cyc3 (glue3 u v w) = glue3 v w u := by
  simp [cyc3, blk_glue3]

/-- **The slot cycle has order 3.** -/
theorem cyc3_cube {R : Type} {n : ℕ} (y : Fin (3 * n) → R) : cyc3 (cyc3 (cyc3 y)) = y := by
  have h : cyc3 y = glue3 (blk 1 y) (blk 2 y) (blk 0 y) := rfl
  rw [h, cyc3_glue3, cyc3_glue3, glue3_blk]

/-- **The slot cycle keeps the dot product.** -/
theorem dot_cyc3 {n : ℕ} (y y' : Fin (3 * n) → ℤ) : cyc3 y ⬝ᵥ cyc3 y' = y ⬝ᵥ y' := by
  rw [dotProduct_blk (cyc3 y), dotProduct_blk y]
  simp only [cyc3, blk_glue3, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

section Leech

/-- `w⁻¹ · had` undoes the twisted doubling up to `2`: `(s₅s₃s₁s₀ KA) KB = 2`. -/
theorem KB_two : sRefl 5 * sRefl 3 * sRefl 1 * sRefl 0 * KA * KB = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

/-- **`2E ⊆ B`**: twice a vector of the tree's `E8` lies in the twisted doubling. -/
theorem two_mem_latB {z : Fin 8 → ℤ} (hz : z ∈ cA) : (2 : ℤ) • z ∈ latB := by
  obtain ⟨c, rfl⟩ := phi_surjective hz
  refine mem_latB.2 ⟨c ᵥ* (sRefl 5 * sRefl 3 * sRefl 1 * sRefl 0 * KA), ?_⟩
  rw [Matrix.vecMul_vecMul, KB_two, Matrix.vecMul_smul, Matrix.vecMul_one, phi, phi, Matrix.smul_vecMul]

/-- **The slot cycle maps `Λ` into `Λ`**: `(a + x, b + x, a + b + x) ↦ (b + x, a + b + x, a + x)`, the Turyn vector of
`a' = −b`, `b' = a − b`, `x' = x + 2b`. -/
theorem cyc3_mem_leechT {u : Fin (3 * 8) → ℤ} (hu : u ∈ leechT) : cyc3 u ∈ leechT := by
  obtain ⟨a, ha, b, hb, x, hx, rfl⟩ := hu
  refine ⟨-b, neg_mem hb, a - b, sub_mem ha hb, x + (2 : ℤ) • b, add_mem hx (two_mem_latB (latA_le hb)), ?_⟩
  rw [cyc3_glue3, two_smul]
  congr 1 <;> abel

/-- **The slot cycle maps `Λ` onto `Λ`**: `u ∈ Λ` exactly when its cycle is. -/
theorem cyc3_mem_leechT_iff (u : Fin (3 * 8) → ℤ) : cyc3 u ∈ leechT ↔ u ∈ leechT := by
  refine ⟨fun h => ?_, cyc3_mem_leechT⟩
  have h2 := cyc3_mem_leechT (cyc3_mem_leechT h)
  rwa [cyc3_cube] at h2

end Leech

end RH.Turyn
