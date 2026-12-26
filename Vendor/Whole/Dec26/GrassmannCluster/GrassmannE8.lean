import Mathlib.LinearAlgebra.Matrix.Cartan
import Vendor.Nov02.E8Hodge

/-!
# The cluster algebras of the amplituhedron's Grassmannians, as lattices

The coordinate ring of `Gr(k, n)` is a cluster algebra (Scott 2006). Its initial seed is the grid of rectangle Plücker
coordinates; with the frozen vertices removed, the mutable part is the quiver on `(k − 1) × (n − k − 1)` vertices `(i, j)`
with arrows `(i, j) → (i + 1, j)`, `(i, j) → (i, j + 1)`, `(i + 1, j + 1) → (i, j)` (`grid`; vertex `u ↔ (u / b, u % b)`).
The m = 4 amplitudes of `n` particles live on `Gr(4, n)`; `Gr(k, n) ≅ Gr(n − k, n)`, and the transposed grid is the same
quiver (`grid_transpose_3_2`).

Proved here (all by kernel `decide` on explicit integer matrices, nothing native):
* `mutate`: Fomin–Zelevinsky matrix mutation; `companion`: the Cartan companion `2I − |B|`.
* **`gr38_typeE8`**: six mutations (at `0, 1, 6, 7, 2, 3`) take the `Gr(3, 8)` seed to a seed whose companion is Mathlib's
  `CartanMatrix.E₈` with its nodes renamed. So the cluster algebra of `Gr(3, 8)` is of type `E₈` (Fomin–Zelevinsky: a
  cluster algebra is of finite type `E₈` iff its exchange matrix mutates to an orientation of the `E₈` diagram).
* **`gr38_lattice`**: that companion is the `E₈` lattice: determinant `1`, every diagonal entry `2`, exactly `240` roots,
  through the tree's `RH.E8Hodge.e8_unimodular_vendored` and `e8_roots_card_vendored`.
* **`gr47_typeE6`**: three mutations take the `Gr(4, 7) ≅ Gr(3, 7)` seed (the 7-particle amplitudes) to `E₆`.
* **`gr48_elliptic_E7`**, **`gr39_elliptic_E8`**: for `Gr(4, 8)` (the 8-particle amplitudes) and `Gr(3, 9)`, the first
  Grassmannians of infinite cluster type, a quasi-Cartan companion `A` of the seed (`A i i = 2`, `|A i j| = |B i j|`) has,
  in a basis `P` of determinant `1`, the Gram matrix `E₇ ⊕ 0 ⊕ 0`, respectively `E₈ ⊕ 0 ⊕ 0`: the elliptic root systems
  `E₇^(1,1)`, `E₈^(1,1)`, a finite root lattice with exactly two null directions.

Computation (mutation paths by breadth-first search, sign choices, the bases `P` from PARI `qfisom`):
`scripts/positive_lattice/grassmann_lattice.sage`; notes `intake/raw/plans_2026-12-26/positive_lattice/NOTES.md`.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-- **Matrix mutation** at `k` (Fomin–Zelevinsky): `B'ᵢⱼ = −Bᵢⱼ` if `i = k` or `j = k`, and otherwise
`B'ᵢⱼ = Bᵢⱼ + sgn(Bᵢₖ)·[Bᵢₖ Bₖⱼ]₊`. -/
def mutate {n : ℕ} (k : Fin n) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = k ∨ j = k then -B i j
    else if 0 < B i k ∧ 0 < B k j then B i j + B i k * B k j
    else if B i k < 0 ∧ B k j < 0 then B i j - B i k * B k j
    else B i j

/-- Mutation along a list of vertices, the head first. -/
def mutateList {n : ℕ} (ks : List (Fin n)) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  ks.foldl (fun M k => mutate k M) B

/-- The **Cartan companion** `2I − |B|` of an exchange matrix. -/
def companion {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 2 else -|B i j|

/-- An arrow `u → v` of the grid with `b` columns (vertex `u ↔ (u / b, u % b)`). -/
def arrow (b u v : ℕ) : ℤ :=
  if (v / b = u / b + 1 ∧ v % b = u % b) ∨ (v / b = u / b ∧ v % b = u % b + 1) ∨
      (u / b = v / b + 1 ∧ u % b = v % b + 1) then 1 else 0

/-- The **rectangle seed** of `Gr(a + 1, a + b + 2)`, mutable part: the `a × b` grid quiver. -/
def grid (a b : ℕ) : Matrix (Fin (a * b)) (Fin (a * b)) ℤ :=
  Matrix.of fun u v => arrow b u v - arrow b v u

/-! ## `Gr(3, 8)`: type `E₈` -/

/-- The `Gr(3, 8)` seed, `grid 2 4`. -/
def B0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 1, -1, 0, 0; -1, 0, 1, 0, 0, 1, -1, 0; 0, -1, 0, 1, 0, 0, 1, -1; 0, 0, -1, 0, 0, 0, 0, 1;
     -1, 0, 0, 0, 0, 1, 0, 0; 1, -1, 0, 0, -1, 0, 1, 0; 0, 1, -1, 0, 0, -1, 0, 1; 0, 0, 1, -1, 0, 0, -1, 0]
def B1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 0, 0, -1, 1, 0, 0; 1, 0, 1, 0, 0, 0, -1, 0; 0, -1, 0, 1, 0, 0, 1, -1; 0, 0, -1, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 0, 1, -1, 0, 0, -1, 0, 1; 0, 0, 1, -1, 0, 0, -1, 0]
def B2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, -1, 1, -1, 0; -1, 0, -1, 0, 0, 0, 1, 0; 0, 1, 0, 1, 0, 0, 0, -1; 0, 0, -1, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 1, 0; 1, -1, 0, 0, 0, -1, 0, 1; 0, 0, 1, -1, 0, 0, -1, 0]
def B3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, -1, 0, 1, 0; 0, 0, -1, 0, 0, 0, -1, 1; 0, 1, 0, 1, 0, 0, 0, -1; 0, 0, -1, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 1; -1, 1, 0, 0, 0, 1, 0, -1; 0, -1, 1, -1, 0, -1, 1, 0]
def B4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, -1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 0, 1, -1;
     1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, -1; -1, 0, 0, -1, 0, 0, 0, 1; 0, 1, -1, 1, 0, 1, -1, 0]
def B5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, -1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, -1;
     1, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, -1, 0, 0, 0, 1; 0, 1, 1, 1, 0, 0, -1, 0]
/-- The acyclic seed reached from `B0`: its quiver is an orientation of the `E₈` diagram. -/
def B6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, -1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, -1, 1;
     1, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 1, -1, 0, 0, 0, 0]

theorem grid_2_4 : grid 2 4 = B0 := by decide
theorem step1 : mutate 0 B0 = B1 := by decide
theorem step2 : mutate 1 B1 = B2 := by decide
theorem step3 : mutate 6 B2 = B3 := by decide
theorem step4 : mutate 7 B3 = B4 := by decide
theorem step5 : mutate 2 B4 = B5 := by decide
theorem step6 : mutate 3 B5 = B6 := by decide

theorem path38 : mutateList [0, 1, 6, 7, 2, 3] (grid 2 4) = B6 := by
  simp only [mutateList, List.foldl, grid_2_4, step1, step2, step3, step4, step5, step6]

/-- The nodes of Mathlib's `E₈` as vertices of the seed `B6`. -/
def σ8 : Fin 8 ≃ Fin 8 where
  toFun := ![5, 1, 2, 7, 3, 6, 0, 4]
  invFun := ![6, 1, 2, 4, 7, 0, 5, 3]
  left_inv := by decide
  right_inv := by decide

theorem companion_B6 : (companion B6).submatrix σ8 σ8 = CartanMatrix.E₈ := by decide

/-- **The cluster algebra of `Gr(3, 8)` is of type `E₈`.** Six mutations take the rectangle seed to a seed whose Cartan
companion is Mathlib's `E₈` with its nodes renamed. -/
theorem gr38_typeE8 : ∃ (ks : List (Fin 8)) (e : Fin 8 ≃ Fin 8),
    (companion (mutateList ks (grid 2 4))).submatrix e e = CartanMatrix.E₈ :=
  ⟨[0, 1, 6, 7, 2, 3], σ8, by rw [path38, companion_B6]⟩

/-- The `E₈` form, read on the seed: `(v ∘ σ8)ᵀ E₈ (v ∘ σ8) = vᵀ C v` for the companion `C` of `B6`. -/
theorem form_companion_B6 (v : Fin 8 → ℤ) :
    (v ∘ σ8) ⬝ᵥ (CartanMatrix.E₈ *ᵥ (v ∘ σ8)) = v ⬝ᵥ (companion B6 *ᵥ v) := by
  rw [← companion_B6, submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv]
  congr 2
  ext i
  simp

theorem roots_companion_B6 :
    {v : Fin 8 → ℤ | v ⬝ᵥ (companion B6 *ᵥ v) = 2} =
      (fun w => w ∘ σ8.symm) '' {w : Fin 8 → ℤ | w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) = 2} := by
  ext v
  constructor
  · intro hv
    refine ⟨v ∘ σ8, ?_, by ext i; simp⟩
    simpa only [Set.mem_ofPred_eq, form_companion_B6] using hv
  · rintro ⟨w, hw, rfl⟩
    have hw' : (w ∘ σ8.symm) ∘ σ8 = w := by ext i; simp
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [← form_companion_B6, hw']
    exact hw

theorem comp_symm_injective : Function.Injective (fun w : Fin 8 → ℤ => w ∘ σ8.symm) := by
  intro a b h
  funext x
  simpa using congrFun h (σ8 x)

/-- **The lattice of the `Gr(3, 8)` cluster algebra is `E₈`**: the companion of the seed reached by the six mutations
has determinant `1`, diagonal `2`, and exactly `240` vectors of norm `2` (the tree's `E₈` facts, reindexed). -/
theorem gr38_lattice :
    (companion (mutateList [0, 1, 6, 7, 2, 3] (grid 2 4))).det = 1 ∧
    (∀ i, companion (mutateList [0, 1, 6, 7, 2, 3] (grid 2 4)) i i = 2) ∧
    {v : Fin 8 → ℤ | v ⬝ᵥ (companion (mutateList [0, 1, 6, 7, 2, 3] (grid 2 4)) *ᵥ v) = 2}.ncard = 240 := by
  rw [path38]
  refine ⟨?_, fun i => by simp [companion], ?_⟩
  · rw [← det_submatrix_equiv_self σ8, companion_B6]
    exact RH.E8Hodge.e8_unimodular_vendored.1
  · rw [roots_companion_B6, Set.ncard_image_of_injective _ comp_symm_injective]
    exact RH.E8Hodge.e8_roots_card_vendored.2

/-! ## `Gr(4, 7) ≅ Gr(3, 7)`: type `E₆` (the 7-particle amplitudes) -/

def C0 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 1, -1, 0; -1, 0, 1, 0, 1, -1; 0, -1, 0, 0, 0, 1; -1, 0, 0, 0, 1, 0; 1, -1, 0, -1, 0, 1;
     0, 1, -1, 0, -1, 0]
def C1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, -1, 0, -1, 1, 0; 1, 0, 1, 0, 0, -1; 0, -1, 0, 0, 0, 1; 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 1;
     0, 1, -1, 0, -1, 0]
def C2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, -1, 1, -1; -1, 0, -1, 0, 0, 1; 0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 1;
     1, -1, 0, 0, -1, 0]
def C3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, -1, 0, 1; 0, 0, -1, 0, 0, -1; 0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1;
     -1, 1, 0, 0, 1, 0]

theorem grid_2_3 : grid 2 3 = C0 := by decide

/-- `Gr(4, 7)`'s seed `grid 3 2` is `Gr(3, 7)`'s seed `grid 2 3` with its vertices transposed. -/
def τ6 : Fin 6 ≃ Fin 6 where
  toFun := ![0, 3, 1, 4, 2, 5]
  invFun := ![0, 2, 4, 1, 3, 5]
  left_inv := by decide
  right_inv := by decide

theorem grid_transpose_3_2 : grid 3 2 = (grid 2 3).submatrix τ6 τ6 := by decide

theorem path37 : mutateList [0, 1, 5] (grid 2 3) = C3 := by
  have h1 : mutate 0 C0 = C1 := by decide
  have h2 : mutate 1 C1 = C2 := by decide
  have h3 : mutate 5 C2 = C3 := by decide
  simp only [mutateList, List.foldl, grid_2_3, h1, h2, h3]

def σ6 : Fin 6 ≃ Fin 6 where
  toFun := ![2, 4, 1, 5, 0, 3]
  invFun := ![4, 2, 0, 5, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- **The cluster algebra of `Gr(3, 7) ≅ Gr(4, 7)` is of type `E₆`.** -/
theorem gr47_typeE6 : ∃ (ks : List (Fin 6)) (e : Fin 6 ≃ Fin 6),
    (companion (mutateList ks (grid 2 3))).submatrix e e = CartanMatrix.E₆ :=
  ⟨[0, 1, 5], σ6, by rw [path37]; decide⟩

/-! ## `Gr(4, 8)` and `Gr(3, 9)`: elliptic, `E₇` and `E₈` with two null directions -/

/-- A quasi-Cartan companion of the `Gr(4, 8)` seed `grid 3 3` (signs chosen on the edges). -/
def A48 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, -1, 0, -1, -1, 0, 0, 0, 0; -1, 2, 1, 0, 1, -1, 0, 0, 0; 0, 1, 2, 0, 0, -1, 0, 0, 0;
     -1, 0, 0, 2, 1, 0, 1, -1, 0; -1, 1, 0, 1, 2, -1, 0, -1, -1; 0, -1, -1, 0, -1, 2, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 2, -1, 0; 0, 0, 0, -1, -1, 0, -1, 2, 1; 0, 0, 0, 0, -1, 1, 0, 1, 2]
def P48 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 1, -1;
     0, 0, 0, 0, 0, -1, 1, 0, 1; 0, 0, 0, 0, -1, 2, 0, 2, -2; 0, -1, 0, 0, 0, 1, 1, 2, -1;
     0, -1, 0, 1, -1, 1, 0, 1, -1; 0, -1, 1, 0, -1, 1, 1, 2, -1; 1, 1, -1, 0, 0, 0, -1, -1, 0]
def Q48 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 1, 1, -1, -1, 0, 0, 1, 1; 0, 2, 2, -1, 0, -1, 0, 0, 0; 0, 2, 2, -2, -1, -1, 0, 1, 0;
     0, 3, 3, -2, -1, -1, 1, 0, 0; 0, 2, 2, -2, -1, 0, 0, 0, 0; -1, 2, 1, -1, 0, 0, 0, 0, 0;
     -1, 1, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0]
/-- `E₇ ⊕ 0 ⊕ 0`. -/
def D48 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **`Gr(4, 8)`, the 8-particle Grassmannian, is elliptic: `E₇` plus two null directions.** `A48` is a quasi-Cartan
companion of the seed `grid 3 3`; in the basis `P48` (inverse `Q48`) its Gram matrix is `E₇ ⊕ 0 ⊕ 0`. -/
theorem gr48_elliptic_E7 :
    (∀ i, A48 i i = 2) ∧ (∀ i j, i ≠ j → |A48 i j| = |grid 3 3 i j|) ∧ P48 * Q48 = 1 ∧
    P48ᵀ * A48 * P48 = D48 ∧
    D48.submatrix (Fin.castLE (by decide)) (Fin.castLE (by decide)) = CartanMatrix.E₇ ∧
    (∀ i, D48 i 7 = 0 ∧ D48 i 8 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A quasi-Cartan companion of the `Gr(3, 9)` seed `grid 2 5`. -/
def A39 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -1, 0, 0, 0, -1, -1, 0, 0, 0; -1, 2, 1, 0, 0, 0, 1, -1, 0, 0; 0, 1, 2, -1, 0, 0, 0, -1, 1, 0;
     0, 0, -1, 2, -1, 0, 0, 0, -1, 1; 0, 0, 0, -1, 2, 0, 0, 0, 0, -1; -1, 0, 0, 0, 0, 2, 1, 0, 0, 0;
     -1, 1, 0, 0, 0, 1, 2, -1, 0, 0; 0, -1, -1, 0, 0, 0, -1, 2, -1, 0; 0, 0, 1, -1, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 1, -1, 0, 0, 0, -1, 2]
def P39 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0, 2, 2, -2;
     0, 0, 0, 0, -1, 0, 0, 2, 3, -2; 0, 0, 0, 0, -1, 1, -1, 2, 2, -1; 0, 0, 0, 0, 0, 0, 1, -1, -1, 1;
     0, 1, 0, 0, -1, 0, -1, 2, 3, -2; 0, 0, 0, 1, -2, 0, -1, 3, 4, -2; 0, 0, 1, 0, -2, 1, -1, 2, 3, -1;
     1, 0, 0, 0, -1, 1, -1, 1, 1, 0]
def Q39 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, 1, -1, 0, 1, 0, 0, 0, 1; 1, -1, 1, -2, 1, 2, 1, 0, 0, 0; 2, -2, 2, -3, 1, 2, 0, 0, 1, 0;
     3, -3, 2, -4, 2, 3, 0, 1, 0, 0; 3, -2, 2, -3, 2, 2, 0, 0, 0, 0; 2, -2, 1, -2, 2, 2, 0, 0, 0, 0;
     1, -1, 1, -1, 1, 2, 0, 0, 0, 0; 0, 0, 1, -1, 1, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
/-- `E₈ ⊕ 0 ⊕ 0`. -/
def D39 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **`Gr(3, 9)` is elliptic: `E₈` plus two null directions.** -/
theorem gr39_elliptic_E8 :
    (∀ i, A39 i i = 2) ∧ (∀ i j, i ≠ j → |A39 i j| = |grid 2 5 i j|) ∧ P39 * Q39 = 1 ∧
    P39ᵀ * A39 * P39 = D39 ∧
    D39.submatrix (Fin.castLE (by decide)) (Fin.castLE (by decide)) = CartanMatrix.E₈ ∧
    (∀ i, D39 i 8 = 0 ∧ D39 i 9 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end RH.GrassmannCluster
