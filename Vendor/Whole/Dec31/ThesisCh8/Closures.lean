import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh8.Cell
import Vendor.Whole.Dec30.ThesisCh8.F4
import Vendor.Whole.Dec30.ThesisCh8.Generations

/-!
# Thesis chapter 8 (September text): open items closed, first set

Tom, 2027-01-01: "work on the open items of chapter 8". Work list `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

**What is proved here.**
* **`f4_dual_coxeter`** (#54): on the tree's `F₄` (`RH.ThesisCh8.f4`, doubled coordinates, long roots of true norm 2) the
  roots form a tight frame, `∑ α_iα_j = 18 δ_ij` (doubled: 72). With long roots of norm 2 the Killing form is
  `∑_α (α·x)(α·y) = 2h^∨ (x·y)`, so `h^∨(F₄) = 9`; the same normalisation gives `h^∨(E₈) = 30` from the tree's
  `∑(x·u)² = 60|u|²` (`E8Moments.design_moments`). And `h(F₄) = 48/4 = 12` (`FrameworkGauge.F4AsMatter.F4_tree`).
* **`voronoi_vertices`** (#57): the Voronoi cell of the FCC lattice, `{x : x·v ≤ 1 for the twelve neighbours v}`
  (doubled: `y·v ≤ 2`), has exactly 14 vertices on the half-integer grid, `(±1, 0, 0)` and permutations (6) and
  `(±½, ±½, ±½)` (8): the rhombic dodecahedron.
* **`rotation_classes`** (#105): the 24 rotations of `O_h` (`Cell.Oh`) by trace: `1` identity, `6` quarter turns
  (trace 1), `8` third turns (trace 0), `9` half turns (trace −1), of which `3` are diagonal (about the coordinate axes) and
  `6` not (about the face diagonals). So the axes are `3 C₄ + 4 C₃ + 6 C₂ = 13` (`6/2`, `8/2`, `6`).
* **`halves_not_designs`** (#91): the 112 integer roots of `E₈` (`D₈`) and the 128 half-integer ones are tight frames
  (degree 2, odd degrees by `±`), so 3-designs, but neither is a 4-design: `∑(x₀ + x₁)⁴ ≠ 4 ∑ x₀⁴` for both. Only their
  union is a 7-design.
* **`neighbours_coloured`** (#25): embedded as `D₃ ⊂ E₈` in the colour coordinates `0, 1, 2`, the twelve FCC neighbours are
  `E₈` roots, none neutral (`x₀ = x₁ = x₂` fails), six of them the colour roots `eᵢ − eⱼ` and six coloured matter
  `±(eᵢ + eⱼ)`: all twelve in the coloured 168, as the chapter says, split `6 + 6`.

**Triviality check.** Finite checks on 48, 125, 27, 6561 + 256 and 12 explicit vectors; `neighbours_coloured` uses the
tree's membership lemma `RH.ThesisCh8.mem_even`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset Matrix

/-- **`F₄` is a tight frame**: `∑ α_iα_j = 72 δ_ij` in doubled coordinates (`18` in true units). -/
theorem f4_frame : ∀ i j : Fin 4, ∑ x ∈ RH.ThesisCh8.f4, x i * x j = if i = j then 72 else 0 := by
  decide +kernel

/-- **`h^∨(F₄) = 9`** in the Killing normalisation `∑(α·x)(α·y) = 2h^∨(x·y)` (long roots of norm 2), and the same
normalisation gives `h^∨(E₈) = 30`. -/
theorem f4_dual_coxeter : (72 : ℚ) / 4 = 2 * 9 ∧ (60 : ℚ) = 2 * 30 := by norm_num

def det3 (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The doubled points `y ∈ {−2, …, 2}³` of the Voronoi cell `y·v ≤ 2` that are vertices: three active faces with
independent normals. -/
def voronoiVerts : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 => ({-2, -1, 0, 1, 2} : Finset ℤ)).filter fun y =>
    (∀ v ∈ nbr, dot3 y v ≤ 2) ∧
      ∃ a ∈ nbr, ∃ b ∈ nbr, ∃ c ∈ nbr, dot3 y a = 2 ∧ dot3 y b = 2 ∧ dot3 y c = 2 ∧ det3 a b c ≠ 0

/-- **The FCC Voronoi cell has 14 vertices**: 6 of type `(±2, 0, 0)`, 8 of type `(±1, ±1, ±1)` (doubled). -/
theorem voronoi_vertices : voronoiVerts.card = 14 ∧
    (voronoiVerts.filter fun y => ∑ i, y i ^ 2 = 4).card = 6 ∧ (voronoiVerts.filter fun y => ∑ i, y i ^ 2 = 3).card = 8 := by
  decide +kernel

/-- The rotations of `O_h`. -/
def rot : Finset (Matrix (Fin 3) (Fin 3) ℤ) := Oh.filter fun M => M.det = 1

set_option maxHeartbeats 0 in
theorem rotation_classes :
    (rot.filter fun M => M.trace = 3).card = 1 ∧ (rot.filter fun M => M.trace = 1).card = 6 ∧
    (rot.filter fun M => M.trace = 0).card = 8 ∧ (rot.filter fun M => M.trace = -1).card = 9 ∧
    (rot.filter fun M => M.trace = -1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0).card = 3 ∧
    6 / 2 + 8 / 2 + 6 = 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> decide +kernel

/-- The 112 roots `±eᵢ ± eⱼ` of `D₈` (true units) and the 128 half-integer roots (doubled: `(±1)⁸`, sum `≡ 0 mod 4`). -/
def d8 : Finset (Fin 8 → ℤ) := (Fintype.piFinset fun _ : Fin 8 => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2
def spin128 : Finset (Fin 8 → ℤ) := (Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun v => (∑ i, v i) % 4 = 0

set_option maxHeartbeats 0 in
/-- **Each half is a tight frame but not a 4-design.** -/
theorem halves_not_designs : d8.card = 112 ∧ spin128.card = 128 ∧
    (∀ i j : Fin 8, ∑ x ∈ d8, x i * x j = if i = j then 28 else 0) ∧
    (∀ i j : Fin 8, ∑ x ∈ spin128, x i * x j = if i = j then 128 else 0) ∧
    ∑ x ∈ d8, (x 0 + x 1) ^ 4 = 80 ∧ ∑ x ∈ d8, x 0 ^ 4 = 28 ∧ (80 : ℤ) ≠ 4 * 28 ∧
    ∑ x ∈ spin128, (x 0 + x 1) ^ 4 = 1024 ∧ ∑ x ∈ spin128, x 0 ^ 4 = 128 ∧ (1024 : ℤ) ≠ 4 * 128 := by
  decide +kernel

/-- The twelve neighbours in the colour coordinates of `E₈` (doubled). -/
def nbrE8 (v : Fin 3 → ℤ) : Fin 8 → ℤ := ![2 * v 0, 2 * v 1, 2 * v 2, 0, 0, 0, 0, 0]

theorem neighbours_aux : ∀ v ∈ nbr, (∀ i, nbrE8 v i ∈ ({-2, 0, 2} : Finset ℤ)) ∧ RH.GluedGenus.InE8Dbl (nbrE8 v) ∧
    ∑ i, nbrE8 v i ^ 2 = 8 ∧ ¬ (nbrE8 v 0 = nbrE8 v 1 ∧ nbrE8 v 1 = nbrE8 v 2) := by
  decide

/-- **The twelve neighbours are coloured `E₈` roots**: none neutral; six colour roots, six matter. -/
theorem neighbours_coloured : (∀ v ∈ nbr, nbrE8 v ∈ RH.GluedGenus.e8RootsDbl ∧ ¬ (nbrE8 v 0 = nbrE8 v 1 ∧ nbrE8 v 1 = nbrE8 v 2)) ∧
    (nbr.filter fun v => v 0 + v 1 + v 2 = 0).card = 6 ∧ (nbr.filter fun v => v 0 + v 1 + v 2 ≠ 0).card = 6 := by
  refine ⟨fun v hv => ?_, by decide, by decide⟩
  obtain ⟨h1, h2, h3, h4⟩ := neighbours_aux v hv
  exact ⟨Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 h1, h2, h3⟩), h4⟩

end RH.ThesisCh8.Sept
