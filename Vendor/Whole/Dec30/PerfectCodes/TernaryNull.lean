import Vendor.Whole.Dec30.PerfectCodes.TernaryGolay
import Vendor.Whole.Dec29.AmplituhedronCodes.NullGrassmannian

/-!
# The ternary codes are points of ABJM's null Grassmannian over `𝔽₃`: the tetracode is the four-point vertex, and it is a Hadamard

Tom, 2026-12-30: "how does this map onto the defect and amplituhedron grassmannian".

**In plain words.** Over `𝔽₂` the tree's codes are the points of the null Grassmannian of the ABJM amplituhedron (`NullGrassmannian.lean`):
a plane `(1 | R)` with `R Rᵀ = 1`, and the four-point vertex can only stay put or swap (`vertex_angles`). Over `𝔽₃` the same gauge gives
`(1 | R)(1 | R)ᵀ = 1 + R Rᵀ`, so a plane is null exactly when `R Rᵀ = −1`. The tetracode is such a plane, `(1 | H)` with `H = [[1, 1], [1, −1]]`,
and every ternary vertex is of that kind: none of its entries is zero, so over `𝔽₃` the vertex never stays put and never swaps; it turns by
half a quarter turn, as a Hadamard does. The extended ternary Golay code `[12, 6, 6]` is a null 6-plane `(1₆ | A)` in `𝔽₃¹²`, and deleting its
last coordinate gives the perfect code `[11, 6, 5]` of `TernaryGolay.lean`.

**Shape:** *a swap with something it leaves fixed* (a null plane is its own orthogonal complement, `C = C^⊥`).

**Searched** (`search_tree.sh`): `null Grassmannian`, `gauge`, `R * Rᵀ`, `self-dual`, `selfDual`, `tetracode_dual`, `Hadamard`, `ZMod 3`,
`conference`, `vertex`. **Same as, or used, by name:** `RH.AmplituhedronCodes.gauge`, `gauge_mul_transpose`, `gauge_null_iff`, `vertex`,
`vertex_angles` (`Vendor/Whole/Dec29/AmplituhedronCodes/NullGrassmannian.lean`:53, 57, 70, 216, 224), over `𝔽₂`; `RH.ColourGlue.tetracode`,
`tetracode_dual` (`Vendor/Whole/Dec23/CubeGlue/Tetracode.lean`:31, 65: the tetracode is its own dual); `RH.PerfectCodes.golay11Gen`,
`golay11_perfect`. The Hadamard gate of the tree's qubits (`RH.MeasurementFrobenius`) is over `ℝ`; here it is the vertex over `𝔽₃`.

## What is here

* **`null3_iff`**: over `ℤ/3`, `(1 | R)` is null exactly when `R Rᵀ = −1` (from `gauge_mul_transpose`, over any commutative ring).
* `hadamard3`, **`hadamard3_orth`**; **`vertex3_eq`**: `(1 | H)` is the tetracode's generator `[[1, 0, 1, 1], [0, 1, 1, 2]]`;
  **`tetracode_iff_vertex`**: the tetracode is exactly the row space of the ternary vertex; **`vertex3_null`**.
* **`ternary_vertex_turns`**: every `2 × 2` `R` over `ℤ/3` with `R Rᵀ = −1` has no zero entry. Over `𝔽₂` the vertex is the identity or the swap
  (`RH.AmplituhedronCodes.vertex_angles`); over `𝔽₃` it is never either.
* `golay12A`, **`golay12A_orth`** (`A Aᵀ = −1`), **`golay12_null`**: the extended ternary Golay code is a null 6-plane in `𝔽₃¹²`;
  **`golay12_puncture`**: deleting its last coordinate gives `golay11Gen`; **`golay12_dist`**: its nonzero words have weight at least 6.

**What it says.** The amplituhedron's null Grassmannian read at the prime 3 holds the ternary perfect codes the way it holds Hamming and Golay at
the prime 2: the tetracode is its four-point vertex, the extended ternary Golay code a 6-plane in 12 dimensions. At 2 the vertex can only
permute; at 3 it must mix. ABJM's gluing, `x_A = x_B` then delete (`Glue.lean`), does not carry over: over `𝔽₃` it changes a dot product by
`2 x_A y_A ≠ 0`; ABJM glue with `x_A + i x_B`, and `i` is not in `𝔽₃` (`−1` is not a square mod 3).

**Not here.** The cell defects over `𝔽₃` (`RH.CellDefect` binds the near/far ways of the cells by binary codes; the Plücker relation of `Gr(2, 4)`
has three terms, which a ternary letter could choose among, but no such defect is in the tree). The count of null planes over `𝔽₃`. Any reading
for the quarks.
-/

set_option autoImplicit false

namespace RH.PerfectCodes

open Matrix RH.AmplituhedronCodes

/-- **Over `ℤ/3` the plane `(1 | R)` is null exactly when `R Rᵀ = −1`.** -/
theorem null3_iff {k : ℕ} (R : Matrix (Fin k) (Fin k) (ZMod 3)) : gauge R * (gauge R)ᵀ = 0 ↔ R * Rᵀ = -1 := by
  rw [gauge_mul_transpose, add_comm, add_eq_zero_iff_eq_neg]

/-- The Hadamard matrix over `ℤ/3`. -/
def hadamard3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, -1]

theorem hadamard3_orth : hadamard3 * hadamard3ᵀ = -1 := by decide

/-- The ternary vertex `(1 | H)` is the tetracode's generator. -/
theorem vertex3_eq : gauge hadamard3 = !![1, 0, 1, 1; 0, 1, 1, 2] := by decide

theorem vertex3_null : gauge hadamard3 * (gauge hadamard3)ᵀ = 0 := (null3_iff _).2 hadamard3_orth

/-- **The tetracode is the row space of the ternary vertex.** -/
theorem tetracode_iff_vertex (w : Fin 4 → ZMod 3) :
    w ∈ RH.ColourGlue.tetracode ↔ ∃ v : Fin 2 → ZMod 3, v ᵥ* !![1, 0, 1, 1; 0, 1, 1, 2] = w := by
  constructor
  · intro h
    obtain ⟨h2, h3⟩ := h
    refine ⟨![w 0, w 1], ?_⟩
    funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, h2, h3] <;> ring
  · rintro ⟨v, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- **The vertex over `𝔽₃` always mixes**: a `2 × 2` matrix with `R Rᵀ = −1` has no zero entry, so it is neither the identity nor the swap. -/
theorem ternary_vertex_entries : ∀ a b c d : ZMod 3, !![a, b; c, d] * (!![a, b; c, d])ᵀ = -1 →
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  decide

theorem ternary_vertex_turns (R : Matrix (Fin 2) (Fin 2) (ZMod 3)) (h : R * Rᵀ = -1) (i j : Fin 2) : R i j ≠ 0 := by
  rw [Matrix.eta_fin_two R] at h
  obtain ⟨h1, h2, h3, h4⟩ := ternary_vertex_entries _ _ _ _ h
  fin_cases i <;> fin_cases j
  exacts [h1, h2, h3, h4]

/-- The right half of the extended ternary Golay code's systematic generator (Sage, `codes.GolayCode(GF(3), extended=True)`). -/
def golay12A : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![2, 0, 1, 2, 1, 2; 1, 2, 2, 2, 1, 0; 1, 1, 1, 0, 1, 1; 1, 1, 0, 2, 2, 2; 2, 1, 2, 2, 0, 1; 0, 2, 1, 2, 2, 1]

theorem golay12A_orth : golay12A * golay12Aᵀ = -1 := by decide +kernel

/-- **The extended ternary Golay code is a null 6-plane in `𝔽₃¹²`**: a point of ABJM's null Grassmannian at the prime 3. -/
theorem golay12_null : gauge golay12A * (gauge golay12A)ᵀ = 0 := (null3_iff _).2 golay12A_orth

/-- **Deleting the last coordinate gives the perfect code `[11, 6, 5]`.** -/
theorem golay12_puncture : (Matrix.of fun (i : Fin 6) (j : Fin 11) => gauge golay12A i (Fin.castSucc j)) = golay11Gen := by
  decide +kernel

theorem golay12_dist : ∀ v : Fin 6 → ZMod 3, v ᵥ* gauge golay12A ≠ 0 → 6 ≤ wt3 (v ᵥ* gauge golay12A) := by
  decide +kernel

end RH.PerfectCodes
