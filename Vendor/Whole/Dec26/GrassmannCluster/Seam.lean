import Vendor.Whole.Dec26.GrassmannCluster.Triality

/-!
# The Grassmannians are glued: `Gr(3, 8)` is two `Gr(3, 6)` and a seam, `E₈` is two `D₄` and a glue triality turns

Tom 2026-12-26: "its fractal", "the grasmanians are glued together", "Prove them".

**The quiver.** The rectangle seed of `Gr(3, 8)` (`grid 2 4`) is two rectangle seeds of `Gr(3, 6)` (`grid 2 2`) side by side,
on the vertices `leftV = {0, 1, 4, 5}` and `rightV = {2, 3, 6, 7}` (`left_half`, `right_half`), joined by a seam of three
arrows `1 → 2`, `6 → 1`, `5 → 6` (`seam`). The seed has a positive quasi-Cartan companion `A38` (`A38_companion`) that is
the `E₈` form in the unimodular basis `P38` (`A38_E8`), and on each half it is the `D₄` form (`halves_D4`): the two `D₄` of
the two `Gr(3, 6)` glued by the seam into `E₈`.

**The lattice.** On the doubled `E₈` coordinates of `RH.LisiTriality` (`InE8Dbl`), `D₄ ⊕ D₄` (coordinates `0–3`, `4–7`) is
the kernel of the glue map `glueClass y = (y₀ mod 2, (y₀ + y₁ + y₂ + y₃ mod 4) / 2)` onto `(ℤ/2)²` (`glueClass_eq_zero_iff`).
Lisi's triality acts on the glue by `(a, b) ↦ (a + b, a)` (`glueClass_tri`), which turns the three nonzero classes
`(0,1) → (1,0) → (1,1) → (0,1)` (`glueTurn_cycle`). Of the 240 roots, `D₄ ⊕ D₄` holds 48 and each glue class 64
(`glue_root_counts`, on the explicit list `rootsDbl`, which is the whole shell `e8ShellDbl 1`, `rootsDbl_toFinset`).

So triality turns the two stars (`lisi_tri_eq_rot2`) and the glue between them.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-! ## The seam of the `Gr(3, 8)` seed -/

/-- The left `2 × 2` block of the `2 × 4` grid. -/
def leftV : Fin 4 → Fin 8 := ![0, 1, 4, 5]
/-- The right `2 × 2` block of the `2 × 4` grid. -/
def rightV : Fin 4 → Fin 8 := ![2, 3, 6, 7]

theorem left_half : (grid 2 4).submatrix leftV leftV = grid 2 2 := by decide
theorem right_half : (grid 2 4).submatrix rightV rightV = grid 2 2 := by decide

/-- The seam between the halves: `1 → 2`, `6 → 1`, `5 → 6` (rows: left vertices, columns: right vertices). -/
def seamM : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 1, 0, -1, 0; 0, 0, 0, 0; 0, 0, 1, 0]

theorem seam : (grid 2 4).submatrix leftV rightV = seamM := by decide

/-- A positive quasi-Cartan companion of the `Gr(3, 8)` seed (every sign `+`). -/
def A38 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, 0, 0, 1, 1, 0, 0; 1, 2, 1, 0, 0, 1, 1, 0; 0, 1, 2, 1, 0, 0, 1, 1; 0, 0, 1, 2, 0, 0, 0, 1;
     1, 0, 0, 0, 2, 1, 0, 0; 1, 1, 0, 0, 1, 2, 1, 0; 0, 1, 1, 0, 0, 1, 2, 1; 0, 0, 1, 1, 0, 0, 1, 2]
def P38 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, -1; 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 0, 1, -1, 1, -1;
     0, 0, 0, -1, 1, -1, 1, -1; 0, 0, 1, 0, 1, -1, 1, 0; 0, -1, 0, 0, 1, -1, 0, 0; 1, 0, 0, 0, 1, 0, 0, 0]
def Q38 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 0, -1, 0, 0, 0, 1; -2, -1, 1, 1, 0, 0, -1, 0; 1, 1, -1, -1, 0, 1, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; -1, -1, 1, 0, 0, 0, 0, 0]

theorem A38_companion : (∀ i, A38 i i = 2) ∧ ∀ i j, i ≠ j → |A38 i j| = |grid 2 4 i j| :=
  ⟨by decide, by decide⟩

/-- **The seed's form is `E₈`**: `A38 = P38ᵀ E₈ P38` with `P38` invertible over `ℤ` (inverse `Q38`). -/
theorem A38_E8 : P38ᵀ * CartanMatrix.E₈ * P38 = A38 ∧ P38 * Q38 = 1 := ⟨by decide, by decide⟩

/-- The basis change taking Mathlib's `D 4` to the form on each half. -/
def UD : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 0, -1, 1, -1; 0, 0, 1, 0; 1, 0, 1, 0]
def UDinv : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 1; 1, -1, 1, 0; 0, 0, 1, 0; -1, 0, 0, 0]

/-- **Each half is a `D₄`**: on the left and on the right `Gr(3, 6)` the seed's form is `UDᵀ D₄ UD`, `UD` invertible. -/
theorem halves_D4 :
    A38.submatrix leftV leftV = UDᵀ * CartanMatrix.D 4 * UD ∧
    A38.submatrix rightV rightV = UDᵀ * CartanMatrix.D 4 * UD ∧ UD * UDinv = 1 :=
  ⟨by decide, by decide, by decide⟩

/-! ## The glue of `E₈` over `D₄ ⊕ D₄`, and triality on it -/

open RH.LisiTriality RH.GluedGenus RH.E8Anisotropy

/-- `D₄ ⊕ D₄` in doubled coordinates: even coordinates, each block sum `0 mod 4`. -/
def InD4D4 (y : Fin 8 → ℤ) : Prop :=
  (∀ i, y i % 2 = 0) ∧ (y 0 + y 1 + y 2 + y 3) % 4 = 0 ∧ (y 4 + y 5 + y 6 + y 7) % 4 = 0

/-- The glue class in `E₈ / (D₄ ⊕ D₄) ≅ (ℤ/2)²`: `(y₀ mod 2, (y₀ + y₁ + y₂ + y₃ mod 4) / 2)`. -/
def glueClass (y : Fin 8 → ℤ) : ℤ × ℤ := (y 0 % 2, (y 0 + y 1 + y 2 + y 3) % 4 / 2)

/-- Triality's action on the glue: `(a, b) ↦ (a + b, a)`. -/
def glueTurn (c : ℤ × ℤ) : ℤ × ℤ := ((c.1 + c.2) % 2, c.1)

theorem glueTurn_cycle :
    glueTurn (0, 1) = (1, 0) ∧ glueTurn (1, 0) = (1, 1) ∧ glueTurn (1, 1) = (0, 1) ∧ glueTurn (0, 0) = (0, 0) := by
  decide

theorem inE8Dbl_coords {y : Fin 8 → ℤ} (hy : InE8Dbl y) :
    y 1 % 2 = y 0 % 2 ∧ y 2 % 2 = y 0 % 2 ∧ y 3 % 2 = y 0 % 2 ∧ y 4 % 2 = y 0 % 2 ∧ y 5 % 2 = y 0 % 2 ∧
      y 6 % 2 = y 0 % 2 ∧ y 7 % 2 = y 0 % 2 ∧ (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7) % 4 = 0 := by
  obtain ⟨h, hs⟩ := hy
  refine ⟨h 1, h 2, h 3, h 4, h 5, h 6, h 7, ?_⟩
  simpa [Fin.sum_univ_eight, add_assoc] using hs

/-- **`D₄ ⊕ D₄` is the kernel of the glue map** on the `E₈` lattice. -/
theorem glueClass_eq_zero_iff {y : Fin 8 → ℤ} (hy : InE8Dbl y) : glueClass y = (0, 0) ↔ InD4D4 y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := inE8Dbl_coords hy
  simp only [glueClass, InD4D4, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨he, hb1, hb2⟩
    have := he 0
    simp at this
    omega

theorem tri_coords (y : Fin 8 → ℤ) :
    tri y 0 = (y 0 - y 1 + y 2 + y 3) / 2 ∧ tri y 1 = (y 0 - y 1 - y 2 - y 3) / 2 ∧
    tri y 2 = (y 0 + y 1 + y 2 - y 3) / 2 ∧ tri y 3 = (y 0 + y 1 - y 2 + y 3) / 2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The integer fact behind `glueClass_tri`: four integers of one parity. -/
theorem glue_tri_aux (a b c d : ℤ) (h1 : b % 2 = a % 2) (h2 : c % 2 = a % 2) (h3 : d % 2 = a % 2) :
    (a - b + c + d) / 2 % 2 = (a % 2 + (a + b + c + d) % 4 / 2) % 2 ∧
    ((a - b + c + d) / 2 + (a - b - c - d) / 2 + (a + b + c - d) / 2 + (a + b - c + d) / 2) % 4 / 2 = a % 2 := by
  constructor <;> omega

/-- **Triality turns the glue**: on the `E₈` lattice, `glueClass (tri y) = glueTurn (glueClass y)`. -/
theorem glueClass_tri {y : Fin 8 → ℤ} (hy : InE8Dbl y) : glueClass (tri y) = glueTurn (glueClass y) := by
  obtain ⟨h1, h2, h3, -, -, -, -, -⟩ := inE8Dbl_coords hy
  obtain ⟨t0, t1, t2, t3⟩ := tri_coords y
  obtain ⟨k1, k2⟩ := glue_tri_aux (y 0) (y 1) (y 2) (y 3) h1 h2 h3
  simp only [glueClass, glueTurn, t0, t1, t2, t3]
  rw [k1, k2]

/-! ## The 240 roots by glue class -/

/-- The roots `(±2, ±2, 0⁶)` in doubled coordinates. -/
def pairRoots : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if i < j then [2, -2].flatMap fun s => [2, -2].map fun t => fun k => if k = i then s else if k = j then t else 0
    else []

/-- The roots `(±1)⁸` with sum `0 mod 4`. -/
def signRoots : List (Fin 8 → ℤ) :=
  (List.finRange 256).filterMap fun m =>
    let v : Fin 8 → ℤ := fun k => if m.val / 2 ^ k.val % 2 = 0 then 1 else -1
    if (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7) % 4 = 0 then some v else none

/-- The 240 roots of `E₈`, doubled coordinates. -/
def rootsDbl : List (Fin 8 → ℤ) := pairRoots ++ signRoots

theorem rootsDbl_length : rootsDbl.length = 240 := by decide +kernel

theorem rootsDbl_nodup : rootsDbl.Nodup := by decide +kernel

theorem rootsDbl_mem (y : Fin 8 → ℤ) (h : y ∈ rootsDbl) : y ∈ e8ShellDbl 1 := by
  rw [mem_e8ShellDbl]
  have key : ∀ y ∈ rootsDbl, InE8Dbl y ∧ ∑ i, y i ^ 2 = 8 * ((1 : ℕ) : ℤ) := by
    unfold InE8Dbl
    decide +kernel
  exact key y h

/-- The list is the whole root shell. -/
theorem rootsDbl_toFinset : rootsDbl.toFinset = e8ShellDbl 1 := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => rootsDbl_mem y (List.mem_toFinset.mp hy)) ?_
  rw [e8ShellDbl_card_one, List.toFinset_card_of_nodup rootsDbl_nodup, rootsDbl_length]

/-- **48 roots in `D₄ ⊕ D₄`, 64 in each glue class.** -/
theorem glue_root_counts :
    (rootsDbl.filter fun y => decide (glueClass y = (0, 0))).length = 48 ∧
    (rootsDbl.filter fun y => decide (glueClass y = (0, 1))).length = 64 ∧
    (rootsDbl.filter fun y => decide (glueClass y = (1, 0))).length = 64 ∧
    (rootsDbl.filter fun y => decide (glueClass y = (1, 1))).length = 64 := by
  decide +kernel

end RH.GrassmannCluster
