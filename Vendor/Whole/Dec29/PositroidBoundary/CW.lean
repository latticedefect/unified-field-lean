import Vendor.Whole.Dec29.PositroidBoundary.Signs
import Vendor.Whole.Dec29.PositroidBoundary.Complex

/-!
# `Gr≥0(2, 4)` and `Gr≥0(2, 5)` with signed boundary: `∂² = 0` over `ℤ`, as the tree's `RegularCWComplex`

The rule of `Signs.lean` on the cells and boundaries of `Cells.lean`, checked by the kernel (`IsComplex`, `Complex.lean`) and turned into
Kias Henry's structure `AmplituhedronABL.RegularCWComplex` (`toCW`), whose chain identity is `∂² = 0` over `ℤ`.

* **`complex_two_four`**: on the 33 cells and 80 boundary pairs of `Gr≥0(2, 4)` the signs are `±1` and every coefficient of `∂(∂C)` is `0`.
  **`grTwoFour`**: the regular CW complex. **`complex_two_five`**, **`grTwoFive`**: the same on the 131 cells and 455 pairs of
  `Gr≥0(2, 5)`.
* **`grTwoFour_bdry`**, `grTwoFive_bdry`: its incidence number from a cell `f` to a boundary `σ ∘ (a b)` of the rule (6.2)–(6.3) is
  `signAt`, the sign of the rule; to any other cell it is `0` (the row of `f` lists only the rule's boundaries).
* `keys_two_four`: its cells are the 33 decorated permutations (as codes, distinct by the check).

So on these two Grassmannians the paper's open problem (p. 64) has an explicit answer: `∂` with the signs of `signAt` squares to zero.

**Triviality check.** `IsComplex` fails for the all-`+1` signs (every diamond would give `2`), and the check runs over every diamond; the
signs are computed from one cell's word, not fitted. `grTwoFour` is the first instance of Henry's `RegularCWComplex` in the tree: the
library's Lemma 4.2 assumed one.
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

/-- **The signed boundary of `Gr≥0(2, 4)` squares to zero**, with unit signs and distinct cells. -/
theorem complex_two_four : IsComplex (table 2 4) = true := by decide +kernel

/-- **`Gr≥0(2, 4)` as the tree's regular CW complex.** -/
def grTwoFour : AmplituhedronABL.RegularCWComplex {c : Nat // c ∈ keys (table 2 4)} := toCW _ complex_two_four

/-- **The signed boundary of `Gr≥0(2, 5)` squares to zero.** -/
theorem complex_two_five : IsComplex (table 2 5) = true := by decide +kernel

/-- **`Gr≥0(2, 5)` as the tree's regular CW complex.** -/
def grTwoFive : AmplituhedronABL.RegularCWComplex {c : Nat // c ∈ keys (table 2 5)} := toCW _ complex_two_five

theorem keys_table (k n : Nat) : keys (table k n) = (cells k n).map code := by
  simp [keys, table, List.map_map, Function.comp_def]

theorem keys_two_four : (keys (table 2 4)).length = 33 := by rw [keys_table, List.length_map]; exact card_two_four

/-- The row of a cell in the table is its boundary by the rule, with the signs of `signAt`. -/
theorem mem_table {k n : Nat} {f : List Nat} (hf : f ∈ cells k n) :
    (code f, (bdryP n f).map fun p => (code p.2.2, signAt n p.1 p.2.1 p.2.2)) ∈ table k n :=
  List.mem_map_of_mem hf

/-- **The incidence numbers of `grTwoFour` are the signs of the rule**: from `f` to its boundary `σ ∘ (a b)`, `signAt n a b (σ ∘ (a b))`. -/
theorem grTwoFour_bdry {f : List Nat} (hf : f ∈ cells 2 4) {p : Nat × Nat × List Nat} (hp : p ∈ bdryP 4 f)
    (ha : code f ∈ keys (table 2 4)) (hb : code p.2.2 ∈ keys (table 2 4)) :
    grTwoFour.bdry ⟨code f, ha⟩ ⟨code p.2.2, hb⟩ = signAt 4 p.1 p.2.1 p.2.2 :=
  toCW_bdry (table 2 4) complex_two_four (mem_table hf)
    (p := (code p.2.2, signAt 4 p.1 p.2.1 p.2.2)) (List.mem_map_of_mem hp) ha hb

/-- The same for `grTwoFive`. -/
theorem grTwoFive_bdry {f : List Nat} (hf : f ∈ cells 2 5) {p : Nat × Nat × List Nat} (hp : p ∈ bdryP 5 f)
    (ha : code f ∈ keys (table 2 5)) (hb : code p.2.2 ∈ keys (table 2 5)) :
    grTwoFive.bdry ⟨code f, ha⟩ ⟨code p.2.2, hb⟩ = signAt 5 p.1 p.2.1 p.2.2 :=
  toCW_bdry (table 2 5) complex_two_five (mem_table hf)
    (p := (code p.2.2, signAt 5 p.1 p.2.1 p.2.2)) (List.mem_map_of_mem hp) ha hb

/-- **`∂² = 0` on `Gr≥0(2, 4)`**, the chain identity of the complex, for every pair of cells. -/
theorem dd_two_four (a d : {c : Nat // c ∈ keys (table 2 4)}) :
    (grTwoFour.cells.map fun x => grTwoFour.bdry a x * grTwoFour.bdry x d).sum = 0 :=
  grTwoFour.bdry_sq_zero a d

/-- **`∂² = 0` on `Gr≥0(2, 5)`.** -/
theorem dd_two_five (a d : {c : Nat // c ∈ keys (table 2 5)}) :
    (grTwoFive.cells.map fun x => grTwoFive.bdry a x * grTwoFive.bdry x d).sum = 0 :=
  grTwoFive.bdry_sq_zero a d

end RH.PositroidBoundary
