import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh8.Counts

/-!
# Thesis chapter 8 (September text), §8.3.3–8.3.6: the sector tables, the 72/72 obstruction, the chirality split, the
# sector Gram spectra

Tom, 2027-01-01: "work on the open items of chapter 8". Work list items #72, #73, #80, #81, #85.

**Method.** `e8List` is the 240 doubled roots written out; `e8_eq` proves it (as the `Finset` `e8F`) is the tree's
`RH.GluedGenus.e8RootsDbl` (every listed vector satisfies the tree's defining conditions, and both have 240 elements,
`e8RootsDbl_card_vendored`). Statements are made about `e8RootsDbl` and decided on the list, so a 240 × 240 table is one
kernel pass instead of 240 re-evaluations of the set.

**What is proved here.** The sectors are `Counts.orthCount` (how many of `[110], [101], [011]` a root is orthogonal to:
dark `3`, matter `2`, mediators `1`, time `0`), the types split mediators and time by whether the root lives in the colour
coordinates (`B₃`).
* **`root_types`**: dark `40`, matter `96`, `B₃` mediators `6`, mixed mediators (leptoquarks) `60`, `B₃` time `6`, spinor
  time `32`.
* **`tables`** (#80): **every entry of the chapter's Tables I and II**, for every root of each type: the numbers of
  neighbours (`α·β = 1`) and the fourth moments `∑(α·β)⁴` in each sector are
  dark `(12, 24, 12, 8)`, `(56, 48, 24, 16)`; matter `(10, 22, 17, 7)`, `(20, 76, 34, 14)`; `B₃` mediator
  `(0, 32, 22, 2)`, `(0, 64, 76, 4)`; leptoquark `(8, 24, 14, 10)`, `(16, 48, 60, 20)`; `B₃` time `(0, 16, 22, 18)`,
  `(0, 32, 44, 68)`; spinor time `(10, 18, 15, 13)`, `(20, 36, 30, 58)`.
* **`neutral_to_coloured`** (#81): every one of the 72 neutral roots has `∑_{β coloured}(α·β)⁴ = 72`, and the block sum is
  `72² = 5184` both ways.
* **`not_a_duality`** (#72): the axis swap `0 ↔ 3, 1 ↔ 4, 2 ↔ 5` keeps `E₈` and sends exactly 60 of the 72 neutral roots
  out of the neutral sector; the integer coloured roots are `12 + 60 = 72`.
* **`chirality`** (#73): the 32 half-integer neutral roots split `16 + 16` by the parity of minus signs in coordinates
  `3 … 7` (the `D₅` spinors `S⁺`, `S⁻`).
* **`sector_frames`**, **`sector_spectra`** (#85): the frame operators `∑_{x ∈ S} x xᵀ` of the four sectors, with an
  explicit eigenbasis: in true units time-photon `32, 8⁵, 2²`, leptoquark `20³, 12⁵`, dark `16⁵, 0³`, matter
  `32², 24⁵, 8`. These are the nonzero eigenvalues of the sector Gram matrices `G = AAᵀ` (same nonzero spectrum as `AᵀA`),
  the rest `0`: the chapter's table, exact, with nullities `30, 52, 35, 88`.

**What it teaches.** The tables are exact and uniform over each type, but they are counts of the `E₈` inner products
refined by the colour split; their row sums `56`, `144` are the same for every root (`RH.ThesisCh8.row_sum`), and the
uniform `72` is `E₆` being a root system. The readings ("equivalence principle", "dark matter sees ...", qutrits) are the
chapter's (*speculative*).

**Triviality check.** Kernel computations on 240 explicit vectors, tied to the tree's set by `e8_eq`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset RH.GluedGenus

set_option maxHeartbeats 0 in
/-- The 240 roots of `E₈`, doubled coordinates, as lists. -/
def e8Raw : List (List ℤ) := [
  [-2, -2, 0, 0, 0, 0, 0, 0],
  [-2, 0, -2, 0, 0, 0, 0, 0],
  [-2, 0, 0, -2, 0, 0, 0, 0],
  [-2, 0, 0, 0, -2, 0, 0, 0],
  [-2, 0, 0, 0, 0, -2, 0, 0],
  [-2, 0, 0, 0, 0, 0, -2, 0],
  [-2, 0, 0, 0, 0, 0, 0, -2],
  [-2, 0, 0, 0, 0, 0, 0, 2],
  [-2, 0, 0, 0, 0, 0, 2, 0],
  [-2, 0, 0, 0, 0, 2, 0, 0],
  [-2, 0, 0, 0, 2, 0, 0, 0],
  [-2, 0, 0, 2, 0, 0, 0, 0],
  [-2, 0, 2, 0, 0, 0, 0, 0],
  [-2, 2, 0, 0, 0, 0, 0, 0],
  [0, -2, -2, 0, 0, 0, 0, 0],
  [0, -2, 0, -2, 0, 0, 0, 0],
  [0, -2, 0, 0, -2, 0, 0, 0],
  [0, -2, 0, 0, 0, -2, 0, 0],
  [0, -2, 0, 0, 0, 0, -2, 0],
  [0, -2, 0, 0, 0, 0, 0, -2],
  [0, -2, 0, 0, 0, 0, 0, 2],
  [0, -2, 0, 0, 0, 0, 2, 0],
  [0, -2, 0, 0, 0, 2, 0, 0],
  [0, -2, 0, 0, 2, 0, 0, 0],
  [0, -2, 0, 2, 0, 0, 0, 0],
  [0, -2, 2, 0, 0, 0, 0, 0],
  [0, 0, -2, -2, 0, 0, 0, 0],
  [0, 0, -2, 0, -2, 0, 0, 0],
  [0, 0, -2, 0, 0, -2, 0, 0],
  [0, 0, -2, 0, 0, 0, -2, 0],
  [0, 0, -2, 0, 0, 0, 0, -2],
  [0, 0, -2, 0, 0, 0, 0, 2],
  [0, 0, -2, 0, 0, 0, 2, 0],
  [0, 0, -2, 0, 0, 2, 0, 0],
  [0, 0, -2, 0, 2, 0, 0, 0],
  [0, 0, -2, 2, 0, 0, 0, 0],
  [0, 0, 0, -2, -2, 0, 0, 0],
  [0, 0, 0, -2, 0, -2, 0, 0],
  [0, 0, 0, -2, 0, 0, -2, 0],
  [0, 0, 0, -2, 0, 0, 0, -2],
  [0, 0, 0, -2, 0, 0, 0, 2],
  [0, 0, 0, -2, 0, 0, 2, 0],
  [0, 0, 0, -2, 0, 2, 0, 0],
  [0, 0, 0, -2, 2, 0, 0, 0],
  [0, 0, 0, 0, -2, -2, 0, 0],
  [0, 0, 0, 0, -2, 0, -2, 0],
  [0, 0, 0, 0, -2, 0, 0, -2],
  [0, 0, 0, 0, -2, 0, 0, 2],
  [0, 0, 0, 0, -2, 0, 2, 0],
  [0, 0, 0, 0, -2, 2, 0, 0],
  [0, 0, 0, 0, 0, -2, -2, 0],
  [0, 0, 0, 0, 0, -2, 0, -2],
  [0, 0, 0, 0, 0, -2, 0, 2],
  [0, 0, 0, 0, 0, -2, 2, 0],
  [0, 0, 0, 0, 0, 0, -2, -2],
  [0, 0, 0, 0, 0, 0, -2, 2],
  [0, 0, 0, 0, 0, 0, 2, -2],
  [0, 0, 0, 0, 0, 0, 2, 2],
  [0, 0, 0, 0, 0, 2, -2, 0],
  [0, 0, 0, 0, 0, 2, 0, -2],
  [0, 0, 0, 0, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 2, 2, 0],
  [0, 0, 0, 0, 2, -2, 0, 0],
  [0, 0, 0, 0, 2, 0, -2, 0],
  [0, 0, 0, 0, 2, 0, 0, -2],
  [0, 0, 0, 0, 2, 0, 0, 2],
  [0, 0, 0, 0, 2, 0, 2, 0],
  [0, 0, 0, 0, 2, 2, 0, 0],
  [0, 0, 0, 2, -2, 0, 0, 0],
  [0, 0, 0, 2, 0, -2, 0, 0],
  [0, 0, 0, 2, 0, 0, -2, 0],
  [0, 0, 0, 2, 0, 0, 0, -2],
  [0, 0, 0, 2, 0, 0, 0, 2],
  [0, 0, 0, 2, 0, 0, 2, 0],
  [0, 0, 0, 2, 0, 2, 0, 0],
  [0, 0, 0, 2, 2, 0, 0, 0],
  [0, 0, 2, -2, 0, 0, 0, 0],
  [0, 0, 2, 0, -2, 0, 0, 0],
  [0, 0, 2, 0, 0, -2, 0, 0],
  [0, 0, 2, 0, 0, 0, -2, 0],
  [0, 0, 2, 0, 0, 0, 0, -2],
  [0, 0, 2, 0, 0, 0, 0, 2],
  [0, 0, 2, 0, 0, 0, 2, 0],
  [0, 0, 2, 0, 0, 2, 0, 0],
  [0, 0, 2, 0, 2, 0, 0, 0],
  [0, 0, 2, 2, 0, 0, 0, 0],
  [0, 2, -2, 0, 0, 0, 0, 0],
  [0, 2, 0, -2, 0, 0, 0, 0],
  [0, 2, 0, 0, -2, 0, 0, 0],
  [0, 2, 0, 0, 0, -2, 0, 0],
  [0, 2, 0, 0, 0, 0, -2, 0],
  [0, 2, 0, 0, 0, 0, 0, -2],
  [0, 2, 0, 0, 0, 0, 0, 2],
  [0, 2, 0, 0, 0, 0, 2, 0],
  [0, 2, 0, 0, 0, 2, 0, 0],
  [0, 2, 0, 0, 2, 0, 0, 0],
  [0, 2, 0, 2, 0, 0, 0, 0],
  [0, 2, 2, 0, 0, 0, 0, 0],
  [2, -2, 0, 0, 0, 0, 0, 0],
  [2, 0, -2, 0, 0, 0, 0, 0],
  [2, 0, 0, -2, 0, 0, 0, 0],
  [2, 0, 0, 0, -2, 0, 0, 0],
  [2, 0, 0, 0, 0, -2, 0, 0],
  [2, 0, 0, 0, 0, 0, -2, 0],
  [2, 0, 0, 0, 0, 0, 0, -2],
  [2, 0, 0, 0, 0, 0, 0, 2],
  [2, 0, 0, 0, 0, 0, 2, 0],
  [2, 0, 0, 0, 0, 2, 0, 0],
  [2, 0, 0, 0, 2, 0, 0, 0],
  [2, 0, 0, 2, 0, 0, 0, 0],
  [2, 0, 2, 0, 0, 0, 0, 0],
  [2, 2, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, -1, -1, -1, -1, -1],
  [-1, -1, -1, -1, -1, -1, 1, 1],
  [-1, -1, -1, -1, -1, 1, -1, 1],
  [-1, -1, -1, -1, -1, 1, 1, -1],
  [-1, -1, -1, -1, 1, -1, -1, 1],
  [-1, -1, -1, -1, 1, -1, 1, -1],
  [-1, -1, -1, -1, 1, 1, -1, -1],
  [-1, -1, -1, -1, 1, 1, 1, 1],
  [-1, -1, -1, 1, -1, -1, -1, 1],
  [-1, -1, -1, 1, -1, -1, 1, -1],
  [-1, -1, -1, 1, -1, 1, -1, -1],
  [-1, -1, -1, 1, -1, 1, 1, 1],
  [-1, -1, -1, 1, 1, -1, -1, -1],
  [-1, -1, -1, 1, 1, -1, 1, 1],
  [-1, -1, -1, 1, 1, 1, -1, 1],
  [-1, -1, -1, 1, 1, 1, 1, -1],
  [-1, -1, 1, -1, -1, -1, -1, 1],
  [-1, -1, 1, -1, -1, -1, 1, -1],
  [-1, -1, 1, -1, -1, 1, -1, -1],
  [-1, -1, 1, -1, -1, 1, 1, 1],
  [-1, -1, 1, -1, 1, -1, -1, -1],
  [-1, -1, 1, -1, 1, -1, 1, 1],
  [-1, -1, 1, -1, 1, 1, -1, 1],
  [-1, -1, 1, -1, 1, 1, 1, -1],
  [-1, -1, 1, 1, -1, -1, -1, -1],
  [-1, -1, 1, 1, -1, -1, 1, 1],
  [-1, -1, 1, 1, -1, 1, -1, 1],
  [-1, -1, 1, 1, -1, 1, 1, -1],
  [-1, -1, 1, 1, 1, -1, -1, 1],
  [-1, -1, 1, 1, 1, -1, 1, -1],
  [-1, -1, 1, 1, 1, 1, -1, -1],
  [-1, -1, 1, 1, 1, 1, 1, 1],
  [-1, 1, -1, -1, -1, -1, -1, 1],
  [-1, 1, -1, -1, -1, -1, 1, -1],
  [-1, 1, -1, -1, -1, 1, -1, -1],
  [-1, 1, -1, -1, -1, 1, 1, 1],
  [-1, 1, -1, -1, 1, -1, -1, -1],
  [-1, 1, -1, -1, 1, -1, 1, 1],
  [-1, 1, -1, -1, 1, 1, -1, 1],
  [-1, 1, -1, -1, 1, 1, 1, -1],
  [-1, 1, -1, 1, -1, -1, -1, -1],
  [-1, 1, -1, 1, -1, -1, 1, 1],
  [-1, 1, -1, 1, -1, 1, -1, 1],
  [-1, 1, -1, 1, -1, 1, 1, -1],
  [-1, 1, -1, 1, 1, -1, -1, 1],
  [-1, 1, -1, 1, 1, -1, 1, -1],
  [-1, 1, -1, 1, 1, 1, -1, -1],
  [-1, 1, -1, 1, 1, 1, 1, 1],
  [-1, 1, 1, -1, -1, -1, -1, -1],
  [-1, 1, 1, -1, -1, -1, 1, 1],
  [-1, 1, 1, -1, -1, 1, -1, 1],
  [-1, 1, 1, -1, -1, 1, 1, -1],
  [-1, 1, 1, -1, 1, -1, -1, 1],
  [-1, 1, 1, -1, 1, -1, 1, -1],
  [-1, 1, 1, -1, 1, 1, -1, -1],
  [-1, 1, 1, -1, 1, 1, 1, 1],
  [-1, 1, 1, 1, -1, -1, -1, 1],
  [-1, 1, 1, 1, -1, -1, 1, -1],
  [-1, 1, 1, 1, -1, 1, -1, -1],
  [-1, 1, 1, 1, -1, 1, 1, 1],
  [-1, 1, 1, 1, 1, -1, -1, -1],
  [-1, 1, 1, 1, 1, -1, 1, 1],
  [-1, 1, 1, 1, 1, 1, -1, 1],
  [-1, 1, 1, 1, 1, 1, 1, -1],
  [1, -1, -1, -1, -1, -1, -1, 1],
  [1, -1, -1, -1, -1, -1, 1, -1],
  [1, -1, -1, -1, -1, 1, -1, -1],
  [1, -1, -1, -1, -1, 1, 1, 1],
  [1, -1, -1, -1, 1, -1, -1, -1],
  [1, -1, -1, -1, 1, -1, 1, 1],
  [1, -1, -1, -1, 1, 1, -1, 1],
  [1, -1, -1, -1, 1, 1, 1, -1],
  [1, -1, -1, 1, -1, -1, -1, -1],
  [1, -1, -1, 1, -1, -1, 1, 1],
  [1, -1, -1, 1, -1, 1, -1, 1],
  [1, -1, -1, 1, -1, 1, 1, -1],
  [1, -1, -1, 1, 1, -1, -1, 1],
  [1, -1, -1, 1, 1, -1, 1, -1],
  [1, -1, -1, 1, 1, 1, -1, -1],
  [1, -1, -1, 1, 1, 1, 1, 1],
  [1, -1, 1, -1, -1, -1, -1, -1],
  [1, -1, 1, -1, -1, -1, 1, 1],
  [1, -1, 1, -1, -1, 1, -1, 1],
  [1, -1, 1, -1, -1, 1, 1, -1],
  [1, -1, 1, -1, 1, -1, -1, 1],
  [1, -1, 1, -1, 1, -1, 1, -1],
  [1, -1, 1, -1, 1, 1, -1, -1],
  [1, -1, 1, -1, 1, 1, 1, 1],
  [1, -1, 1, 1, -1, -1, -1, 1],
  [1, -1, 1, 1, -1, -1, 1, -1],
  [1, -1, 1, 1, -1, 1, -1, -1],
  [1, -1, 1, 1, -1, 1, 1, 1],
  [1, -1, 1, 1, 1, -1, -1, -1],
  [1, -1, 1, 1, 1, -1, 1, 1],
  [1, -1, 1, 1, 1, 1, -1, 1],
  [1, -1, 1, 1, 1, 1, 1, -1],
  [1, 1, -1, -1, -1, -1, -1, -1],
  [1, 1, -1, -1, -1, -1, 1, 1],
  [1, 1, -1, -1, -1, 1, -1, 1],
  [1, 1, -1, -1, -1, 1, 1, -1],
  [1, 1, -1, -1, 1, -1, -1, 1],
  [1, 1, -1, -1, 1, -1, 1, -1],
  [1, 1, -1, -1, 1, 1, -1, -1],
  [1, 1, -1, -1, 1, 1, 1, 1],
  [1, 1, -1, 1, -1, -1, -1, 1],
  [1, 1, -1, 1, -1, -1, 1, -1],
  [1, 1, -1, 1, -1, 1, -1, -1],
  [1, 1, -1, 1, -1, 1, 1, 1],
  [1, 1, -1, 1, 1, -1, -1, -1],
  [1, 1, -1, 1, 1, -1, 1, 1],
  [1, 1, -1, 1, 1, 1, -1, 1],
  [1, 1, -1, 1, 1, 1, 1, -1],
  [1, 1, 1, -1, -1, -1, -1, 1],
  [1, 1, 1, -1, -1, -1, 1, -1],
  [1, 1, 1, -1, -1, 1, -1, -1],
  [1, 1, 1, -1, -1, 1, 1, 1],
  [1, 1, 1, -1, 1, -1, -1, -1],
  [1, 1, 1, -1, 1, -1, 1, 1],
  [1, 1, 1, -1, 1, 1, -1, 1],
  [1, 1, 1, -1, 1, 1, 1, -1],
  [1, 1, 1, 1, -1, -1, -1, -1],
  [1, 1, 1, 1, -1, -1, 1, 1],
  [1, 1, 1, 1, -1, 1, -1, 1],
  [1, 1, 1, 1, -1, 1, 1, -1],
  [1, 1, 1, 1, 1, -1, -1, 1],
  [1, 1, 1, 1, 1, -1, 1, -1],
  [1, 1, 1, 1, 1, 1, -1, -1],
  [1, 1, 1, 1, 1, 1, 1, 1]]

/-- The list as vectors. -/
def e8List : List (Fin 8 → ℤ) := e8Raw.map fun l i => l.getD i 0

set_option maxHeartbeats 0 in
theorem e8List_conds : ∀ x ∈ e8List,
    ((∀ i, x i ∈ ({-2, 0, 2} : Finset ℤ)) ∧ InE8Dbl x ∧ ∑ i, x i ^ 2 = 8) ∨
    ((∀ i, x i ∈ ({-1, 1} : Finset ℤ)) ∧ InE8Dbl x ∧ ∑ i, x i ^ 2 = 8) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem e8List_nodup : e8List.Nodup := by decide +kernel

/-- The written-out roots as a `Finset` (no deduplication to compute). -/
def e8F : Finset (Fin 8 → ℤ) := ⟨(e8List : Multiset (Fin 8 → ℤ)), e8List_nodup⟩

set_option maxRecDepth 100000 in
theorem e8F_card : e8F.card = 240 := by
  show (e8List : Multiset (Fin 8 → ℤ)).card = 240
  rw [Multiset.coe_card, e8List, List.length_map]; rfl

/-- **The written-out roots are the tree's roots.** -/
theorem e8_eq : e8RootsDbl = e8F := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [e8F_card, e8RootsDbl_card_vendored])
  rcases e8List_conds x (Multiset.mem_coe.1 hx) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact mem_union_left _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 h1, h2, h3⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 h1, h2, h3⟩)

def dotE (x y : Fin 8 → ℤ) : ℤ := ∑ i, x i * y i

/-- Roots in the colour coordinates `0, 1, 2` only. -/
def isB3 (x : Fin 8 → ℤ) : Bool := decide (x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0)

/-- The six types: 0 dark, 1 matter, 2 `B₃` mediator, 3 leptoquark, 4 `B₃` time, 5 spinor time. -/
def rtype (x : Fin 8 → ℤ) : ℕ :=
  match orthCount x with
  | 3 => 0
  | 2 => 1
  | 1 => if isB3 x then 2 else 3
  | _ => if isB3 x then 4 else 5

/-- The sector of a root: 0 dark, 1 matter, 2 mediator, 3 time. -/
def sectorOf (x : Fin 8 → ℤ) : ℕ := 3 - orthCount x

def adjRow (x : Fin 8 → ℤ) (s : ℕ) : ℕ := (e8RootsDbl.filter fun y => dotE x y = 4 ∧ sectorOf y = s).card
def m4Row (x : Fin 8 → ℤ) (s : ℕ) : ℤ := (∑ y ∈ e8RootsDbl.filter fun y => sectorOf y = s, dotE x y ^ 4) / 256

set_option maxHeartbeats 0 in
theorem root_types : (e8RootsDbl.filter fun x => rtype x = 0).card = 40 ∧ (e8RootsDbl.filter fun x => rtype x = 1).card = 96 ∧
    (e8RootsDbl.filter fun x => rtype x = 2).card = 6 ∧ (e8RootsDbl.filter fun x => rtype x = 3).card = 60 ∧
    (e8RootsDbl.filter fun x => rtype x = 4).card = 6 ∧ (e8RootsDbl.filter fun x => rtype x = 5).card = 32 := by
  rw [e8_eq]; decide +kernel

/-- The chapter's rows, type by type. -/
def tableI : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (12, 24, 12, 8) | 1 => (10, 22, 17, 7) | 2 => (0, 32, 22, 2) | 3 => (8, 24, 14, 10)
  | 4 => (0, 16, 22, 18) | _ => (10, 18, 15, 13)
def tableII : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (56, 48, 24, 16) | 1 => (20, 76, 34, 14) | 2 => (0, 64, 76, 4) | 3 => (16, 48, 60, 20)
  | 4 => (0, 32, 44, 68) | _ => (20, 36, 30, 58)

set_option maxHeartbeats 0 in
/-- **Tables I and II of §8.3.5, for every root.** -/
theorem tables : ∀ x ∈ e8RootsDbl,
    (adjRow x 0, adjRow x 1, adjRow x 2, adjRow x 3) = tableI (rtype x) ∧
    (m4Row x 0, m4Row x 1, m4Row x 2, m4Row x 3) = tableII (rtype x) := by
  unfold adjRow m4Row
  rw [e8_eq]; decide +kernel

set_option maxHeartbeats 0 in
/-- **The uniform 72**: every neutral root couples to the 168 coloured roots with fourth moment `72`; the block sum is `72²`. -/
theorem neutral_to_coloured :
    (∀ x ∈ RH.ThesisCh8.neutral, (∑ y ∈ e8RootsDbl.filter fun y => ¬ (y 0 = y 1 ∧ y 1 = y 2), dotE x y ^ 4) = 72 * 256) ∧
    ∑ x ∈ RH.ThesisCh8.neutral, ∑ y ∈ e8RootsDbl.filter fun y => ¬ (y 0 = y 1 ∧ y 1 = y 2), dotE x y ^ 4 = 5184 * 256 := by
  unfold RH.ThesisCh8.neutral
  rw [e8_eq]; decide +kernel

/-- The axis swap `0 ↔ 3, 1 ↔ 4, 2 ↔ 5`. -/
def axisSwap (x : Fin 8 → ℤ) : Fin 8 → ℤ := ![x 3, x 4, x 5, x 0, x 1, x 2, x 6, x 7]

set_option maxHeartbeats 0 in
/-- **The 72/72 is not a duality**: the swap keeps `E₈` and sends 60 of the 72 neutral roots out; `12 + 60 = 72` integer
coloured roots. -/
theorem not_a_duality : (∀ x ∈ e8RootsDbl, axisSwap x ∈ e8RootsDbl) ∧
    (RH.ThesisCh8.neutral.filter fun x => ¬ (axisSwap x 0 = axisSwap x 1 ∧ axisSwap x 1 = axisSwap x 2)).card = 60 ∧
    (e8RootsDbl.filter fun x => x 0 % 2 = 0 ∧ ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧ isB3 x = true).card = 12 ∧
    (e8RootsDbl.filter fun x => x 0 % 2 = 0 ∧ ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧ isB3 x = false).card = 60 := by
  unfold RH.ThesisCh8.neutral
  rw [e8_eq]; decide +kernel

set_option maxHeartbeats 0 in
/-- **The chirality split** of the 32 half-integer neutral roots: `16 + 16` by the parity of minus signs in `3 … 7`. -/
theorem chirality :
    (RH.ThesisCh8.neutral.filter fun x => x 0 % 2 ≠ 0 ∧ x 3 * x 4 * x 5 * x 6 * x 7 = 1).card = 16 ∧
    (RH.ThesisCh8.neutral.filter fun x => x 0 % 2 ≠ 0 ∧ x 3 * x 4 * x 5 * x 6 * x 7 = -1).card = 16 := by
  unfold RH.ThesisCh8.neutral
  rw [e8_eq]; decide +kernel

/-- The frame operator `∑_{x ∈ S} x xᵀ` of a sector (doubled: four times the true one). -/
def frameOf (S : Finset (Fin 8 → ℤ)) : Matrix (Fin 8) (Fin 8) ℤ := fun i j => ∑ x ∈ S, x i * x j

def timeS : Finset (Fin 8 → ℤ) := e8RootsDbl.filter fun x => orthCount x = 0
def lqS : Finset (Fin 8 → ℤ) := e8RootsDbl.filter fun x => orthCount x = 1 ∧ isB3 x = false
def darkS : Finset (Fin 8 → ℤ) := e8RootsDbl.filter fun x => orthCount x = 3
def matterS : Finset (Fin 8 → ℤ) := e8RootsDbl.filter fun x => orthCount x = 2

/-- `diag(a, a, a)` plus `b` off the diagonal on the colour block, `c` on the rest. -/
def blockMat (a b c : ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if i = j then (if (i : ℕ) < 3 then a else c) else (if (i : ℕ) < 3 ∧ (j : ℕ) < 3 then b else 0)

set_option maxHeartbeats 0 in
/-- **The sector frame operators** (doubled). -/
theorem sector_frames : timeS.card = 38 ∧ lqS.card = 60 ∧ darkS.card = 40 ∧ matterS.card = 96 ∧
    (∀ i j, frameOf timeS i j = blockMat 48 40 32 i j) ∧ (∀ i j, frameOf lqS i j = blockMat 80 0 48 i j) ∧
    (∀ i j, frameOf darkS i j = blockMat 0 0 64 i j) ∧ (∀ i j, frameOf matterS i j = blockMat 96 (-32) 96 i j) := by
  unfold timeS lqS darkS matterS frameOf
  rw [e8_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩ <;>
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- The eigenbasis: `(1, 1, 1)`, `(1, −1, 0)`, `(1, 0, −1)` on the colour block, the unit vectors on the rest. -/
def eigP : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if (i : ℕ) < 3 ∧ (j : ℕ) < 3 then
    (if (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 then 1 else if (i : ℕ) = (j : ℕ) then -1 else 0)
  else if i = j then 1 else 0

/-- The eigenvalues of `blockMat a b c`: `a + 2b` on `(1, 1, 1)`, `a − b` twice, `c` five times. -/
theorem blockMat_eigen (a b c : ℤ) :
    blockMat a b c * eigP = eigP * Matrix.diagonal ![a + 2 * b, a - b, a - b, c, c, c, c, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMat, eigP, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.diagonal] <;> ring

/-- `eigP` is invertible: `Q·eigP = 3·I`. -/
theorem eigP_inv : (!![1, 1, 1, 0, 0, 0, 0, 0; 1, -2, 1, 0, 0, 0, 0, 0; 1, 1, -2, 0, 0, 0, 0, 0; 0, 0, 0, 3, 0, 0, 0, 0;
    0, 0, 0, 0, 3, 0, 0, 0; 0, 0, 0, 0, 0, 3, 0, 0; 0, 0, 0, 0, 0, 0, 3, 0; 0, 0, 0, 0, 0, 0, 0, 3] : Matrix (Fin 8) (Fin 8) ℤ) * eigP
    = (3 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eigP, Matrix.mul_apply, Fin.sum_univ_eight]

/-- **The sector spectra in true units** (doubled `/ 4`): time `32, 8, 8; 8⁵`… as `(a + 2b, a − b, c)/4`. -/
theorem sector_spectra :
    ((48 + 2 * 40) / 4, (48 - 40) / 4, 32 / 4) = ((32 : ℤ), 2, 8) ∧ ((80 + 0) / 4, (80 - 0) / 4, 48 / 4) = ((20 : ℤ), 20, 12) ∧
    ((0 : ℤ) / 4, 64 / 4) = (0, 16) ∧ ((96 + 2 * (-32)) / 4, (96 - (-32)) / 4, 96 / 4) = ((8 : ℤ), 32, 24) ∧
    38 - 8 = 30 ∧ 60 - 8 = 52 ∧ 40 - 5 = 35 ∧ 96 - 8 = 88 := by
  decide

end RH.ThesisCh8.Sept
