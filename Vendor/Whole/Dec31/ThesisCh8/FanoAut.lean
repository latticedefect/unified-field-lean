import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Definitions.Def_RH_Lattice_Octavians

/-!
# Thesis chapter 8 (September text): `|Aut(Fano)| = 168` as permutations, and `M₁₃(SL₂(ℤ)) = 0`

Tom, 2027-01-01: "work on the open items of chapter 8". Work list items #116, #107.

**What is proved here.**
* **`aut168`** (#116): of the `7! = 5040` orderings of the seven points (`perms`, each a bijection, `perms_ok`), exactly
  **168** carry every line of the tree's Fano plane (`RH.Connect.Octavians.fanoLines`) to a line, and they are distinct.
  With `Fano.card_GL32` (`|GL(3, 𝔽₂)| = 168`) and `Fano.fano_is_pg22` (the plane is `PG(2, 2)`), `Aut(Fano) = GL(3, 2)` in
  order; the 168 non-associative triples (`RH.ThesisCh8.assoc_counts`) are a third count with the same value.
* **`weight_thirteen_zero`** (#107): every modular form of weight 13 for `SL₂(ℤ)` is zero (Mathlib's
  `ModularForm.levelOne_odd_weight_eq_zero`: `−I` acts by `(−1)^k`). A 26-dimensional even unimodular Euclidean lattice would
  have a theta series of weight 13; there is none, and `26 ≢ 0 (mod 8)` (`Cell.spin_ladder`). The chapter's "the clock enters
  the signature" at `d = 26` (the Lorentzian `II₂₅,₁`) is its reading.

**Triviality check.** `aut168` is a kernel count over the 5040 orderings, built by structural recursion (`ins`, `perms`);
`weight_thirteen_zero` is Mathlib's lemma at `k = 13`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open RH.Connect.Octavians

/-- The lists obtained by inserting `a` at each position. -/
def ins {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (ins a l).map (b :: ·)

/-- All orderings of a list, by insertion. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap (ins a)

/-- An ordering `σ` (point `i ↦ σ[i]`) carries every Fano line to a Fano line. -/
def preserves (σ : List (Fin 7)) : Bool :=
  fanoLines.all fun l => fanoLines.any fun m => (l.map fun i => σ.getD i.val 0).toFinset = m.toFinset

/-- The line-preserving orderings. -/
def autL : List (List (Fin 7)) := (perms (List.finRange 7)).filter preserves

/-- The 5040 orderings are bijections of the seven points. -/
theorem perms_ok : (perms (List.finRange 7)).length = 5040 ∧
    (perms (List.finRange 7)).all (fun σ => σ.Nodup && σ.length == 7) = true := by
  decide +kernel

/-- **`|Aut(Fano)| = 168`**: 168 distinct line-preserving bijections. -/
theorem aut168 : autL.length = 168 ∧ autL.Nodup := by decide +kernel

open scoped MatrixGroups in
/-- **`M₁₃(SL₂(ℤ)) = 0`.** -/
theorem weight_thirteen_zero (f : ModularForm 𝒮ℒ 13) : f = 0 :=
  ModularForm.levelOne_odd_weight_eq_zero (by decide) f

end RH.ThesisCh8.Sept
