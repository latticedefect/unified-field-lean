import Vendor.Whole.Dec24.WittSixteen.RootData

/-!
# WittRoots: the root side of Witt's classification in rank 16, the statements its parts meet in

`RH.D16Rung.WittRank16` splits into a theta side (`Vendor/Whole/Dec24/WittSixteen/`, another job:
`GoodLat A → RH.WittSixteen.RootData A`, so 480 roots) and this root side, which ends in
`witt_of_rootData : GoodLat A → RootData A → IsIsom A (latA H2) ∨ IsIsom A (latA d16Gen)` (Tom: "yes go after WittRank16").

The root side needs only the number 480. A connected positive-definite simply-laced diagram with `k ≤ 16` nodes is `A_k`,
`D_k`, `E₆`, `E₇` or `E₈`, whose lattices have `k(k+1)`, `2k(k−1)`, `72`, `126`, `240` roots; each is at most `30 k`, with
equality only for `E₈` and `D₁₆`. So a root system of rank at most 16 has at most `480` roots, and exactly `480` only for
`E₈ + E₈` and `D₁₆`. The parts:

* `ClassifyConnected` (file `Classify.lean`): the connected positive-definite diagrams on at most 16 nodes.
* `RootBound`, `RootBound480` (file `RootBound.lean`, from `ClassifyConnected`): the root counts.
* `SimpleSystem`, `SimpleRootsExist` (file `SimpleRoots.lean`): the simple roots of the roots of an integral lattice.
* the identification (file `Identify.lean`): an even unimodular lattice containing simple roots of type `E₈ + E₈` is
  `latA H2`, of type `D₁₆` is `latA d16Gen`.
* the join (file `RootSide.lean`, `witt_of_rootData`); `wittRank16` itself is joined in `WittSixteen/Witt.lean`.

This file needs Mathlib and `RootData` only.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix RH.WittSixteen

/-- A simply-laced diagram on `Fin k`: a symmetric, irreflexive adjacency. -/
structure Diagram (k : ℕ) where
  adj : Fin k → Fin k → Bool
  symm : ∀ i j, adj i j = adj j i
  irrefl : ∀ i, adj i i = false

namespace Diagram

variable {k : ℕ}

/-- The Cartan matrix `2I − A`. -/
def cartan (D : Diagram k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if i = j then 2 else if D.adj i j then -1 else 0

/-- Positive definite: `cᵀ (2I − A) c > 0` for every nonzero integer vector `c`. -/
def PosDef (D : Diagram k) : Prop := ∀ c : Fin k → ℤ, c ≠ 0 → 0 < c ⬝ᵥ (D.cartan *ᵥ c)

/-- Connected: any two nodes are joined by a path of edges. -/
def Connected (D : Diagram k) : Prop :=
  ∀ i j : Fin k, Relation.ReflTransGen (fun a b => D.adj a b = true) i j

/-- The roots of the diagram's lattice: the integer vectors of norm `2`. -/
def roots (D : Diagram k) : Set (Fin k → ℤ) := {c | c ⬝ᵥ (D.cartan *ᵥ c) = 2}

/-- Isomorphic diagrams: a relabelling of the nodes carries one adjacency to the other. -/
def Iso (D D' : Diagram k) : Prop := ∃ σ : Equiv.Perm (Fin k), ∀ i j, D.adj (σ i) (σ j) = D'.adj i j

/-- The diagram whose edges are the symmetrization of an irreflexive relation. -/
def ofRel (k : ℕ) (r : Fin k → Fin k → Bool) (hr : ∀ i, r i i = false) : Diagram k where
  adj i j := r i j || r j i
  symm i j := Bool.or_comm _ _
  irrefl i := by simp [hr i]

end Diagram

open Diagram

/-- `A_k`: the path `0 − 1 − ⋯ − (k−1)`. -/
def aDiag (k : ℕ) : Diagram k :=
  Diagram.ofRel k (fun i j => decide (i.val + 1 = j.val)) (fun i => by simp)

/-- `D_k`: the path `0 − ⋯ − (k−2)` and the node `k−1` joined to `k−3`. -/
def dDiag (k : ℕ) : Diagram k :=
  Diagram.ofRel k (fun i j => decide (i.val + 1 = j.val ∧ j.val + 2 ≤ k) || decide (i.val + 3 = k ∧ j.val + 1 = k))
    (fun i => by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)

/-- `E_k` (`E₆`, `E₇`, `E₈` for `k = 6, 7, 8`): the path `0 − ⋯ − (k−2)` and the node `k−1` joined to `2`. -/
def eDiag (k : ℕ) : Diagram k :=
  Diagram.ofRel k (fun i j => decide (i.val + 1 = j.val ∧ j.val + 2 ≤ k) || decide (i.val = 2 ∧ j.val + 1 = k ∧ 3 < k))
    (fun i => by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)

/-- The `E₈` relation on node numbers: the path `0 − ⋯ − 6` and `7` joined to `2`. -/
def e8Rel (a b : ℕ) : Bool := decide (a + 1 = b ∧ b ≤ 6) || decide (a = 2 ∧ b = 7)

/-- `E₈ + E₈`: `E₈` on the nodes `0, …, 7` and again on `8, …, 15`. -/
def e8e8 : Diagram 16 :=
  Diagram.ofRel 16
    (fun i j => (decide (i.val < 8 ∧ j.val < 8) && e8Rel i.val j.val) ||
      (decide (8 ≤ i.val ∧ 8 ≤ j.val) && e8Rel (i.val - 8) (j.val - 8)))
    (fun i => by simp [e8Rel]; omega)

/-! ## The statements the parts prove -/

/-- **ADE** (target of `Classify.lean`): a connected positive-definite diagram on `k ≤ 16` nodes is `A_k`, `D_k` (`k ≥ 4`)
or `E_k` (`k = 6, 7, 8`). -/
def ClassifyConnected : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 16 → ∀ D : Diagram k, D.Connected → D.PosDef →
    D.Iso (aDiag k) ∨ (4 ≤ k ∧ D.Iso (dDiag k)) ∨ ((k = 6 ∨ k = 7 ∨ k = 8) ∧ D.Iso (eDiag k))

/-- **The root bound** (target of `RootBound.lean`): a positive-definite diagram on `n ≤ 16` nodes has finitely many roots,
at most `30 n`. -/
def RootBound : Prop :=
  ∀ n : ℕ, n ≤ 16 → ∀ D : Diagram n, D.PosDef → D.roots.Finite ∧ D.roots.ncard ≤ 30 * n

/-- **The equality case** (target of `RootBound.lean`): a positive-definite diagram on 16 nodes with at least 480 roots is
`E₈ + E₈` or `D₁₆`. -/
def RootBound480 : Prop :=
  ∀ D : Diagram 16, D.PosDef → 480 ≤ D.roots.ncard → D.Iso e8e8 ∨ D.Iso (dDiag 16)

/-- **Simple roots** of the roots of a lattice of `ℚ¹⁶` (target of `SimpleRoots.lean`): linearly independent roots `α i`
with Gram matrix `2 (2I − A)` for a diagram `D`, every root an integer combination of them. -/
structure SimpleSystem (A : AddSubgroup (Fin 16 → ℚ)) where
  n : ℕ
  α : Fin n → Fin 16 → ℚ
  mem : ∀ i, α i ∈ rootsOf A
  D : Diagram n
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℚ)
  indep : LinearIndependent ℚ α
  span : ∀ r ∈ rootsOf A, ∃ c : Fin n → ℤ, r = ∑ i, (c i : ℚ) • α i

/-- **Simple roots exist** (target of `SimpleRoots.lean`) for every lattice with `x · y ∈ 2ℤ` and finitely many roots. -/
def SimpleRootsExist : Prop :=
  ∀ A : AddSubgroup (Fin 16 → ℚ), (∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → (rootsOf A).Finite →
    Nonempty (SimpleSystem A)

/-! ## Checks on the diagrams -/

/-- The edges `(i, j)`, `i < j`, of a diagram. -/
def Diagram.edges {k : ℕ} (D : Diagram k) : List (ℕ × ℕ) :=
  (List.finRange k).flatMap fun i => ((List.finRange k).filter fun j => decide (i < j) && D.adj i j).map fun j => (i.val, j.val)

theorem e8e8_edges : e8e8.edges = [(0, 1), (1, 2), (2, 3), (2, 7), (3, 4), (4, 5), (5, 6), (8, 9), (9, 10), (10, 11),
    (10, 15), (11, 12), (12, 13), (13, 14)] := by decide
theorem dDiag16_edges : (dDiag 16).edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
    (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (13, 15)] := by decide
theorem eDiag8_edges : (eDiag 8).edges = [(0, 1), (1, 2), (2, 3), (2, 7), (3, 4), (4, 5), (5, 6)] := by decide
theorem dDiag4_edges : (dDiag 4).edges = [(0, 1), (1, 2), (1, 3)] := by decide
theorem aDiag4_edges : (aDiag 4).edges = [(0, 1), (1, 2), (2, 3)] := by decide
theorem eDiag6_edges : (eDiag 6).edges = [(0, 1), (1, 2), (2, 3), (2, 5), (3, 4)] := by decide

end RH.WittRoots
