import Vendor.Whole.Dec31.EdgeModes.Flip
import Definitions.Def_RH_Thesis_Framework_Brandt
import Definitions.Def_RH_Thesis_FLT167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The edge modes of the 167 network: `42 = 1 + 28 + 13`, and the flip splits the 13 as `7 + 6`

Thesis chapter 5, item 236 (`BrandtModule(167, 2)`, dimension `42 = 1 + 28 + 13`, with `±1` of multiplicities `(6, 7)` on the new
part).

**The network.** The fifteen supersingular `j`'s of 167 and their `Φ₂`-edges, the rows of `B₂(167)` (`B167`, the
`Φ₂`-correspondence, join 705). An edge of the level-2 structure is a curve with a subgroup of order 2, up to isomorphism, so the
double edge `1728 → j₁` (the automorphism `i` swaps its two subgroups) and the triple edge `0 → j₂` (`ζ₃` permutes its three)
count once: **`edges_are_B167`**, 42 edges. The flip `flp` sends an edge to its dual (`E → E/C` to `E/C → E`), the Fricke
involution `W₂` on `X₀(2)`. It fixes exactly two edges (**`flp_fixed`**): the loop at `j = 1728`, whose 2-isogeny `1 + i` is
its own dual up to a unit, and the loop at `j = 151 = 8000 mod 167`, the curve with `√−2`. The two loops at `j = 132`
(`(1 ± √−7)/2`) are swapped.

**`net167_split`** (from `RH.EdgeModes.EdgeData.flip_split`, the network being connected and not bipartite, **`net167_connected`**,
**`net167_nonBipartite`**):
* the old modes (pulled back from the fifteen curves along the two ends of an edge) have dimension `29 = 1 + 28`: the constants,
  and two copies of the fourteen cusp tones;
* the new modes have dimension **13**;
* on them the flip is `+1` on **7** and `−1` on **6**.

**What it teaches.** The thirteen new forms of level `334 = 2 · 167` are modes of the network's edges, not of its nodes, and the
sign of `W₂` on them is the parity of an edge mode under reversal. `7 = E − V` (22 unoriented edges, 15 curves) and
`6 = (E − f) − (V − 1)` with `f = 2` self-dual loops; the trace of `W₂` on the new part is `f − 1 = 1`. The two nodes where `2`
ramifies in the endomorphism ring (`ℤ[i]` at 1728, `ℤ[√−2]` at 8000) are the whole difference between the two signs.
Sage (12-31): `W₂` on the newforms of `S₂(Γ₀(334))` has characteristic polynomial `(x + 1)⁶(x − 1)⁷`, and `U₂ = −W₂` there,
`(x − 1)⁶(x + 1)⁷`, the thesis's `(6, 7)`; the flip on the network's new modes has the same `(x + 1)⁶(x − 1)⁷`.

**Not here.** The identification of these 42 edges with FLT's `ssPlaces 167 2 κ` and of the flip with FLT's `W₂`; the new modes
with the newforms (their dimensions agree, `RH.JLEveryLevel.split_334`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EdgeModes

open RH.Thesis.Framework.Brandt (B167)

/-- The source of each of the 42 edges. -/
def src : Fin 42 → Fin 15 := ![0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10,
  10, 10, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14]

/-- The target of each edge. -/
def tgt : Fin 42 → Fin 15 := ![0, 1, 0, 2, 3, 1, 9, 11, 1, 4, 6, 3, 5, 8, 4, 6, 10, 3, 5, 7, 6, 8, 13, 4, 7, 13, 2, 10, 12, 5,
  9, 14, 2, 9, 12, 12, 7, 8, 14, 10, 13, 14]

/-- The dual of each edge. -/
def flp : Fin 42 → Fin 42 := ![0, 2, 1, 5, 8, 3, 26, 32, 4, 11, 17, 9, 14, 23, 12, 18, 29, 10, 15, 20, 19, 24, 36, 13, 21, 37,
  6, 30, 33, 16, 27, 39, 7, 28, 35, 34, 22, 25, 40, 31, 38, 41]

theorem flp_invol : ∀ e, flp (flp e) = e := by decide

theorem flp_src : ∀ e, src (flp e) = tgt e := by decide

/-- **The 167 network with its flip.** -/
def net167 : EdgeData (Fin 42) (Fin 15) := ⟨src, tgt, flp, flp_invol, flp_src⟩

/-- **The edges are `B167`'s**, with the double edge `1728 → j₁` and the triple edge `0 → j₂` counted once. -/
theorem edges_are_B167 : ∀ i j : Fin 15, (Finset.univ.filter fun e => src e = i ∧ tgt e = j).card =
    if (i = 0 ∧ j = 1) ∨ (i = 11 ∧ j = 2) then 1 else (B167 i j).toNat := by decide

/-- **The flip fixes exactly the loops at `j = 1728` and `j = 151 = 8000`.** -/
theorem flp_fixed : (∀ e, flp e = e ↔ e = 0 ∨ e = 41) ∧ src 0 = 0 ∧ tgt 0 = 0 ∧ src 41 = 14 ∧ tgt 41 = 14 ∧
    RH.Thesis.FLT167.ssJ 0 = ⟨58, 0⟩ ∧ RH.Thesis.FLT167.ssJ 14 = ⟨151, 0⟩ ∧ (1728 : ZMod 167) = 58 ∧
    (8000 : ZMod 167) = 151 := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- A breadth-first tree of the network from `j = 1728`. -/
def parent : Fin 15 → Fin 15 := ![0, 0, 1, 1, 3, 4, 3, 6, 4, 2, 9, 2, 9, 7, 10]

def depth : Fin 15 → ℕ := ![0, 1, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 4, 5, 5]

/-- The tree edge into each node. -/
def treeEdge : Fin 15 → Fin 42 := ![0, 1, 3, 4, 9, 12, 10, 19, 13, 6, 27, 7, 28, 22, 31]

theorem tree_ok : ∀ j : Fin 15, j ≠ 0 →
    src (treeEdge j) = parent j ∧ tgt (treeEdge j) = j ∧ depth (parent j) < depth j := by decide

theorem tree_induction (P : Fin 15 → Prop) (h0 : P 0) (hstep : ∀ j, j ≠ 0 → P (parent j) → P j) : ∀ j, P j := by
  suffices h : ∀ n, ∀ j : Fin 15, depth j = n → P j from fun j => h _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    by_cases h : j = 0
    · subst h; exact h0
    · exact hstep j h (ih _ (hj ▸ (tree_ok j h).2.2) _ rfl)

theorem net167_connected : net167.Connected := by
  intro f hf
  have h : ∀ j, f j = f 0 := tree_induction _ rfl fun j hj ih => by
    obtain ⟨hs, ht, -⟩ := tree_ok j hj
    have := hf (treeEdge j)
    simp only [net167] at this
    rw [hs, ht] at this
    rw [← this, ih]
  intro v w
  rw [h v, h w]

theorem net167_nonBipartite : net167.NonBipartite := by
  intro f hf
  have h00 : f 0 = 0 := by
    have := hf 0
    simp only [net167] at this
    have e1 : src 0 = 0 := rfl
    have e2 : tgt 0 = 0 := rfl
    rw [e1, e2] at this
    linarith
  have h : ∀ j, f j = 0 := tree_induction _ h00 fun j hj ih => by
    obtain ⟨hs, ht, -⟩ := tree_ok j hj
    have := hf (treeEdge j)
    simp only [net167] at this
    rw [hs, ht, ih] at this
    linarith
  exact funext h

/-- Representatives of the 40 moved edges. -/
def Hrep : Finset (Fin 42) := {1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 19, 21, 22, 25, 27, 28, 31, 34, 38}

theorem Hrep_card : Hrep.card = 20 := by decide

theorem Hrep_disj : ∀ e ∈ Hrep, net167.ι e ∉ Hrep := by decide

theorem Hrep_cover : ∀ e, net167.ι e ≠ e → e ∈ Hrep ∨ net167.ι e ∈ Hrep := by decide

/-- **`42 = 29 + 13`, `29 = 1 + 28`, and the flip on the 13 new modes: `+1` on 7, `−1` on 6.** -/
theorem net167_split :
    Module.finrank ℝ net167.old = 29 ∧ Module.finrank ℝ net167.old = 1 + 2 * 14 ∧ Module.finrank ℝ net167.new = 13 ∧
      Module.finrank ℝ ↥(net167.new ⊓ net167.W 1) = 7 ∧ Module.finrank ℝ ↥(net167.new ⊓ net167.W (-1)) = 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := net167.flip_split net167_connected net167_nonBipartite Hrep Hrep_disj Hrep_cover
  simp only [Fintype.card_fin, Hrep_card] at h1 h2 h3 h4
  omega

end RH.EdgeModes
