import Mathlib
import Vendor.Whole.Dec31.ThesisCh8.Tables
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.2.1: `E₈ ⊃ F₄ × G₂` at the level of characters, `248 = (52, 1) ⊕ (1, 14) ⊕ (26, 7)`

Tom, 2027-01-01: "work on the remaining open items", "search well". Work list item #51 (`open:e8-f4-g2-lean-rep`).

**Searched first.** No Tits construction, Albert algebra or `F₄ × G₂ ⊂ E₈` in the tree (`Jordan`, `Albert`, `Freudenthal`,
`Tits`, `triality algebra` over Vendor, Ports, intake, `.lake`); Tom's Framework has the dimension count only
(`E8DecompositionF4G2`, ported in `ThesisCh5`). The tree has `F₄` as a root system (`Dec30/ThesisCh8/F4`), the colour split
`E₈ ⊃ SU(3) × E₆` (`Dec30/ThesisCh8/Roots`, counted in `Counts`), and `Jan01/BoundaryPoisson/F4Reflections` reading the
`26` as the 24 short roots and `0` twice.

**The construction.** `G₂ ⊃ SU(3)` share a maximal torus: the colour plane `P` of the `A₂` roots (`projG`, the orthogonal
projection onto `P`, times 3). `F₄ ⊂ E₆` is the part fixed by the diagram automorphism `σ` of `E₆` (Sage: the nontrivial
symmetry of the Dynkin diagram of the 72 neutral roots, extended by the identity on `P`); its torus is the `σ`-fixed part of
`P^⊥`, and `projF = 4 · ½(1 + σ)` on `P^⊥`. A weight of `E₈`'s adjoint restricts to the torus of `F₄ × G₂` as
`(projF x, projG x)`: the 240 roots and 8 zero weights.

**What is proved here** (kernel, on the 240 roots of `Tables.e8List`, which `Tables.e8_eq` proves are `e8RootsDbl`).
* **`phiF_root_system`**: the images of the 72 `E₆` roots under `projF` are 48 vectors (`phiF`), two lengths with norms in
  ratio 2 (24 long, 24 short), integer Cartan numbers, closed under every reflection: a reduced root system of rank 4 with 48
  roots and length ratio `√2`, `F₄`.
* **`phiG_root_system`**: the images of the colour roots and of the coloured matter roots under `projG` are 12 vectors
  (`phiG`), norms in ratio 3 (6 long, the `A₂` roots; 6 short, the weights of `3 ⊕ 3̄`), integer Cartan numbers, closed
  under reflections: `G₂`.
* **`branching`**: the list of `(projF x, projG x)` over the 240 roots, with the 8 zero weights, is exactly
  `Φ(F₄) × 0 + 4·0 + 0 × Φ(G₂) + 2·0 + (short(F₄) + 2·0) × (short(G₂) + 0)`: the weights of `(52, 1) ⊕ (1, 14) ⊕ (26, 7)`
  up to order (`List.Perm`, equal multisets; the `26` of `F₄` has weights its 24 short roots and `0` twice, the `7` of `G₂` its 6 short roots and `0`). Since a
  representation of a compact connected group is determined by its character on a maximal torus, this is the branching
  rule at the level of characters.

**What it teaches.** The matter `26` of §8.2.2 is, weight by weight, the short roots of `F₄` and two neutral states, and it
comes from the `27` of `E₆` in the colour split: `27 → 26 + 1` under `σ`. The gauge `14` of `G₂` is the colour `8` with the
`3 ⊕ 3̄` of matter weights: `SU(3) ⊂ G₂` adds exactly the short roots. So the chapter's `E₈ = F₄ × G₂` and its
`E₈ ⊃ SU(3) × E₆` are one split read twice.

**Not proved here.** The subgroup `F₄ × G₂ ⊂ E₈` itself (the Tits construction `e₈ = der 𝕆 ⊕ der J₃(𝕆) ⊕ Im 𝕆 ⊗ J₃(𝕆)₀`),
only its torus and the character identity.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix

/-- `4 · ½(1 + σ)` on `P^⊥`: the projection to the torus of `F₄` (Sage). -/
def projFm : Matrix (Fin 8) (Fin 8) ℤ := !![1, 1, 1, 0, 1, 0, 0, 0; 1, 1, 1, 0, 1, 0, 0, 0; 1, 1, 1, 0, 1, 0, 0, 0; 0, 0, 0, 3, 0, 1, 1, -1; 1, 1, 1, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 3, -1, 1; 0, 0, 0, 1, 0, -1, 3, 1; 0, 0, 0, -1, 0, 1, 1, 3]
/-- `3 ×` the orthogonal projection onto the colour plane `P`, the torus of `SU(3) ⊂ G₂`. -/
def projGm : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, -1, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; -1, -1, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]

def projF (x : Fin 8 → ℤ) : Fin 8 → ℤ := projFm *ᵥ x
def projG (x : Fin 8 → ℤ) : Fin 8 → ℤ := projGm *ᵥ x

/-- The 48 roots of `F₄`, the 12 of `G₂`, and their short roots (coordinates scaled by 4 and 3). -/
def phiF : List (Fin 8 → ℤ) := [![-4, -4, -4, -4, -4, -4, -4, -4], ![-4, -4, -4, -4, -4, -4, 4, 4], ![-4, -4, -4, -4, -4, 4, -4, 4], ![-4, -4, -4, 0, -4, 0, 0, 0], ![-4, -4, -4, 4, -4, -4, 4, -4], ![-4, -4, -4, 4, -4, 4, -4, -4], ![-4, -4, -4, 4, -4, 4, 4, 4], ![-2, -2, -2, -6, -2, -2, -2, 2], ![-2, -2, -2, -2, -2, -6, 2, -2], ![-2, -2, -2, -2, -2, 2, -6, -2], ![-2, -2, -2, -2, -2, 2, 2, 6], ![-2, -2, -2, 2, -2, -2, -2, -6], ![-2, -2, -2, 2, -2, -2, 6, 2], ![-2, -2, -2, 2, -2, 6, -2, 2], ![-2, -2, -2, 6, -2, 2, 2, -2], ![0, 0, 0, -8, 0, -8, 0, 0], ![0, 0, 0, -8, 0, 0, -8, 0], ![0, 0, 0, -8, 0, 0, 0, 8], ![0, 0, 0, -4, 0, -4, -4, -4], ![0, 0, 0, -4, 0, -4, 4, 4], ![0, 0, 0, -4, 0, 4, -4, 4], ![0, 0, 0, 0, 0, -8, 0, -8], ![0, 0, 0, 0, 0, -8, 8, 0], ![0, 0, 0, 0, 0, 0, -8, -8], ![0, 0, 0, 0, 0, 0, 8, 8], ![0, 0, 0, 0, 0, 8, -8, 0], ![0, 0, 0, 0, 0, 8, 0, 8], ![0, 0, 0, 4, 0, -4, 4, -4], ![0, 0, 0, 4, 0, 4, -4, -4], ![0, 0, 0, 4, 0, 4, 4, 4], ![0, 0, 0, 8, 0, 0, 0, -8], ![0, 0, 0, 8, 0, 0, 8, 0], ![0, 0, 0, 8, 0, 8, 0, 0], ![2, 2, 2, -6, 2, -2, -2, 2], ![2, 2, 2, -2, 2, -6, 2, -2], ![2, 2, 2, -2, 2, 2, -6, -2], ![2, 2, 2, -2, 2, 2, 2, 6], ![2, 2, 2, 2, 2, -2, -2, -6], ![2, 2, 2, 2, 2, -2, 6, 2], ![2, 2, 2, 2, 2, 6, -2, 2], ![2, 2, 2, 6, 2, 2, 2, -2], ![4, 4, 4, -4, 4, -4, -4, -4], ![4, 4, 4, -4, 4, -4, 4, 4], ![4, 4, 4, -4, 4, 4, -4, 4], ![4, 4, 4, 0, 4, 0, 0, 0], ![4, 4, 4, 4, 4, -4, 4, -4], ![4, 4, 4, 4, 4, 4, -4, -4], ![4, 4, 4, 4, 4, 4, 4, 4]]
def phiG : List (Fin 8 → ℤ) := [![-6, 0, 6, 0, 0, 0, 0, 0], ![-6, 6, 0, 0, 0, 0, 0, 0], ![-4, 2, 2, 0, 0, 0, 0, 0], ![-2, -2, 4, 0, 0, 0, 0, 0], ![-2, 4, -2, 0, 0, 0, 0, 0], ![0, -6, 6, 0, 0, 0, 0, 0], ![0, 6, -6, 0, 0, 0, 0, 0], ![2, -4, 2, 0, 0, 0, 0, 0], ![2, 2, -4, 0, 0, 0, 0, 0], ![4, -2, -2, 0, 0, 0, 0, 0], ![6, -6, 0, 0, 0, 0, 0, 0], ![6, 0, -6, 0, 0, 0, 0, 0]]
def shortF : List (Fin 8 → ℤ) := [![-4, -4, -4, 0, -4, 0, 0, 0], ![-2, -2, -2, -6, -2, -2, -2, 2], ![-2, -2, -2, -2, -2, -6, 2, -2], ![-2, -2, -2, -2, -2, 2, -6, -2], ![-2, -2, -2, -2, -2, 2, 2, 6], ![-2, -2, -2, 2, -2, -2, -2, -6], ![-2, -2, -2, 2, -2, -2, 6, 2], ![-2, -2, -2, 2, -2, 6, -2, 2], ![-2, -2, -2, 6, -2, 2, 2, -2], ![0, 0, 0, -4, 0, -4, -4, -4], ![0, 0, 0, -4, 0, -4, 4, 4], ![0, 0, 0, -4, 0, 4, -4, 4], ![0, 0, 0, 4, 0, -4, 4, -4], ![0, 0, 0, 4, 0, 4, -4, -4], ![0, 0, 0, 4, 0, 4, 4, 4], ![2, 2, 2, -6, 2, -2, -2, 2], ![2, 2, 2, -2, 2, -6, 2, -2], ![2, 2, 2, -2, 2, 2, -6, -2], ![2, 2, 2, -2, 2, 2, 2, 6], ![2, 2, 2, 2, 2, -2, -2, -6], ![2, 2, 2, 2, 2, -2, 6, 2], ![2, 2, 2, 2, 2, 6, -2, 2], ![2, 2, 2, 6, 2, 2, 2, -2], ![4, 4, 4, 0, 4, 0, 0, 0]]
def shortG : List (Fin 8 → ℤ) := [![-4, 2, 2, 0, 0, 0, 0, 0], ![-2, -2, 4, 0, 0, 0, 0, 0], ![-2, 4, -2, 0, 0, 0, 0, 0], ![2, -4, 2, 0, 0, 0, 0, 0], ![2, 2, -4, 0, 0, 0, 0, 0], ![4, -2, -2, 0, 0, 0, 0, 0]]

def zero8 : Fin 8 → ℤ := fun _ => 0
def nrm8 (x : Fin 8 → ℤ) : ℤ := ∑ i, x i ^ 2

/-- The neutral (`E₆`) roots and the coloured ones, on the written-out list. -/
def isNeutral (x : Fin 8 → ℤ) : Bool := decide (x 0 = x 1 ∧ x 1 = x 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **`Φ(F₄)`**: the image of the `E₆` roots, 48 vectors, two norms in ratio 2, a root system. -/
theorem phiF_root_system :
    ((e8List.filter isNeutral).map projF).toFinset = phiF.toFinset ∧ phiF.length = 48 ∧ phiF.Nodup ∧
    (phiF.filter fun a => nrm8 a = 2 * nrm8 (shortF.headD zero8)).length = 24 ∧ shortF.length = 24 ∧
    (∀ a ∈ shortF, a ∈ phiF ∧ nrm8 a = nrm8 (shortF.headD zero8)) ∧
    ∀ a ∈ phiF, ∀ b ∈ phiF, (2 * dotE a b) % nrm8 b = 0 ∧ (fun i => a i - (2 * dotE a b / nrm8 b) * b i) ∈ phiF := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **`Φ(G₂)`**: the colour roots and the matter weights, 12 vectors, norms in ratio 3, a root system. -/
theorem phiG_root_system :
    ((e8List.map projG).filter fun v => v ≠ zero8).toFinset = phiG.toFinset ∧ phiG.length = 12 ∧ phiG.Nodup ∧
    shortG.length = 6 ∧ (∀ a ∈ shortG, a ∈ phiG) ∧
    (∀ a ∈ phiG, a ∉ shortG → nrm8 a = 3 * nrm8 (shortG.headD zero8)) ∧
    ∀ a ∈ phiG, ∀ b ∈ phiG, (2 * dotE a b) % nrm8 b = 0 ∧ (fun i => a i - (2 * dotE a b / nrm8 b) * b i) ∈ phiG := by
  decide +kernel

/-- The weights of `(52, 1) ⊕ (1, 14) ⊕ (26, 7)` on the torus of `F₄ × G₂`. -/
def weights248 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  phiF.map (fun a => (a, zero8)) ++ List.replicate 4 (zero8, zero8) ++
  phiG.map (fun b => (zero8, b)) ++ List.replicate 2 (zero8, zero8) ++
  (shortF ++ [zero8, zero8]).flatMap (fun a => (shortG ++ [zero8]).map fun b => (a, b))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **The branching `248 = (52, 1) ⊕ (1, 14) ⊕ (26, 7)`, at the level of characters.** -/
theorem branching :
    ((e8List.map fun x => (projF x, projG x)) ++ List.replicate 8 (zero8, zero8)).Perm weights248 ∧
    weights248.length = 248 := by
  decide +kernel

end RH.ThesisCh8.Sept
