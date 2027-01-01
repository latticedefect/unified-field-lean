import Vendor.Whole.Dec31.RootTriangle.TrialityColours
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# The silent primes are the prime Coxeter numbers of the Niemeier lattices

Tom, 2026-12-31: "anything else you see search", then "Prove it".

The tree has the 24 even unimodular lattices of rank 24, the 23 Niemeier lattices and Leech, with their root systems, glue orders and Coxeter numbers
(`RH.Rank24Ladder.niemeier`; each lattice built, with its root system proved, in `Dec24/NiemeierClasses`, `all_classes_rootSystem`).

* **`prime_coxeter`**: a class of the table has a prime Coxeter number `h` exactly when `h` is one of `2, 3, 5, 7, 13`.
* **`prime_coxeter_classes`**: for each of these `h` there is one class, and its root system is `24/(h − 1)` copies of `A_{h−1}`:
  `A₁²⁴`, `A₂¹²`, `A₄⁶`, `A₆⁴`, `A₁₂²`, with glue orders `|M₂₄|`, `190080`, `240`, `24`, `4`.
* **`niemeier_silent`**: so for a prime `p` these are the same: the network at `p` has one node (no cusp form of weight 2); `p` is the Coxeter number
  of a Niemeier lattice.

**What it teaches.** Each block `A_{p−1}` is the ring `ℤ[ζ_p]`, and `24/(p − 1)` of them make rank `24`: the number is the one node's turns, Leech's rank
over `ℤ[ζ_p]` and the exponent of the eta quotient of `X₀(p)` (`turns_table`, `CyclotomicLattice.lean`). At `3` it is twelve hexagonal planes glued by
the ternary Golay code (`RH.NiemeierClasses.Glue`, class 21), what E₈ is with four planes and the tetracode (`TrialityPlanes.lean`).

**Not here.** That `A_{p−1}` is `ℤ[ζ_p]` with its trace form, and Leech's turns of orders `7` and `13`: literature. Why prime Coxeter numbers and silent levels
meet: both are `p − 1 ∣ 24` with a lattice of rank `24` made of `ℤ[ζ_p]`-blocks, stated here as the two lists agreeing.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RH.RootTriangle

open RH.Rank24Ladder RH.Rank24Ladder.RootComp

/-- **The prime Coxeter numbers of the table are `2, 3, 5, 7, 13`.** -/
theorem prime_coxeter :
    ((niemeier.map NiemeierClass.coxeter).filter Nat.Prime).toFinset = ({2, 3, 5, 7, 13} : Finset ℕ) := by
  decide

/-- **One class for each, made of `24/(h − 1)` copies of `A_{h−1}`.** -/
theorem prime_coxeter_classes :
    (niemeier.filter (fun L => L.coxeter.Prime)).map (fun L => (L.comps, L.glue)) =
      [([A 12, A 12], 4), ([A 6, A 6, A 6, A 6], 24), (List.replicate 6 (A 4), 240), (List.replicate 12 (A 2), 190080),
        (List.replicate 24 (A 1), 244823040)] ∧
      ∀ L ∈ niemeier.filter (fun L => L.coxeter.Prime),
        L.comps = List.replicate (24 / (L.coxeter - 1)) (A (L.coxeter - 1)) := by
  decide

/-- **Silent levels and prime Coxeter numbers are one list.** -/
theorem niemeier_silent (p : ℕ) [hp : Fact p.Prime] :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) = 0 ↔ ∃ L ∈ niemeier, L.coxeter = p := by
  have h := (one_node_tfae p (AlgebraicClosure (ZMod p))).out 1 4
  rw [h]
  constructor
  · intro hm
    have hm' : p ∈ ((niemeier.map NiemeierClass.coxeter).filter Nat.Prime).toFinset := by rw [prime_coxeter]; exact hm
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map] at hm'
    obtain ⟨⟨L, hL, rfl⟩, -⟩ := hm'
    exact ⟨L, hL, rfl⟩
  · rintro ⟨L, hL, rfl⟩
    rw [← prime_coxeter]
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨L, hL, rfl⟩, hp.out⟩

end RH.RootTriangle
