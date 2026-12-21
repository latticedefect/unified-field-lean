# The slot cycle of Turyn's Leech lattice

Tom, 2026-12-20: "isn't that 24 then 3 E8s and the 2 is just transition point", then "Slot cycle on leechT".

**Lean:** `Vendor/Whole/Dec20/SlotCycle/SlotCycle.lean` (module `Vendor.Whole.Dec20.SlotCycle.SlotCycle`), in the namespace
`RH.Turyn` beside `RH.Turyn.leech_from_three_E8`. It has 8 theorems and 1 definition, all on the standard axioms
(`Axioms.lean` → `axioms.out`). Built with `lake build Vendor.Whole.Dec20.SlotCycle.SlotCycle`: 15 s, Turyn's closure
already built.

## What it says

`RH.Turyn.leechT` is `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}`. Here `A = had(E8)`, `B = w(A)` with
`w = s₅s₃s₁s₀`, and `A ∩ B = 2E8`.

- **The cycle.** `cyc3` is the slot cycle `(u, v, w) ↦ (v, w, u)` on three blocks, built from `RH.CodeLadder.blk` and
  `RH.Turyn.glue3`.
- **Order 3, an isometry.** `glue3_blk` and `cyc3_glue3` compute it on blocks; `cyc3_cube` gives order 3; `dot_cyc3`
  shows it keeps the dot product.
- **`2E8 ⊆ B`.** This is `two_mem_latB`, the companion of `RH.Turyn.two_mem_latA`. Its certificate is the kernel-checked
  matrix identity `KB_two`: `(s₅s₃s₁s₀ · KA) · KB = 2`.
- **Λ onto Λ.** `cyc3_mem_leechT` and `cyc3_mem_leechT_iff`. The cycled vector `(b + x, a + b + x, a + x)` is the Turyn
  vector of `a' = −b`, `b' = a − b`, `x' = x + 2b`, and `x' ∈ B` because `2b ∈ 2E8 ⊆ B`.

## Where it sits

On no route; nothing uses it. What it is worth, plainly:

- It is easy algebra: `Λ` is closed under rotating its slots because `2E8 ⊆ B`. A cyclic symmetry is what one expects of
  a Turyn-type glue.
- It says nothing about the 2. That `A ∩ B = 2E8` removes the roots is `RH.Turyn.leechT_min`, already in the tree.
- It is not the pattern of E8 = D₄ ⊕ D₄ one step down. There the three things are glue classes joining two copies of
  D₄; here they are the three copies themselves. The record has only the order-2 swap of the vector and spinor classes
  (`RH.HawkingPage.triality`), not a three-cycle of them.
- Lisi's (5.1) (`RH.LisiTriality.tri`) is a different order-3 element: it acts inside one E8.

## Not done

- **The code version.** On Golay (`RH.Turyn.turyn`), over `ZMod 2`, the witnesses are `a' = b`, `b' = a + b`, `x' = x`.
- **Lisi's triality on the slots.** Does `tri` on each slot (`tri ⊕ tri ⊕ tri`) preserve `A` and `B`? The two live in
  different E8 coordinates: `RH.GluedGenus.InE8Dbl` against `RH.OpenAIERH.Tensor.cA`.
- **No door.** These are joins.
