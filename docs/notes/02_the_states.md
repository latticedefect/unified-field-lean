# 2. The states: Mordell, Witt, Niemeier

## Where it sits

The step of note 1 needs something to act on. At ranks 8, 16 and 24 this is the list. These are the rungs of the
ladder at and above the octavians: rank 8 is the octavians' own lattice `E8`, and at 16 and 24 the number systems
have stopped and the lattices go on.

## What it does for the picture

It turns "the Hecke operator of the tower at a prime" from a table into a matrix on actual lattices: 1 × 1 at rank 8,
2 × 2 at rank 16, 24 × 24 at rank 24. With it:

- the tables of ranks 8 and 16 are the genera of the actual lattices, every clause a theorem
  (`isGenusOfLattices_rank8`, `RH.PlaneJoins.isGenusOfLattices_rank16`);
- the walk between the two states of rank 16 has one vacuum and the gap `691 t(p)` at every prime, from Kneser's count
  and reciprocity alone (`massGap16_of_ward`);
- Leech's row of the step at 2 is counted from the lattice: 98280 steps return to Leech and 8292375 leave to the
  Golay lattice (`leech_row_count`, `leech_row_golay`);
- of the 24 states at rank 24 exactly one has no roots, and it is the only one whose packing is the densest
  (`niemeier_optimal_iff`).

## The statements

Every even unimodular lattice of rank 8 is `E8`; of rank 16 it is `E8 ⊕ E8` or `D16⁺`; of rank 24 it is exactly one
of 24 lattices, over `ℚ` and over `ℝ`.

```lean
theorem RH.WittEight.mordellRank8 {A : AddSubgroup (Fin 8 → ℚ)}
    (hint : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) (heven : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t)
    (hdual : ∀ x : Fin 8 → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A) :
    RH.D16Rung.IsIsom A RH.AbsoluteShtuka.e8

theorem RH.WittSixteen.wittRank16 : WittRank16

theorem RH.NiemeierClasses.niemeier (A : AddSubgroup V24) :
    GoodLatN A ↔ ∃! i : Fin 24, IsIsom A (classLat i)

theorem RH.NiemeierClasses.niemeierR (L : AddSubgroup (Fin 24 → ℝ)) :
    EvenUni L ↔ ∃! i : Fin 24, IsometricR L (realOf (classLat i))
```

Files: `Vendor/Whole/Dec24/WittEight/Mordell.lean`, `WittSixteen/Witt.lean`, `NiemeierClasses/NiemeierTheorem.lean`.

## How the proofs go, and how the hubs appear

Each has a theta half and a root half.

- **Theta half.** The theta series of the lattice with a harmonic weight is a cusp form of a weight in which there is
  none, so it vanishes. That makes the roots a spherical design, and every root sees the same number of roots
  (`design_of_goodLat`, `roots_eq_of_root`). This is hub 3: the theta series is a form on the table.
- **Root half.** The roots are classified by their diagrams. For this the tree proves that the connected positive
  definite simply-laced diagrams are `A_k`, `D_k`, `E₆`, `E₇`, `E₈`, for every number of nodes
  (`RH.WittRoots.classifyConnected`).
- **The 691.** Reciprocity at rank 16 is proved by double counting with no group order computed (`recip_lattices`).
  The gap of the walk is `691 t(p)`, and Siegel's mass for the two actual lattices is
  `691/277667181515243520000` (`mass_formula_rank16_value`). This is hub 1 at rank 16: the gap below the trivial root.

## What is ours and what is ported

The three classifications are classical (Mordell 1938, Witt 1941, Niemeier 1973). The Lean proofs are this project's,
except: the rootless case of Niemeier uses Math Inc's uniqueness of the Leech lattice, ported and used by name, and
the modularity of theta series uses the sphere-packing corpus. We know of no other Lean proof of these
classifications; that was checked against Mathlib at this pin and this tree only.

## Where it is not closed

- Above rank 24 there is no table of actual lattices. The tree's rank-`8k` table `photonGenus` is proved not to be the
  genus of any lattices (`photonGenus_not_genus`).
- At rank 16 the value of the gap in terms of `τ(p)` waits for one input, `CountCL`; that there is a gap does not.
- That the roots of a state are its charged particles, and Leech the vacuum with none, is claim 19 of the README, a
  reading.

## Axioms

`mordellRank8`, `wittRank16`, `niemeier`, `niemeierR`, `classifyConnected`, `niemeier_optimal_iff`,
`massGap16_of_ward`: each `[propext, Classical.choice, Quot.sound]`, printed 2026-12-25 at commit `ac703b521` by
`docs/notes/check/StepAndStates.lean` against the existing build.
