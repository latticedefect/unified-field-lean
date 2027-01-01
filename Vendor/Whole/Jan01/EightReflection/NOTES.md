# EightReflection: the mirror of the average, E₈, and the two ways to four

Item 28 of `dag/plans/2026-12-31_emad_physics_list.md`. The question and the statement `closed_iff` (for `n > 4` the lattice is kept only at `n = 8`) are from github.com/emad-ii/physics, `Reflection/Return.lean`; his text was read as data.

## Searches
`search_tree.sh`, `find`, and `rg` over Vendor, docs, dag/plans, scripts, and parts of intake and Ports: half-spin, glue vector, all halves, all-ones, D8 plus, D₈⁺, D₈, half-sum, mirror / inversion about the mean or average, Householder, Grover, reflection in a root, two signs, doubling, "1, 2, 4, 8", even subsets, even forms, self-dual planes, pairs / planes across, complementary plane, Hurwitz unit. Storyboard `scripts/explainer/STORYBOARD_3B1B.md`: mirror, reflection, half, E₈; no beat with this map.

## What the tree had
* Reflections in roots, never in this one by name: `D16Rung.rootRefl`, `WittRoots.AutE8Coords.refl`, `ThesisCh6.GoldenEnergies.refl` (its simple root `½(1, −1⁶, 1)` is a half-spin root with other signs).
* The all-ones vector is in E₈: `EichlerRelation.Rank16Neighbours.ones_mem_e8` (another model), `ThesisCh8.mem_odd` (this one). `D₈ ∪ (D₈ + ½)`: `GoldenLadder.E8Cover`, `H4Fold`, `ThesisCh8.Closures.halves_not_designs`.
* The eight as three colours and time with signs: `ColourTime.eight`, `tri_frame`; triality's fixed planes: `RootTriangle.fixed_planes_are_time`, `planeRoots`.
* Only four: `CascadeBoxes.only_four`, `only_four_all`, `resp_zero`; `LeadJoins.across_iff`.
* 1, 2, 4, 8 as the numbers of squares whose counts multiply: `scripts/levelsview.py`, and as the doubling run `HurwitzShtuka.doubling_run`. No proved link to `keeps_iff`.
* Not found: the map itself, the isometry from four rows of two to `ColourTime.frame`, any comparison of the two ways to four.

## Findings
1. The mirror is kept at the widths dividing 8 (`keeps_iff`), and is the reflection in a root of E₈ at 8 (`mirror_eq`, `halves_root_iff`).
2. `(r + 1) · m = 8` is (three colours + time) · (two signs), through `split`: row sums go to sign +, row differences to sign −. The axes themselves do not go to the frame (`axis_not_frame`). Which row is time is a choice: the mirror treats the four rows alike. Of the 24 matchings of the rows of the two signs, four are compatible with the lattice
   (computed in Python), and the one used here matches time with time and each colour with itself.
3. The mirror's root is `planeRoots 1 = ½(time₊ + colours₊)`. It exchanges `time₊` and `node₊`, leaves every `−` alone, commutes with triality, keeps the glue class.
4. The two ways to four are independent tests (`independent`). The mirror alone also allows eight directions with one entry each; `m ≥ 2` is assumed there, and `m = 2` follows. The agreement is `8/2 = 2 + 2`.
5. Both hold on one carrier, the even sets of directions (`same_four`, from four directions on; `rows_*`): eight in four directions only, and there the sign is the way across.

## Verdict
The reflection, its root and the split are real joins. The agreement of the two fours is a coincidence of two counts as the arguments stand. The even sets are a structure in which one condition does both, but neither argument asks for them, and the rows there are pairs of even sets, not directions (`rows_eq_directions`).

## Left
* Whether the eight of a field with two entries and its first derivatives are the even sets of four directions for a reason (a map that commutes with the turns of space, not a matching of names). Not tried in Lean.
* The signs of the Hodge star are not in `rows`: across is taken as complement, and `3, 1` is written for the plane `1, 3` with its orientation in mind.
