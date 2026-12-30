# The corner of the glued cells' lattice, 2026-12-29

*Speculative and exploratory: this is about the strength of light, and derives no value of `α`. Computed, not proved.* It goes with `Vendor/Whole/Dec29/SpinSlip/CellCorner.lean`.

`cells_u1.c` is a Metropolis run of light's angles on a lattice of four dimensions with ends joined.

- Build: `cc -O3 -ffast-math -march=native -o cells_u1 cells_u1.c -lm`
- Run: `./cells_u1 lat glue L b0 b1 nb warmup measured seed start`
  - `lat`: `0` the squares of the cubic lattice, `1` the triangles of `D₄` (32 for each point, as `corners_count` says)
  - `glue`: `0` one copy, `cos a`; `1` three copies glued at rest, `cos a + cos b + cos c + cos(a+b+c)` (`glued_eq`)
  - `start`: `0` in order, `1` not in order, `2` half and half

The strength seen from afar is what a weak even field through the whole lattice costs, for each unit of volume.

**Checks.** At `b = 20` the strength comes out as `b`, `2b`, `12b`, `24b` for the four cases, as `stiffness`, `triangles_even` and `cell_strength` say. One copy on cubes has its transition near `1.00` on small lattices and `1.01` on the larger, against the published `1.0111331(21)` (hep-lat/0210010).

| lattice | `βc` | bare `1/α` | from afar, free side |
|---|---|---|---|
| cubes, one copy | 1.01 | 12.7 | about 6 (published: about 5) |
| `D₄`, one copy | about 0.612 | 15.4 | about 6 |
| cubes, three glued | about 0.733 | 110 | 67 |
| **`D₄`, three glued: the tree's cells** | **0.4605 ± 0.0015** | **139 ± 0.5** | **79 ± 1** |

Needed at Planck's scale (one loop, the known particles): `55.5` for hypercharge, `105` for light. None fits.

**Not to be used:** runs whose `1/alpha_far` is far below zero, which have caught a turn of the field round the lattice (they start half or wholly out of order), and the values in the phase out of order, where it is zero up to noise. `results.txt` has every run.
