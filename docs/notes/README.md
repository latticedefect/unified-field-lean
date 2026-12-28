# Five places in one picture

Written 2026-12-25. These notes are not five separate results. They are five places in one picture, and each note says
first where its result sits and what it does there.

## The picture

The object is a lattice with one plane added, changed at one prime at a time.

- **The step.** The change at a prime `p` is Kneser's neighbour step. On the lattice with the plane it is a shear, a
  Lorentz boost of rapidity `log p`, and a shear. One statement, at every rank ([note 1](01_the_step.md)).
- **Four things recur wherever the step is read.**
  1. The quadratic `X² − λX + q`: its two roots are the Frobenius pair, and the two horizons of a hole.
  2. The rapidity `½ log q`: the boost's angle, the coupling, the temperature pair.
  3. The table `PGL₂(ℤ)\ℍ`: the half space over the lattice at rank 1, where the waves live.
  4. The inversion `u ↦ 1/u`, `s ↦ 1 − s`: it exchanges the two roots, the two horizons, the two sheets.
- **The ladder.** The same step runs over the integers, the Gaussian integers, the Hurwitz quaternions and the
  octavians, ranks 1, 2, 4, 8, with one Hecke eigenvalue `1 + p^{D/2 − 1}` at each
  (`RH.PictureJoins.ladder_hecke`). Above 8 the number systems stop and the lattices go on: ranks 16, 24.

## The five places

| note | place in the picture | headline theorems |
|---|---|---|
| [1. The step](01_the_step.md) | the centre | `RH.D16Rung.map_nbrIso` |
| [2. The states](02_the_states.md) | what the step acts on, at ranks 8, 16, 24 | `mordellRank8`, `wittRank16`, `niemeier`, `niemeierR`, `massGap16_of_ward` |
| [3. The gauge side](03_the_gauge_side.md) | the step's gap, read as a transfer operator | `uniformGap_fourteenth`, `wilson_area_strong_su` |
| [4. The table, the line, rung four](04_the_table_the_line_rung_four.md) | hubs 3 and 4, and the quaternion rung | `noEscape`, `hardy_zeta`, `jacobi_four_squares`, `eichler_link`, `dimGammaZeroTwo` |
| [5. The first object](05_the_first_object.md) | the inversion, run forwards until it produces something | `isCongruent_of_mod_eight` |
| [6. The corners](06_the_corners.md) | the quadratic as a symmetry of the torus: holes, Eichler's terms, Turok's universes, the SU(3) torus (added 2026-12-27) | `overExtremal_iff_hodge_locus`, `hodge_locus`, `turok_corners`, `su3_torus_end_zeta` |
| [7. Every state a curve](07_every_state_a_curve.md) | the quadratic as an elliptic curve: every Hodge class of every power is a product of divisors, the lattice of the Weil route is the cup product, and every state above the vacuum is a curve; Frobenius of an ordinary curve over `𝔽_q` is a corner, with Tate's theorem for its powers, and the Frey curve's corners are the odd primes off `rad(ABC)`; one Frobenius on every side; the hole is cohomology, the `Sym¹⁰` stalks and the legs at the good primes (added 2026-12-27, §9 and §10 2026-12-28) | `hodge_classes_generated_by_divisors_all`, `fft`, `Phi_mul`, `strictRoot_hodge`, `network_hodge`, `tate_ordinary`, `abc_frey_corners`, `deg_eq_normSq`, `lefschetz_tate_pow`, `sym10_model` |

## How the axioms were printed

On 2026-12-25, at commit `ac703b521`, the four files in [check/](check/) were run against the existing build of this
checkout. Each of the eighteen headline theorems printed `[propext, Classical.choice, Quot.sound]` and nothing else.

This is not a rebuild from a clean checkout. A clean clone has no build directory, and the import cone of these
theorems is most of the tree; for note 5 it includes the 14,697 modules of the port of OpenAI's rank proof. What the
check does show: the compiled theorems in this build use no axiom beyond Lean's three. The files that state the
eighteen theorems were identical to their committed versions when the check ran.

To run one check from the repository root:

```bash
sh scripts/lean_queue.sh docs/notes/check/StepAndStates.lean
```

```bash
sh scripts/lean_queue.sh docs/notes/check/GaugeSide.lean
```

```bash
sh scripts/lean_queue.sh docs/notes/check/TableLineRungFour.lean
```

```bash
sh scripts/lean_queue.sh docs/notes/check/FirstObject.lean
```

The last one loads OpenAI's port and took about three and a half minutes here; the others take seconds.

## Where the picture is not closed

Stated here once, and again in each note at the place it belongs.

- That the lattice with its step is *the* shtuka over `ℚ` is a definition we propose (`RH.GlobalShtuka.GlobalShtuka`).
  Nothing yet shows it does over `ℚ` what shtukas do over function fields.
- Several rows of the dictionary are the one quadratic of hub 1 written in two languages. They are identities. They
  become evidence only where a result on one side is used on the other, as in notes 3 and 5.
- Open, by name: the gap of Wilson's theory at weak coupling (`OneStepAbove`), Ramanujan's bound for the waves
  (`RamanujanPetersson`), the limit of the whole metric (`RootII`).
- The first and third of these stop at one wall: the coupling has to run with the scale (`side_ge_two`,
  `gap_closes`). For the second, the checks of the joins found that every form of the bound in the tree is the bound
  itself reworded; a proof needs an object not yet tied to a wave, and the symmetric square is the first step.
- These notes were written before I had read the joins record, `dag/plans/2026-12-23_missing_joins.md`, sections 9 to
  23. They were corrected from it the same day; the record is the fuller account of what has been stitched.
