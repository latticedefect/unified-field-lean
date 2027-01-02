# Advanced folders compared: where a join was missing, 2027-01-02

Tom: "can you start to look and compare folders and lean and see where there are missing joins priority the advanced folders and results".

**Method.** The import lines of every folder under `Vendor/Whole`; the headers of the strongest folders that no other folder uses; then for each pair the two statements, a search of `Vendor/Whole`, `Theorems`, `Solutions`, `Definitions` for the names, and a check that no module reaches both sides. 60 folders from 23 December on are used by no other folder. Not every one of them was read: see the end.

## Closed today (join 1125, `Vendor/Whole/Jan02/FolderJoins/`)

| one side | the other | the theorem |
|---|---|---|
| `Dec23/FltInputs` Ramanujan at every prime level | `Jan01/Bottleneck` | `network_noBottleneck`, `every_level_sends_out` |
| `Dec31/CurvatureGap` Poincaré in every box | `Jan02/LogSobolev` one link | `poincare_slopes_every_box` |
| `Jan01/GLnSelberg` | `Nov01/PathsCasimir`, the equation of `Dec26/GeneratorSquare` | `maass_on_line`, `no_growing_wave` |
| `Jan02/PrimeClusters` | `Dec25/CongruentNumbers` | `congruent_clusters` |

## Open, best first

1. **[done, join 1130: `ramanujan_level`, `level_root`, `trees_level`, `level_sends_out`]** **Ramanujan's bound at every level `Lp`, not only at prime level.** `RH.JLEveryLevel.jl_every_level` carries each eigenvalue of the level-`L` network to `T_ℓ` on `S₂(Γ₀(Lp))`; `RH.FibreCount` has the matrix and its count at every level; the Weil polynomial of Frobenius on `J₀(q)` is in the tree for every `q` (`weil_jZero_of_flt`). To do: a `HalfStepFamily` on `ssPlaces p L` (row sums from `geomFibreCount`, balance from FLT's widths) with `Ramanujan`, for `ℓ ∤ Lp`. Then `every_level_root`, `trees_every_level` and `every_level_sends_out` hold at every level. It looks to need no hypothesis; not yet tried in Lean.
2. **Log-Sobolev for the whole slab, one constant for every volume**, `β < N²/40`. `logSobolev_link` is the one-link inequality with every boundary; `lipInfl_wilson` has the row sums below 1. Missing: the step from one link to all for the entropy (Zegarliński; Marton). Strong coupling only.
3. **Every cusp of rank two over every number field is a root at almost every place.** `RH.OpenAILanglands.satake_unit` (Satake roots of norm one, on OpenAI's statement) and `RH.PastExtremal.Step.Root`. `RH.OneTheory.everywhere` has only the waves over `ℚ`.
4. **The value of `L` at the centre for the Schwarzschild epoch.** `RH.GammaPeriods.epochPeriod_eq` with `TunnellCentralValue` at `n = 1`: `L(E, 1) = Ω/8 = (√π/4) e^(L′(χ₄, 0))`. Tunnell's formula is a named published statement. With `StrongBSD` the same number would give `#Ш = 1`, if the torsion, the local number at 2 and the period integral are supplied.
5. **The Eisenstein part of quantum unique ergodicity from the zeros.** `RH.CuspBridge.WaveRS.wave_pair` puts the zeros of a wave's own pair on the line; `symSqLineSmooth_iff_right` needs decay right of the line. Missing, and real analysis: a bound on `L(s, Sym² ψ_j)` uniform in the wave, and a lower bound at `s = 1`.
6. **The thermal state of the quantum lattice and its universes.** `RH.ThermalFlow.gravity_kms` has one thermal state at each temperature; `rootII_mixtures` has the finite mixtures of universes. Missing: states that are not pure, and mixtures that are not finite. Large.

## Looked at, and not a join

- `Dec31/WeilGap` and `Jan01/VolumeRoot`: both have something positive in each box and none in the limit. The first is the lowest value of a form, the second the distance from a vacuum to the next state. Nothing joins them.
- `Jan01/HorizonFluid` and `Jan01/CurveFluid`: both have a viscosity, `1/16π` and `(ℓ + 1)/#E(𝔽_ℓ)` times a mean. Nothing joins them.

## Not read

Read in full or by header and main statements: the folders named above and `ZerosBalance`, `NumberFieldBSD`, `SelbergQuarter`, `VarietyZeros`, `GammaPeriods`, `MixConverse`, `VacuumCensorship`, `HeckeLegs`, `TowerStitch`, `E8Level`, `KummerSheaf`, `StringStitch`. Of the other unused folders only the title was seen, among them `BubbleChain`, `CrystalMorph`, `FoldedLight`, `WeakMasses`, `WhichColour`, `NightSpace`. `ColourPoint`, `ColourRoot` and `PairWaves` were left alone: other sessions are writing them.

## Item 1, the statement (fixed 2027-01-02, before any Lean)

Tom: "Yes, prove it". `RH.FolderJoins.ramanujan_level`: for every prime `p`, every level `L ≥ 1` with `p ∤ L`, every place `A` of `ℚ̄` over `p`
and every prime `ℓ ≠ p` with `ℓ ∤ L`, there is a `YangMills.HalfStepFamily` on `ssPlaces p L κ` with `q = ℓ`, counts the transposed
`ssHeckeMatrixC p κ L ℓ`, masses `1/placeWidthChar p L`, and `Ramanujan`. No hypothesis.

Route: the proof of `RH.FLTRamanujan.Levels.ramanujan_every_level_vendored` with `J₀(Lp)` for `J₀(p)`. Each of its nineteen Fermat-tree inputs is
already stated at every level: the toric part (`L`, `Lp = L·p`, `p ∤ L`), Eichler–Shimura and the Weil polynomial on `J₀(N)` (`ℓ ∤ N`), the
two width statements (`M`, `ℓ ∤ M`, `p ∤ M`), the widths, principal divisors. Then `every_level_sends_out`, `trees_every_level` and
`every_level_root` at level `L`.
