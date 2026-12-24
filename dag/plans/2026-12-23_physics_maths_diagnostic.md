# The dag read as physics and as mathematics (2026-12-23)

Tom, 2026-12-23: "Can you look at the main folder and do a bit of a diagnostic here", "i mean from a physicis and
mathemticatics", "dag".

**The question.** For each physics name in the dag: is the object defined by its own physical law (a measure, a metric, a
wave equation, a sum over spins), and is its link to the arithmetic a theorem, or a substitution of parameters?

**Method.**
- `dag/graph.jsonl` and `dag/routes.jsonl`, 23,800 statements, as regenerated at 15:36 today. Modules committed after that
  (`RootFill`, `KroneckerFill`, `ErhFill`, `FltInputs`, the later Dec23 folders) are not in the counts.
- Counts are by regular expression over namespaces, hypotheses and conclusions (scripts were run from a scratchpad, not
  filed). They are estimates of size, not a classification.
- The Lean was read at the definitions named below, each with its path.
- `dag/plans/2026-12-23_missing_joins.md` and `2026-12-23_priorities.md` were read in full. This file does not repeat
  them: they list which hypotheses are proved elsewhere and the order of work; this one asks what kind of object sits on
  the physics side.
- Not read: `dag/STATE.md` past its headings, `dag/ROUTES.md`, `dag/YM_MAP.md` past the lines quoted in `missing_joins`,
  `LIVE_PROOF.md`, the folders' `NOTES.md`, and the 17 files that name Kasner, Einstein, Wheeler–DeWitt or Klein–Gordon
  (listed in section 6).

## 1. Size

- 23,800 statements; 5 are open (`by sorry`); 5,533 have no binder at all.
- 2,051 statements carry at least one named proposition of the project as a hypothesis; 505 distinct propositions.
  - The two most carried are conditions on a test function, not open inputs: `RH.Thesis.IsWindow` (542 statements) and
    `RH.LevinsonStep.IsBump` (113).
  - The closed inputs most carried are the quaternion–modular bridge: `ModularCurve.KroneckerCongruence` (75) and the 25
    `RHIntake.FLTInputs.*` propositions (24 to 27 statements each). Then `RH.Thesis.Transfer.PFLevel` (27),
    `RH.Rank16Holonomy.CLSpectrum` (23), `RH.GluedGenus.WardBalanced16` (21), `RH.Rank16Holonomy.DeligneDelta` and
    `DeligneBound` (12 each), `RH.EsTower.EichlerCorrespondence` (9).
  - This agrees with `2026-12-23_priorities.md` Tier 3: the arithmetic stops at Deuring, Eichler–Shimura and
    Jacquet–Langlands, at Deligne for `Δ`, and at Siegel–Weil.
- 5,322 statements sit in a namespace with a physics name. By layer:
  - Yang–Mills, Wilson, gauge: 1,846 (205 with no binder);
  - billiard, Hartnoll, Turok, cosmology: 769 (105);
  - Kerr, horizon, black hole: 711 (101).

## 2. The dag has no physics axis

- `scripts/viewer.py` has 12 areas and 618 namespace prefixes. All 12 areas are number theory.
- Every physics namespace is filed under one of them: `RH.TransferOperator` and `RH.OneBox` (4D lattice gauge theory) under
  "Brandt, quaternion and Hecke"; `RH.ErgoTemp` under "Zeta and xi, analytic"; `YangMills` under "Hodge, Gram and
  Krein-Langer"; `RH.KerrComplexTime` under "Spectral: Connes, Berry-Keating, Ruelle".
- So neither the viewer nor the graph can show where physics meets arithmetic, or tell the three kinds below apart.

## 3. Kind A: the physics object is defined by its own law, and the join is a theorem

306 statements reach such an object through their definitions or proofs (Haar measures on `SU(N)`, the Wilson action, the
transfer operator, the billiard table and its waves, the Ising sum). 87 of them have an arithmetic object in the statement,
28 with no binder: `RH.BilliardBound` 57, `RH.ConnectRuelle` 7, `RH.HeckeLeeYang` 5, `YMCentre.Toy2D` 4, `RH.Ruelle` 4,
`RH.VitaliLeeYang` 3, `RH.BrandtSites` 2, `RH.YangMillsTheta` 2, `RH.Glue` 2, `RH.HartnollTurokVacuum` 1.

1. **Two-dimensional SU(2) lattice Yang–Mills on the torus is `ζ`.**
   - `YMCentre.Toy2D.torusZ` (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Toy2D/Torus.lean:63`) is
     `∫ p, torusWeight m n β tw p ∂(torusHaar m n)`: the lattice partition function on product Haar measure.
   - `RH.YangMillsTheta.squareLattice` (`Vendor/Whole/Dec22/YangMillsTheta/LatticeZeta.lean:25`) normalises it by the
     one-plaquette integral `Zβ`; `tendsto_square` proves its limit is `ymTorus t = ∑ₖ e^{−k(k+2)t}`.
   - `lattice_yangMills_zeta` (`LatticeZeta.lean:49`): the Mellin transform of `e^{−t} Z(t)` is `Γ(s) ζ(2s)`, and the
     renormalised transform vanishes in `0 < Re s < ½` only on `Re s = ¼`, by `RH.riemann_hypothesis`.
   - The same folder has genus `g` (`ymGenus`, `genusXi g s = Γ(s) ζ(2s + 2g − 2)`) and SU(3) (`su3Torus`, Casimir
     `(a² + b² + ab + 3a + 3b)/3`, against the Eisenstein norm `m² + mn + n²`).
   - As physics: this is the exactly solvable theory. The continuum partition function is the sum over representations
     `∑ (dim R)^{2−2g} e^{−t C₂(R)}`, and `ymGenus` is that formula. It has no propagating field, so it carries no gap
     question. The join is sound: a gauge theory's partition function is a theta series and its Mellin transform is `ζ`.
2. **The billiard at the singularity (Hartnoll–Yang).**
   - `RH.BilliardBound` has 695 statements. `Walls` (`Vendor/Whole/Dec21/BilliardBound/Table.lean:29`) is a wave vanishing on
     `x = 0`, `x = ½`, `x² + y² = 1`; `HeckeWave ψ s lam` is a wave with its Hecke data, with `coeff_decay`
     (`Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean:43`).
   - This is the one place where a wave equation of a gravitational system produces Hecke eigenvalues. 57 of the 87 joined
     statements are here.
   - 26 statements take `RH.BilliardBound.HeckeWave` as a hypothesis, and `priorities` items 11 and "Not to start" name what
     it rests on: the trace formula as `TraceData`, and Ramanujan–Petersson for the waves.
3. **Ising, Lee–Yang, Ruelle.** `RH.Ruelle.NSpinFull.isingZ`, with `RH.HeckeLeeYang`, `RH.VitaliLeeYang`, `RH.ConnectRuelle`:
   19 joined statements. Not read past the names.
4. **Four-dimensional SU(N) Wilson lattice gauge theory.**
   - `StatementsV3.wilsonAction` and `latticeHaar` (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/Statements.lean:270`).
   - `RH.TransferOperator.UniformGap N β` (`Vendor/Whole/Dec23/TransferOperator/LatticeGap.lean:248`): one spectral ratio
     `e^{−δ}` of the transfer operator for every side `L ≥ L₀`.
   - Proved: `uniformGap_small`, every `N`, `0 ≤ β ≤ 1/160` (`SmallCoupling.lean:269`). Elsewhere it is reduced to
     `RH.OneBox.SmallBox N β`, one box with defect below `1/80` (`Vendor/Whole/Dec23/OneBox/OneBox.lean:104`).
   - No statement here has an arithmetic object in it. `missing_joins` §3 says the same from `dag/YM_MAP.md` §8.8, and that
     the bridge to OpenAI's lattice law is set aside on Tom's word.

## 4. Kind B: an arithmetic statement under a physics name, linked by substitution

1. **Kerr.**
   - `RH.ErgoTemp` (`Vendor/Nov22/ErgoTemp.lean`) sets "the prime's Kerr hole" to `M = (p + 1)/4`, `a = √p/2`, and reads a
     Hecke value as `λ = 2√p c`.
   - `ergo_outside_iff_ramanujan` (`Theorems/Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan.lean:22`) is, in Lean,
     `((p+1)/4)² − (√p/2)² (λ/(2√p))² ≥ ((p+1)/4)² − (√p/2)² ↔ λ² ≤ 4p`. With the substitution undone it is
     `c² ≤ 1 ↔ λ² ≤ 4p`.
   - `RH.KerrOfRH.KerrPicture` (`Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean:34`) is a structure of propositions about the
     zeros of `ξ` and Hecke pairs (`pairs_within`, `heat_paid_by_turn`, `ramanujan_at`, `coin_pays`, …). `kerrPicture`
     proves it from `RH.riemann_hypothesis`. None of its 20 fields mentions a metric: its `zero_horizons_coincide` is
     `‖2^{−s}‖ = ‖2^{s−1}‖` at every nontrivial zero, and `zeros_confined` is `λ = p^s + p^{1−s}` real with `λ² ≤ 4p`.
   - The Kerr quantities used across the layer (`rp`, `rm`, `omegaH`, `area`, the surface gravity, the CFT temperatures)
     are their closed forms in `M` and `a`.
   - The metric itself came into the tree today: `RH.QueensKerr.kerr` (`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:35`),
     Boyer–Lindquist, as a definition. `ergo_totalCurvature` (`4π √(1 − (a/M)²)`) and `horizon_totalCurvature` (`4π`) are
     computed from it. `ergo_totalCurvature_hole` then substitutes: `4π √(λ² − 4q)/λ`.
   - Searched `ricci.?flat|vacuum einstein|einstein tensor|einsteinTensor|ricciTensor|christoffel` over `Vendor/`,
     `Theorems/`, `Definitions/`: three `QueensKerr` files, where the Christoffel symbols are those of the induced
     surface. No statement that `kerr` solves the vacuum equations was found there. `intake/` was not searched for it.
   - Searched `Vendor/` for a wave equation on the hole: `Teukolsky` 0 files, `Schrödinger` 0, `d'Alembert` 0,
     `Lagrangian` 0, `Klein–Gordon` 1.
   - So in the Lean, nothing yet makes a Hecke eigenvalue a frequency, a mode or a charge of a field on that metric. The
     link is the assignment of `M` and `a`. Read back, the assignment says the horizons are the halved roots of the
     Hecke quadratic `x² − λx + q`, and Ramanujan is the case of no real horizon (my reading of the two statements
     above, not a theorem of the tree).
2. **The `YangMills.*` namespaces at level 167.** `YangMills.HalfStepFamily` (`Definitions/Def_U64_LatticeClasses.lean:170`) is
   a table `count` with row sums `q + 1` and masses in detailed balance: its docstring says it is the Brandt matrix with
   Eichler's masses. `YangMills.Walk` (`Definitions/Def_U64_WalkEntropy.lean:104`) is a reversible Markov chain.
   `YangMills.TraceConcentration.Spectrum` is a finite list of nonnegative reals with a top. These are Brandt-graph
   spectral theory. No gauge field is in them.

## 5. Kind C: the Standard Model numbers are in the comments

- `intake/raw/thesis_lean_framework/Framework`: 239 files, 2,424 theorems; 1,221 are closed on one line by `sage`,
  `norm_num`, `decide`, `rfl`, `simp` or `omega`. Not built.
- `Brandt/WeakMixingAngles.lean` says in its header that `sin²θ_W = 34/147`, corrected to `0.23122`, and that "This file
  certifies the integer denominators/numerators"; the reading is "identification-grade" and the match to the measured
  value is "computation-grade (Sage)". Its theorems are `weinberg_denominator : 147 = 3 * 7 ^ 2`,
  `ckm_vcb_denominator : 1152 = 144 * 8`, and the like.
- `Brandt/QuarkSector.lean`: `down_backbone : 9 = 3 ^ 2`, `charm_backbone : 2495 = 50 ^ 2 - 5`.
- So the kernel checks the integer arithmetic. The claim that an integer is a mixing angle or a mass, and the comparison
  with the measured number, are not Lean statements. `missing_joins` §6 reached the same reading.

## 6. Diagnosis

- **Mathematics.** The arithmetic side is one connected theory at the depth of RH and GRH, kernel-checked, and it is clear
  where it stops (section 1). That is the strong half.
- **Physics.** It enters by its own definitions in four places (section 3). Three of them are joined to arithmetic by
  theorem: 2D Yang–Mills, the billiard, Lee–Yang. All three are systems whose partition function or wave is already an
  automorphic object. The fourth, 4D Yang–Mills, is real field theory and is joined to nothing arithmetic.
- **The largest physics-named layers are not yet physics in Lean.** Kerr (711 statements) is a dictionary by substitution,
  and the Standard Model layer is integers with the physics in prose.
- **What "unified" means in the Lean today.** Facts about `ζ` and Hecke eigenvalues are facts about the partition
  function of 2D gauge theory and the waves of the billiard. It does not yet say that a field equation in four dimensions
  forces an arithmetic object.

## 7. Where a physical law would enter, by kind

1. **Kerr, a law on the metric.** `kerr` is now a definition. A separated wave equation on it has regular singular points at
   the horizons, which the dictionary puts at the roots of the Hecke quadratic. A theorem relating its exponents there to
   `λ` and `q` would be the first Kerr statement of kind A. So would the vacuum equations for `kerr`.
2. **The billiard, from Einstein's equations.** Whether the Lean derives the Gauss map from the Kasner map, or starts at the
   table, is in the 17 unread files: `Dec18/TurokCmHartnollMp/{GeneralSeat, HartnollTurok, SelbergHalf, SheetSwap,
   TurokRecent}`, `Dec21/BilliardBound/{EnergyBound, Existence, Green, WaveDoor}`, `Dec22/HartnollAdelic/{CMEpochs,
   EpochErgo, LevyDilation, OneCharacter, ThermoHalf, VeiledBilliard, WaveCoeff}`, `Dec14/TensorPhysics/TensorPhysics`.
3. **The Standard Model, as statements.** Each number as a Lean definition from the Brandt object it is read off, and a
   theorem bounding its distance from the measured value, with the measured value an explicit argument.
4. **Four dimensions.** An arithmetic object in a statement about `StatementsV3.wilsonAction`. Set aside on Tom's word
   (`missing_joins` §3).
5. **The map.** A physics axis in `scripts/viewer.py`, with the kind (A, B, C) of each physics namespace, so the boundary
   is visible.

Nothing here is filed in `dag/backlog.tsv` or `dag/STATE.md`: no work was started.
