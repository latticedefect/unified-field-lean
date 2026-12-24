# x_icosian (2026-12-24): the icosian level at 31, 41, 61 is the computed one for every splitting, so its bound of Ramanujan and its gap hold there with no input; the operator at 3 joined to the Satake line, the tower at the inert prime 3, the gauge, chemical-potential, Hartnoll–Yang and Kerr readings, rotors, and the Yang–Mills gap statements

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

The brief is `intake/raw/plans_2026-12-23/stitch_review/briefs/x_icosian.json` (candidates X1-15, R2-16, X1-01, X1-07,
X1-12, R1-05 and the checker's notes). X1-15 and R2-16 are one result and are built once.

## Where the Lean is

Five modules in `Vendor/Whole/Dec24/IcosianStitch/`, namespace `RH.IcosianStitch`, 141 theorems:

* `Vendor.Whole.Dec24.IcosianStitch.ComputedLevels` (X1-15 = R2-16, the explicit levels)
* `Vendor.Whole.Dec24.IcosianStitch.Splittings` (R2-16 for every level with the given `φ`, by Skolem–Noether)
* `Vendor.Whole.Dec24.IcosianStitch.Satake` (X1-01 and the checker's 3-adic tower)
* `Vendor.Whole.Dec24.IcosianStitch.Readings` (X1-12 and R1-05)
* `Vendor.Whole.Dec24.IcosianStitch.Rotors` (X1-07)

`Vendor/Whole/Dec23/QueensKerr` is imported and not edited. Nothing is imported from `Ports/`.

## ComputedLevels: the generic family at 31, 41, 61 is fam31, fam41, fam61

* `ramanujan_of_equiv`: if `e : ι ≃ κ` keeps `q` and the counts of two half-step families and `F.mass i = c · G.mass (e i)`
  with `c > 0`, then `G.Ramanujan → F.Ramanujan`. It is the transfer from the computed tables to the orbit families.
* `mass_eq_of_row`: two families with the same counts along `e`, one row `k₀` of which has no zero count, have
  `F.mass i = F.mass (e⁻¹ k₀) / G.mass k₀ · G.mass (e i)` (from Eichler's balance of both).
* `mkLevel r a b …`: the `RH.QueensKerr.IcoLevel` with `φ ↦ r`, `i ↦ [[0, −1], [1, 0]]`, `j ↦ [[a, b], [b, −a]]`
  (`a² + b² = −1`), the level of `RH.QueensKerr.exists_fieldLevel` with the splitting chosen by hand (the checker's
  correction: `exists_fieldLevel` takes `(a, b)` from `CharP.sq_add_sq` and cannot be pinned). `mkLevel_red`: its
  reduction acts on vectors by the explicit `vmul r a b`.
* `pt`, `repv`, `pt_smul`, `pt_repv`, `eq_smul_repv`, `eq_smul_of_pt_eq`, `uni_iff`, `card_uni`: the point of `P¹(𝔽_p)` of a
  nonzero vector, its invariance under scalars, the representatives `(k, 1)` and `(1, 0)`, and `|Uni 𝔽_p| = p² − 1`.
* `lab_smul`, `cls_eq_rep`, `clsEquiv`: a table of labels on `P¹(𝔽_p)` that is invariant under the 120 units and reached
  from one representative per label gives a bijection of the classes `L.steps.Cls` (orbits of the units and scalars on
  `Uni 𝔽_p`) with the labels.
* `exists_equiv`: for a level over `𝔽_p` whose reduction acts by `vmul r a b`, a table `lv : RH.QueensKerr.Level` and a
  family `G` on `Fin n`, given the five finite checks (labels below `n`, invariance under the units, reach from the
  representatives, labels of the representatives, the ten neighbours of each representative counted as `G.count`), a
  row of `G` with no zero count, and `Σ G.mass = p + 1`: there is `e : L.steps.Cls ≃ Fin n` with
  `L.family.count i j = G.count (e i) (e j)` and `L.family.mass i = (p − 1) · G.mass (e i)`. It joins
  `RH.QueensKerr.IcoLevel.family` (IcosianLevels, by orbits at every level) to the tables of `RH.QueensKerr.Level`
  (IcosianHecke, computed on `P¹(𝔽_p)`).
* `level31`, `level41`, `level61`: `mkLevel` with the splittings of `lv31` (`φ ↦ 13`, `j = [[4, 13], [13, −4]]`), `lv41`
  (`7`, `[[0, 9], [9, 0]]`), `lv61` (`18`, `[[0, 11], [11, 0]]`). `check31`, `check41`, `check61`: the five checks for
  the cls/rep lists of `lv31`, `lv41`, `lv61` and the counts `fam31.count`, … , by `decide +kernel` over `ZMod p`.
* `family31`: `∃ e : level31.steps.Cls ≃ Fin 2`, counts `fam31.count (e i) (e j)`, masses `30 · fam31.mass (e i)`.
  `family41` (masses `40 ·`), `family61` (`Fin 3`, masses `60 ·`) likewise.
* `ramanujan_level31`, `ramanujan_level41`, `ramanujan_level61`: `levelP.family.Ramanujan`. They discharge the named input
  of `RH.QueensKerr.IcoLevel.gap` at these levels, from `RH.QueensKerr.ramanujan31`, `ramanujan41`, `ramanujan61`.
* `exists_level31` …: `∃ L : IcoLevel (ZMod 31), L.r = 13 ∧ L.family.Ramanujan`, the form of
  `RH.QueensKerr.levels_computed`.
* `gap_level31`, `gap_level41`, `gap_level61`: `RH.QueensKerr.IcoLevel.gap` at the level with no hypothesis: every matter
  eigenvalue is `6 cos θ` at a real angle and stays `(√9 − 1)² = 4` below the touch.
* `sqrt_nine`: `√9 = 3`.

## Splittings: every level with φ ↦ 13, 7, 18 (R2-16 as proposed)

The checker said R2-16's statement for an arbitrary `L : IcoLevel (ZMod 31)` with `L.r = 13` needs Skolem–Noether. It is
here, for any field with `2 ≠ 0`.

* `tw_left_i`, `tw_left_j`: in any ring, with `I² = J² = −1`, `IJ = K`, `JI = −K` and the same for `I', J', K'`, the
  intertwiner `P = X − I'XI − J'XJ − K'XK` has `I'P = PI` and `J'P = PJ`.
* `trace_zero`: `tr I = tr J = tr K = 0`. `exists_tw_ne_zero`: some `X` has `P ≠ 0` (the diagonal entries of
  `X ↦ P` on the four matrix units add up to `4`). `ker_line`, `no_common_eigen`, `det_ne_zero_of_intertwine`: a nonzero
  intertwiner is invertible, since `I` and `J` have no common eigenvector.
* `exists_conj`: any two splittings `B, B'` of `(−1, −1)` into `M₂(F)` have a unit `P` with `B'.i P = P B.i`,
  `B'.j P = P B.j` (Skolem–Noether for `M₂(F)`, `2 ≠ 0`).
* `red_mul_conj`: two levels with the same `r` and such a `P` have `L'.red q · P = P · L.red q` for every icosian `q`.
* `conj_mem`, `clsMap`, `exists_family_equiv`: conjugation by `P` carries the subgroup of units and scalars of one level to
  the other's, so `x ↦ P • x` gives `Ψ : L.steps.Cls ≃ L'.steps.Cls` with the same counts and the same masses.
* `exists_family_equiv_of_r`: two levels over a finite field with `2 ≠ 0` and the same `r` have the same family, class by
  class.
* `family31_of_r` (and 41, 61): every `L : IcoLevel (ZMod 31)` with `L.r = 13` has `e : L.steps.Cls ≃ Fin 2` with counts
  `fam31.count` and masses `30 · fam31.mass`.
* `ramanujan_of_r31`, `ramanujan_of_r41`, `ramanujan_of_r61`: `L.family.Ramanujan` for every such `L`;
  `levels_computed_ramanujan`: the three together, so every level that `RH.QueensKerr.levels_computed` produces has the
  bound. This discharges the named input of `IcoLevel.gap` at every such level (and is the conclusion that
  `RH.QueensKerr.ramanujan_of_curve` draws from Eichler–Shimura, at these levels without it).

## Satake: the line, and the tower at the inert prime 3 (X1-01, checker note 1)

* `lam_sq_le`, `abs_lam_le`: under `L.family.Ramanujan`, a matter eigenvalue of `RH.QueensKerr.IcoLevel.family` has
  `λ² ≤ 36` and `|λ| ≤ 6` (from `RH.HeckeTouch.cusp_sq_le_vendored`, the same statement as
  `RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored`, already in the closure of IcosianLevels).
* `satake_on_line'`: `RH.PinnedReading.satake_on_line` with `1 < q` in place of `q.Prime` (same proof).
* `icosian_satake`: under the bound, `heckePair 9 ρ = λ` gives `PairWithin 9 ρ ∧ ρ.re = 1/2`. It joins
  `RH.QueensKerr.IcoLevel.family` to `RH.BoundGivesHeat.PairWithin`, the predicate `rh_iff_pairsWithin` puts on ξ's zeros.
* `v5_eightyone`, `v5_nine`, `three_pow_full`, `three_pow_half`, `three_order` (`orderOf 3 = 4·5ⁿ` in `ZMod (5^{n+1})`),
  `three_inert` (no `3^k`, `0 < k < 2·5ⁿ`, is `±1`): `RH.IcosianTower.two_order` / `two_inert` for `3`.
* `layerNorm3 n = 9^{5ⁿ}`; `heckePair_pow`: `heckePair (N^m) ρ = dk (heckePair N ρ) N m` (the general form of
  `RH.TowerDilation.heckePair_layer`); `heckePair_layer3`: `heckePair (9^{5ⁿ}) ρ = dk (heckePair 9 ρ) 9 5ⁿ`.
* `rh_iff_tower3_pairsWithin`: `RiemannHypothesis ↔ ∀ ξ-zero u, ∀ n, PairWithin (9^{5ⁿ}) u`, the copy of
  `RH.TowerDilation.rh_iff_tower_pairsWithin` at the prime `3`.
* `icosian_tower_three`: under the bound, `(dk λ 9 5ⁿ)² ≤ 4 · 9^{5ⁿ}` (`RH.IcosianTower.dk_sq_le`).
  `icosian_layer_pairWithin`: a Satake exponent of `λ` has `PairWithin (9^{5ⁿ}) ρ` at every layer. It joins
  `IcoLevel.family` to the tower of `RH.IcosianTower` at `3`, as `tower_of_level_bound` does at `2`.
* `satake_level31`, `tower_level31` (and 41, 61): the same with `ramanujan_level31` …, no input.

## Readings: the gauge, chemical potential, Hartnoll–Yang and Kerr; the Yang–Mills gap statements (X1-12, R1-05)

Under `L.family.Ramanujan`, for a matter eigenvector of `IcoLevel.family` with eigenvalue `λ`:

* `abs_le_six`: `|λ| ≤ 6`.
* `icosian_weight`: `|λ| / (9 + 1) ≤ weight 1 (matchedCoupling 9)`; joins to `RH.YangMillsTheta.hecke_ratio_le_weight`.
* `icosian_imaginary`: `∃ θ, λ = 2√9 cosh(iθ)`; joins to `RH.ChemicalPotential.ramanujan_iff_imaginary`.
* `icosian_hy`: for `0 < x`, `9x < 1`, `0 < hyFactor 9 λ x < hyFactor 9 10 x`; joins to
  `RH.BilliardBound.hy_cusp_lt_photon`.
* `icosian_ergo`: `∃ θ, λ = 2√9 cos θ ∧ ∀ c, ((λ/4)² − (√9/2)² c² = 0 ↔ c² = cos² θ)`; joins `IcoLevel.gap` to
  `RH.QueensKerr.matter_ergosurfaces_meet_iff`.
* `icosian_kappa`: `L.family.kappa = 9/25`; `fam31_kappa`, `fam41_kappa`, `fam61_kappa`: the same for the computed
  families.
* `icosian_phase_stiffness`: `2/5 · var χ − 5/96 Σ c (χᵢ − χⱼ)⁴ ≤ phaseEnergy χ + total` for `|χᵢ − χⱼ| ≤ 1`
  (`YangMills.HalfStepFamily.phase_stiffness`).
* `icosian_hecke_form_le`: `10 ⟪u, Pu⟫ ≤ 6 ⟪u, u⟫` for `wsum u = 0` (`YangMills.HalfStepFamily.hecke_form_le`).
* `icosian_localized_moment_nonneg`: `0 ≤ familyPencil L.family (Σ_{k ≤ K} cₖ Tᵏ u)` for mass-zero `u`
  (`RH.IwasawaHconv.localized_moment_nonneg`).
* `icosian_classProfile_contracts`: for every `A : YangMills.FieldFamily L.family X`, the variance of the class profile
  after `k` half-steps is at most `(9/25)^k` times before (`YangMills.FieldFamily.classProfile_contracts`, the check the
  brief asked for).
* `phase_stiffness31/41/61`, `hecke_form_le31/41/61`, `localized_moment_nonneg31/41/61`, `classProfile_contracts31/41/61`:
  the four gap statements on `RH.QueensKerr.fam31`, `fam41`, `fam61` with `ramanujan31` …, as proposed in R1-05 (the
  contraction is `(9/25)^k`). Until now these statements were instantiated only at level 167.
* `phase_stiffness_level31/41/61`, `hecke_form_le_level31/41/61`, `localized_moment_nonneg_level31/41/61`,
  `classProfile_contracts_level31/41/61`, `readings_level31/41/61`: the same on the orbit families of `level31` …, with no
  input. So each of the four gap statements is stated on both the computed families and the orbit families.
* An instance: the classes of every icosian level are nonempty (the class of `(1, 0)`), needed by `phase_stiffness`.

## Rotors (X1-07)

* `family_rotor_zeros`: for any `YangMills.HalfStepFamily` on a finite type, `β ≥ 0`, `m + 2` components and a unit `e`, a zero
  `z` of `rotorZ (β · mass i · count i j) (z e)` has `Re z = 0`. Joins `RH.RotorLeeYang.leeYangRotors` to the families
  (symmetry is Eichler's balance).
* `family_rotor_decay`: for `m`, `β ≥ 0`, `q`, `Re z > 0` there are `A, μ > 0` such that every family with that `q` and every
  bound `M` on its masses has `‖ddlogZ (β · mass/M · count) …‖ ≤ A e^{−μd}` at graph distance `d`. Joins
  `RH.RotorLeeYang.rotorDecay` to the families (row sums at most `β(q + 1)` by Ward).
* `icosian_rotor_zeros`, `icosian_rotor_decay`: the same on `RH.QueensKerr.IcoLevel.family` of every level, one `A, μ` for
  all levels at once. No bound of Ramanujan is used.

## Not built, and why

* R1-05's `YangMills.two_place_form_ge` on the icosian families: it needs two Hecke operators on the same classes with
  the same masses. The tree has only the operator at `3` on the icosian classes (IcosianHecke, IcosianLevels); taking the
  same family twice is the degenerate instance and was not written.
* `RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan_vendored` (X1-01's plan) was not imported: `RH.HeckeTouch.cusp_sq_le_vendored`
  has the same statement and is already in the closure of IcosianLevels; FLTRamanujanLevels pulls in the FLT width inputs.
* Levels over `ZMod 31` with the other root `φ ↦ 19` (the other prime above 31), and likewise at 41 and 61, are not covered:
  the tables `lv31`, `lv41`, `lv61` are for `13`, `7`, `18`, and the Galois conjugation does not keep the icosian units.
* The checker's other notes (X1-04, X1-10, X1-02, X1-11, X1-05, X1-14, the FLT definitions) are other units' topics.

## Corrections after the check

The checker of the first build found four things, each corrected in place:

* `Rotors`: the module docstring named `RH.RotorLeeYang.hecke_rotor_zeros` and `hecke_rotor_decay` as stated "with weights
  at most `1`". In the Lean only the decay statement has `w ≤ 1`, and both unprimed forms take the theorem itself
  (`H : LeeYangRotors`, `H : RotorDecay`) as an input. The docstring now names the proved forms `hecke_rotor_zeros'` and
  `hecke_rotor_decay'` and says that only the decay one has `w ≤ 1`.
* `Readings`: the module docstring said all four gap statements were stated on both the computed families and the orbit
  families, but `localized_moment_nonneg` was only on `fam31/41/61` and `classProfile_contracts` only on the levels. The
  missing instances are now written: `localized_moment_nonneg_level31/41/61` and `classProfile_contracts31/41/61` (with
  `fam31_kappa`, `fam41_kappa`, `fam61_kappa`). The docstring now names which bound each set of instances uses.
* `ComputedLevels`: the module docstring's line for `exists_equiv` left out two hypotheses, the row of `G` with no zero count
  and `Σ G.mass = p + 1`. They are now in it.
* `Satake`: the docstring of `satake_on_line'` now says `1 < q` "in place of `q.Prime`".

## Memory, time, how to check

Imports alone (the union of all five files' imports, `scratch/Imports.lean`): peak 6974 MB, 28 s. The quick test
`scratch/T1.lean` timed `decide +kernel` on `vmul` over `ZMod 31` (32 points times 120 units) before the checks were
written. `lake build` of each module through the wrapper, after the corrections (Lean's build time, then the guard's peak):
Readings 11 s (7460 MB), Satake 12 s (6969 MB), Splittings 14 s (6996 MB), Rotors 12 s (6997 MB). ComputedLevels was rebuilt
the same way first (its peak was not captured on that run); `lake env lean` on it afterwards: 33 s, peak 8053 MB, the
kernel's checks at 31, 41, 61 included (the first build measured 8519 MB). `Axioms.lean` (written by
`scratch/mk_axioms.py ComputedLevels Satake Readings Rotors Splittings`): 18 s, 6975 MB; of the 141 theorems, 133 use
`propext`, `Classical.choice`, `Quot.sound`, one `propext` and `Quot.sound`, seven `propext` alone.
`sh scripts/forbidden-scan.sh` prints clean.

Check: `sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900 lake env lean intake/raw/plans_2026-12-24/x_icosian/Axioms.lean`
(output in `axioms.out`; every theorem shows at most `propext`, `Classical.choice`, `Quot.sound`).
