# LIVE PROOF

> **What we are proving now** (Tom, 2026-12-24: "its physics and qunatum gravity we are proving maybe YM gap", "Rebuild
> it"). RH, GRH and BSD are proved, so they are inputs here, not targets. This page is the live proof of the two targets, written as
> RH's live path was: the target statement, then each link from what is proved to it, with its Lean name if proved and what it
> needs if open.
> - §1: quantum gravity at one point of space (Root I, Hartnoll–Yang as a theorem).
> - §2: the Yang–Mills mass gap.
> - §3: quantum gravity for the whole metric (Root II), and where the two targets meet.
> - §4: the proved inputs, each with what it feeds; the standing facts; the arithmetic that is left.
> - §5: the register of negatives, tests and corrections, by date. History: read a status in §§1–4, never there.
>
> **How to read a status** (2026-12-30; Tom: "live proof is likely very very stale and poisioning the agents", "we need to look at what we have an update things").
> The statuses in force are the list just below and the tables of §§1–4. §5 is a dated record: an "open", "left" or "still" there was true on its date only. A status is one of four.
> - **Proved**: a theorem of this tree on the three standard axioms.
> - **Proved, accepted Lean**: the input is a statement copied from a Lean proof that an outside check accepted and that is not built here (constantterm/gln, OpenAI). It is proved, and so is what rests on it.
> - **Proved on a published theorem**: the input is published and not yet in Lean (Lindenstrauss; Chenevier and Lannes for the rank-16 count `CountCL`). Selberg's even cusp forms are proved here, with no hypothesis: counted, `≥ cT² − C T log T` below `T`
>   (`RH.WaveSystem.TrackL4.even_cusp_count`, `cusp_infinite`), and even Hecke–Maaß waves exist (`RH.WaveSystem.Bump.even_waves`, 12-30).
> - **Open**: nothing in the tree, in accepted Lean or in print covers it.
>
> When a theorem closes or widens something, its row in §§1–4 and the list below change the same day. An entry in §5 alone leaves the tables wrong; that is how this page went stale.
>
> **Where it stands** (every open item and every range looked up in the Lean on 2026-12-30).
> - **Root I is a theorem**, `RH.GravityLaw.Root.RootI`: 45 clauses, no hypothesis (§1). Of the eight fields of `RH.GravityLaw.Root.OpenInputs`:
>   - proved here: `WaveEdge` (`RH.GravityLaw.Root.waveEdge`), `NoEscape` (`RH.GravityLaw.NoEscapeProof.noEscape`), `SymSqEntire` (`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`);
>   - proved, accepted Lean: `RamanujanPetersson` and `WaveZerosOnLine`, from constantterm/gln (`RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`);
>   - proved on a published theorem: `LimitsAreArea` (Lindenstrauss);
>   - proved here, 2026-12-30: `ContinuumCore T`, for every `T`, no hypothesis (`RH.GravityLaw.FreeString.continuumCore`). What survives in the limit is light: one massless free field (§1);
>   - **open**: `RootII`, and of its two halves the first is a theorem (`circleExistence`), so what is open is the quantised Gowdy wave map (`rootII_iff`, `rootIIRen_iff`).
>
>   So Root I's own four inputs (`RootIInputs`) come down to one, `LimitsAreArea` (`RH.GravityLaw.FreeString.rootIInputs_iff_area`).
> - **The Yang–Mills gap is proved on the four-dimensional lattice, the same in every large volume**, and the one box with it: SU(2) at `β ≤ 11/25`, SU(3) at `β < 9/40` and every SU(N), `N ≥ 4`, at `β < N²/40`
>   (`RH.CurvatureGap.gap_ranges`, 2026-12-31, no hypothesis; SU(2) is `RH.PatchWide.uniformGap_wide`). To the same ends the boxes' partition functions have no zeros near the real couplings (`noZeros_ranges`). Every SU(N), `N ≥ 2`, has Wilson's area law at `β < N²/24`
>   (`wilson_loop_area`; Cao, Nissim and Sheffield's theorem of 2025, here in Lean). **Open**: weak coupling, `SmallBox N β` at large `β` (§2, link 5), and its transport to the continuum (link 6).
> - **Root II is a theorem: `RH.GravityLaw.EinsteinLimit.rootIIJoint`** (2026-12-31, no hypothesis, standard axioms; the target `RootIIJoint` as Tom adopted it on 2026-12-30, "Adopt it"), for the metrics with one direction of dependence, with `ħ → 0` and the number of points growing together. Three demands: (1) enough
>   points, `N ħ ≥ ħ^(−α)` for some `α > 0`; (2) every Gowdy solution of Einstein's vacuum equations in the table is followed by unit states of bounded energy; (3) such states follow nothing except solutions of the field
>   equations for `P` and `P'`. **All three are proved**: (1) with `α = 1/49`, (2) `everySolution_rate`, (3) `onlySolutions_rate` (§3). Not in it: the momentum constraint (`follows_nonzero_flux`), so a metric that is followed need not be a
>   vacuum metric; a fixed `ħ`; metrics that touch the walls of the table; metrics with no symmetry.
> - **With the momentum constraint as a condition on the states the lattice gives all of Einstein's vacuum equations: `RH.GravityLaw.EinsteinLimit.rootIIVacuum`** (2026-12-31, no hypothesis, standard axioms): unit states of bounded energy, whose energy above the lowest tends to that of the metric's waves and whose total momentum round the circle tends to zero (`FollowsVacuum`), follow every Gowdy vacuum metric in the table; and what such states follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations (§3).
> - **Its earlier forms stay in the tree, open:** `RH.GravityLaw.Root.RootII`, with the points taken to infinity first, at a fixed `ħ`. Its check found three defects in the statement (§3); `RootIIRen` repairs all
>   three and is implied by `RootII'` and by the window statement (`rootII_ladder`). Its finite-lattice parts are theorems.
>   **The theorem behind the target** (2026-12-30, `RH.GravityLaw.EinsteinLimit.einstein_limit_rate`, no hypothesis): the lattice of quantum tables with Planck's constant `ħ`, not renormalised, on `⌈ħ^(−1/49)⌉ + 1` points
>   follows every Gowdy solution of Einstein's vacuum equations while its points stay in one copy of the table. It does not know the momentum constraint (`follows_nonzero_flux`; §3), which is a condition on the states (`rootIIVacuum`).
> - **The open list of the two targets is therefore two, both of Yang–Mills**: the gap at weak coupling, and its transport along OpenAI's family.
> - **Inputs** (§4): RH, GRH, ERH; BSD's rank statement, and its leading coefficient in OpenAI's Lean; Ramanujan at every prime level; Ogg's theorem; the Weil conjectures in every dimension; `GL_n` in
>   constantterm/gln; the even unimodular lattices at ranks 8, 16 and 24; the sphere-packing constants in dimensions 8 and 24.
> - **New around the open links, 27 to 30 December:**
>   - The Yang–Mills link has narrower forms. At SU(3) it is one statement about one torus at its own coupling, that time slices half
>     a period apart are independent (`RH.OneTorusChain.ChainOpen₃`, `chain_su3`; link 6). In volume it is one constant: on Alpöge and Sussman's cube bound, a
>     named statement, the finite-size correction is bounded uniformly in `β`, and a small enough bound gives the gap (`RH.CubeExcess.boundedExcess_of_passage`, `gap_of_passage`; link 5).
>     With ym_gap's door that inequality gives existence with a mass gap at SU(3) (`RH.YMLight.ym_mass_gap_su3`). In the coupling it is two facts, `NoZeros` and `RunBound` (end of §2).
>   - At weak coupling the SU(2) gap is proved on a twisted torus of fixed size, for every long side (`RH.TwistedTorus.twisted_torus_gap`). It says nothing on `ℝ⁴`; open is the step from side `l` to `2l`.
>   - `ContinuumCore` and `CircleExistence` are theorems: at small coupling the circle of tables is a free closed string, and its vertex operators, steeper than the slopes that were
>     refused (`RH.GravityLaw.CircleTime.not_coreAt_of_slope`), satisfy every clause (`RH.GravityLaw.FreeString.continuumCore`, `circleExistence`; §1).
>   - The even sector of the modular table is stated and proved in one theorem (`RH.WaveSystem.EvenSector.even_sector`; §1, B4), and the tones of its Lax–Phillips system are exactly the zeros of `ζ`, halved
>     (`RH.WaveSystem.surface_isEigen_iff_zeta`).
>   - The cycles of Root I's billiard carry number theory: the turns of the discriminant along a cycle are its linking number with the trefoil, given by a
>     Dedekind sum (`RH.EraKnot.era_knot`, `RH.GhysLink.ghys`, `RH.DedekindSum.ghys_dedekind`).
> - How a status was read: from the Lean source, the module's `Axioms.lean` and its `notes/<Module>.verify.md` where it has one, and, for the theorems that changed a row on 2026-12-30, the compiled file, newer than its
>   source. Nothing was rebuilt.
>
> The detailed sources:
> - the big picture, every body of work in the tree and how they are one thing (the hole, the glue, the balance), with the joins
>   that are on disk on both sides and not yet written: `dag/plans/2026-12-25_big_picture.md`;
> - gravity: `Vendor/Whole/Dec24/GravityLaw/notes/needs/NEEDS.md` (the item numbers A1–C7 are its), with each module's
>   brief and independent check in `Vendor/Whole/Dec24/GravityLaw/notes/` (`<Module>.md`, `<Module>.verify.md`);
> - Yang–Mills: `dag/YM_MAP.md` §8;
> - everything else: `dag/STATE.md`, and the dag read as physics and as mathematics, `dag/plans/2026-12-23_physics_maths_diagnostic.md`.
>
> Earlier versions: `git show 68535958b:LIVE_PROOF.md` (before the review of 2026-12-25), `git show e0773f86b:LIVE_PROOF.md` (ordered
> by subject) and `git show 71320df8a:LIVE_PROOF.md` (the RH-era file, 5,371 lines; section and line references to LIVE_PROOF in
> older files are to that one).

## 1. Quantum gravity, Root I: the singularity's quantum states are Hecke waves

**The target is a Lean theorem**: `RH.GravityLaw.Root.RootI` (`Vendor/Whole/Dec24/GravityLaw/Root/Path.lean:70`; commit `7ee59301e`,
2026-12-24), 45 clauses, no hypothesis. Each clause is the statement of a theorem of a module of the folder (`type_of%`), so
`RootI` is the path as one conjunction. In order:
- a homogeneous vacuum universe near its singularity is the billiard on the modular table;
- the wave operator of the DeWitt metric with zero on the walls has the Hecke waves on `Re s = ½` as its solutions;
- the waves are a Hilbert basis of `L²` of the table, counted by Weyl's law and tied to the closed orbits by the trace formula;
- their `L`-functions are entire, with a functional equation and an Euler product;
- every state of `L²` of the table evolves by a unitary group;
- `N` coupled points have a unitary evolution that becomes that of independent billiards at the singularity.

Build and axioms, from the folder's record: `Vendor.Whole.Dec24.GravityLaw.Root` builds (16,878 jobs); `Axioms/Root.lean` prints 42
lines, each `[propext, Classical.choice, Quot.sound]` (`compute/sage/gravity_law/Root/axioms.out`); no `sorry` in the folder; the
folder is in `Vendor.lean`. The independent check is `notes/Root.verify.md` (third pass): `RootI` ok. `RH.GravityLaw.Root.root` is
`RootI` together with `KerrPath` (§3, A3 and A4).

**What `RootI` does not say:**
1. It is a conjunction of theorems. No single definition in the shape of OpenAI's `JointExistence` (there exists a theory with these
   properties) is written.
2. It takes the wave operator of the DeWitt metric, with the walls as a boundary condition, as the quantisation of the constraint.
   The walls are derived from the real wall potential in `QuantumWalls` (`quantum_walls`, `dirichlet_walls`), slice by slice, in the
   sector odd under the relabellings. That module was written after `RootI`; since 2026-12-26 `RH.GravityLaw.Root.RootI_quantised` states
   the 45 clauses and `quantum_walls` together.
3. That the high-energy states follow the classical bounces. That is `ClassicalLimit.QuantumUniqueErgodicity`, which follows from
   one published input, Lindenstrauss's theorem `LimitsAreArea` (`que_now`; `NoEscape`, the other, is proved).

**The inputs beyond the 45 clauses**: `RH.GravityLaw.Root.OpenInputs` (`Root/OpenInputs.lean:37`), eight fields. Three are proved here: `edge`
(`RH.GravityLaw.Root.waveEdge`), `no_escape` (`RH.GravityLaw.NoEscapeProof.noEscape`) and `symSq_entire`
(`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`), all on 2026-12-25. Two are proved in accepted Lean, `RamanujanPetersson` and `WaveZerosOnLine`
(`RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`; constantterm/gln, accepted on 2026-12-30). One is published, `LimitsAreArea`. `ContinuumCore T` is proved here
(`RH.GravityLaw.FreeString.continuumCore`, 2026-12-30). One is **open**: `RootII`. `rootI_conditional` (same file) proves the clauses that need them from the first six; `RootIInputs.rootI` (`Vendor/Whole/Dec26/RootInputs/Now.lean`) proves them from the
four fields of `RootIInputs`, of which `LimitsAreArea` is left (`RH.GravityLaw.FreeString.rootIInputs_iff_area`).

| input | statement | what it gives | status, and what is proved around it |
|---|---|---|---|
| `WaveRamanujan.RamanujanPetersson` | `(Re λ_p)² ≤ 4p` for every odd Hecke wave and every prime | Hartnoll–Yang's glued factor is a pure phase on the half line, for every wave and every finite set of primes (`wave_adelic_rp`); `hy_level_waves`; the trivial bound on the symmetric square (`symTrivial_two_rp`) | **proved, accepted Lean** (`RH.GLnWaves.ramanujan_of_gln`, `Vendor/Whole/Dec29/GLnWaves/Join.lean`, from constantterm/gln's theorem on Maass forms; the wave is proved to be that form, `isEigenform`, `completed_eq`). On the same source, the Sato–Tate law of every wave (`RH.GLnGalois.satoTate_of_gln`). In the tree by itself, six equivalent forms: Unterberger's weak Theorem 8.4 (`rp_iff_unterberger`); the trivial bound on every symmetric power (`rp_iff_symTrivial`); no wave's hole has two horizons at any prime (`HoleLattice.rp_iff_no_two_horizons`); every Hecke value is `p^ρ + p^(1−ρ)` at a point of the critical line (`rp_iff_line`); no wave's hole has a wedge of bulk time (`KerrChiral.rp_iff_no_bulk_time`); the decay `e^{−τ/2}` balances the covers (`RH.PrimeLayer`, `rp_iff_balanced`). Ramanujan is also proved for the Brandt walks at every prime level (§4); the waves' bound comes from constantterm/gln, not from the walks. Since 2026-12-26 (`ColeyProblems/RamanujanBianchi.lean`): the unitarity of the Bianchi IX states with the Dirichlet walls gives the strict first rung, `‖λ_p‖ < p + 1` for every odd wave (`lam_lt`; the value `p + 1` is the constant state's, which the walls exclude, `vacuum_excluded`); unitarity cannot climb the tower, since the cover bound at every rung is equivalent to the first rung and `λ = p + ½` passes them all (`vacuum_every_rung_iff`, `vacuum_every_rung_not_ramanujan`); Born positivity at every rung gives Ramanujan (`rp_of_symPowBorn`; `SymPowBorn 1` proved, and on constantterm/gln every `SymPowBorn k` (`RH.TreeStitch.LinksGlnWaves.symPowBorn_of_gln`, 2026-12-30), as written `SymPowBorn k` pins its sequence only at prime powers, and `RamanujanPetersson ↔ ∀ k, SymPowBorn k` (`RH.ColeyProblems.rp_iff_symPowBorn`, `Vendor/Whole/Dec26/RootInputs/BornIsRamanujan.lean`, 2026-12-26), so the door is the input restated, not the symmetric-power lift on `GL(k + 1)`; no input of the root asks for Langlands) |
| `WaveRamanujan.WaveZerosOnLine` | the zeros of `Λ` of every wave in `½ < Re w < 3/2` have `Re w = 1` | with `WaveEdge`, every zero of every wave's `L`-function is on its centre line (`zeros_on_line_of_edge`) | **proved, accepted Lean** (`RH.GLnWaves.waveZerosOnLine_of_gln`, from the same theorem of constantterm/gln). What follows is what the tree has by itself; the zeros no longer wait for any of these doors. `zeros_in_strip` (the closed strip, a clause of `RootI`). It follows from a bound on prime sums, `WavePrimeSum`: `Σ_{n ≤ x} Λ_ψ(n) = O(x^{½+ε})` (`RH.WavePrimeDoor.waveZerosOnLine_of_primeSum`), and inside the cone from the first layer alone (`RH.PrimeLayer`, `wavePrimeSum_of_firstLayer`). It follows from `DedekindFactor` for every wave by the tree's ERH (`waveZerosOnLine_of_dedekindFactor`); `DedekindFactor` is supplied for no wave. Since 2026-12-26 (`Vendor/Whole/Dec26/RootInputs/PrimeSumDoor.lean`) the prime-sum door needs no Ramanujan bound at the squares of primes (Rankin–Selberg bounds them) and only the exponent `1/6` at the cubes and higher: `RamanujanExponent (1/6)`, or the third rung `SymPowBorn 3`, with `WaveFirstLayerSum` for every wave gives `WaveZerosOnLine`; the exponent `1/6` holds for every wave on constantterm/gln (`RH.TreeStitch.LinksDef.ramanujanExponent_sixth_of_gln`, `LinksGlnWaves.waveExponent_sixth_of_gln`, 2026-12-30) (`waveZerosOnLine_of_firstLayer`, `_born`). `WaveFirstLayerSum`, square-root cancellation in `∑_{p ≤ x} (λ_p/√p) log p`, is not proved. The door is an equivalence (2026-12-26, `Vendor/Whole/Dec26/WaveExplicit/`): `WaveZerosOnLine ↔ ∀ waves, WavePrimeSum lam` (`RH.WaveExplicit.waveZerosOnLine_iff_primeSum`), by the explicit formula for the wave's Riesz mean on `[−⅛, 2] × [−T, T]`, with no Ramanujan hypothesis; under the zeros `|Σ_{n ≤ x} Λ_ψ(n)| ≤ C √x log² x` (`primeSum_bound`). So the prime-sum door is the zeros input restated, and with the zeros proved the bound `WavePrimeSum` holds for every wave on the same source |
| `Root.WaveEdge` | `Λ` of every wave has no zero on `Re w = 3/2` | the second hypothesis of `zeros_on_line_of_edge` | **proved** (2026-12-25, `Vendor/Whole/Dec25/WaveEdge/`): `waveEdge : WaveEdge`, no hypothesis. Off the real point (`lambda_ne_zero_edge_of_im_ne`): Hadamard's and de la Vallée Poussin's inequality with the Rankin–Selberg series in the place of `ζ`, `1 ≤ ‖ζ(2σ)² (∑ b(n)² n^{−σ})² L(σ + it)⁴ ζ(σ) ζ(σ + 2it)‖` for `σ > 1` (`edge_euler_ineq`), poles of order 3 against a zero of order 4. At the real point (`lambda_three_halves_ne_zero`): Landau's argument. The Dirichlet series `ζ · L² · ζ(2·) · ∑ b(n)² n^{−·}` has coefficients `≥ 0` (Newton's identity at each prime, `exists_landau_coeffs`); if `Λ(3/2) = 0` it is entire (`exists_landau_entire`), so positive at every real point, and it vanishes at `−2` with `ζ`. So with `WaveZerosOnLine` alone every zero of every wave's `Λ` is on `Re w = 1`, and the first Sato–Tate moment holds with no edge hypothesis left (`RH.PrimeLayer`, `stMoment_one_of_edge`) |
| `WaveRamanujan.SymSqEntire` | the completed symmetric square of every wave agrees with an entire function | nothing yet: no theorem of the folder takes it as a hypothesis (it is target 4 of `WaveRamanujan`) | `symSq_extend`: the singularities at `0` and `1` are removable, so what is left is holomorphy at the zeros of `ξ`. Since 2026-12-25 (`Vendor/Whole/Dec25/SymSqEntire/`): equivalent, with nothing assumed, to `RankinDivisible` (the continued Rankin–Selberg integral vanishes at every zero of `ξ` to its order) and to `SymSqSeriesEntire` (the completed Euler product of `L(Sym²)` continues to an entire function), the form Shimura's integral gives. **Shimura's integral is in Lean except for one arithmetic piece** (2026-12-25, `Vendor/Whole/Dec25/SymSqEntire/Shimura/`, 21 modules; each piece built by one agent and confirmed by another): the theta multiplier on `Γ₀(4)` (`thetaMultiplier`), the unfolding over a fundamental domain of `Γ₁(4)` and the holomorphy of the folded integral (`unfolding`, `foldedHolomorphy`), the zero mode of `ψ(4z)·conj θ` (`zeroMode`), the Bessel integral with the Euler product of `Σ b(k²)k^{−w}` and `ξ(½) ≠ 0` (`localFactors`), the Fourier expansion and continuation of the half-integral weight Eisenstein series given its coefficients (`eisFourier`), and the join by the identity theorem (`join`). `Assembly.lean`: `symSqEntire_of_factor : EisArithZero → EisArithNonzero → SymSqEntire`. What is left is the arithmetic of the coefficients: `ζ(4u)·Z(0, u)` as `ζ(4u − 1)` times a 2-factor, and `ζ(4u)·Z(n, u)` as `L(2u, χ_n)` times a finite Dirichlet polynomial (twisted multiplicativity of the Gauss-type sums, their local values, which need Gauss's sign of the quadratic Gauss sum, and the Euler product). Both identities hold numerically for every `n` tested. **Proved the same night** (`Shimura/Proved.lean`: `symSqEntire : SymSqEntire`, nothing assumed, standard axioms; three independent checkers of the whole chain, soundness, meaning and claims: confirmed; a walk of the 141,289 constants of the proof found no other axiom, no `sorry` and no use of `OpenInputs` or of another open input). The arithmetic went to a second interface of seven statements (`GaussInterface.lean`): twisted multiplicativity of the Gauss-type sums, **Gauss's sign of the quadratic Gauss sum at every odd prime** (`gaussSign`, new to the tree and absent from Mathlib, from Hecke's functional equation for `ℚ(ζ_p)`), the local sums, the 2-part, the cases `n = 0` and `n ≠ 0`, the join. What it is: for every odd Hecke wave of the table (level one) the completed `Γ_ℝ(w)Γ_ℝ(w+2ν)Γ_ℝ(w−2ν)L(Sym², w)` continues to an entire function; by Shimura's integral, in the Maass case (Gelbart–Jacquet 1978 is the published source; the lift to `GL₃` is not proved). The entire function is not zero (its value at `1` is the wave's mass over `|C₁|²`). The Lean proof rests on two ports: Alpöge's, for Hecke's functional equation, and OpenAI's ERH port, from which `gaussSign` takes the continuation of the Dedekind zeta function. Not given: a bound, the zeros of `L(Sym²)`, the even waves, higher level; and no theorem of the folder takes `SymSqEntire` as a hypothesis, so closing it discharges a field of `OpenInputs` without strengthening `rootI_conditional` |
| `ClassicalLimit.LimitsAreArea` | every weak limit of the densities of a basis of waves is a multiple of the area (Lindenstrauss) | with `NoEscape`: `QuantumUniqueErgodicity` (`que_of_lindenstrauss_soundararajan`, by Prokhorov) | **published, not yet in Lean** (Lindenstrauss's theorem; it is not in constantterm/gln). `que_iff_limits` (it is equivalent to the convergence of every `∫ f · ψ̄_j ψ_j`), `odd_trace_formula`. Since 2026-12-25 (`Vendor/Whole/Dec25/LimitsAreArea/`): not proved; reduced to the published theorem in vague form (`limitsAreArea_of_vague`) or to three named Props (`limitsAreArea_of_weyl`), with the Eisenstein part unfolded to the wave's coefficients (`eisensteinPart_iff_coeff`). With `NoEscape` proved (`LimitsAreArea/After*.lean`, checked): equivalent, with nothing assumed, to `VagueLimitsAreArea`, `QuantumUniqueErgodicity`, `LimitsOnTest` and `WaveLimitsExist`, the bare existence of the limits (`limitsAreArea_equivalents`); `EisensteinPart ↔ EisensteinPartR ↔ EisensteinCoeff`; its main term is the pole of `rsR` (`residue_main_term`); conditional on five named Props, `limitsAreArea_of_line`. No Lean on `RamanujanPetersson → LimitsAreArea`. On Lindenstrauss's route (2026-12-26, `Vendor/Whole/Dec26/QUE/`): the estimate behind his Hecke recurrence, on the waves themselves: for every odd Hecke wave, prime `p`, point `z` and `k ≥ 1`, two consecutive Hecke spheres around `z` hold `Σ|ψ|² ≥ p/(p+1)·((p+1)² − λ_p²)/(p²(1 + |λ_p|/(2√p)))·|ψ(z)|²`, and the ball of radius `2j` at least `j` times that (`RH.QUE.wave_pair_spread`, `wave_ball_spread`), no Ramanujan bound assumed; it comes from the exact energy `q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1}((q+1)² − λ²) s₀²` of the sphere sums (`sphere_energy`) and the tree's `wave_coverSum`. The route's Props (`MicrolocalLift`, `HeckeRecurrent`, `TubeBound`, `BourgainLindenstrauss`, `MeasureRigidity`, `LimitsAreArea/Lindenstrauss.lean`) are not proved and not joined to `LimitsAreArea`; Mathlib has no measure-theoretic entropy. The engine of the Bourgain–Lindenstrauss bound is proved (2026-12-26, `QUE/TwistedPretrace.lean`): `pretrace_point`'s kernel vectors (`exists_vec`) summed over the Hecke points of `z` give the pretrace formula twisted by `T_{pᵐ}` (`twisted_pretrace`) and the amplified inequality `|h(s_j)|² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` with the Bourgain–Lindenstrauss amplifier (`amplified_BL`), whose right side is a sum over Hecke returns (`amplified_returns`); the kernel tuned to a wave is proved (2026-12-26, `QUE/LocalKernel.lean`): `k(0) = (1/4π) ∫ h(r) r tanh(πr) dr` for the tree's `kinv` (`kinv_zero_spec`), and the kernel of `g_T ∗ g_T`, `g_T = cos(T·) φ`, is `‖v_a‖²` away from the walls and at most `A + B|T|` (`norm_kvec_sq`, `weyl_size`), so every wave has `|ψ_j(a)|² ≤ C |Im s_j|` there (`local_weyl_table`, the local Weyl bound) and the amplified inequality holds with `|h| ≥ (∫ φ)/8` on the band (`amplified_tuned`); the ball bound still needs the count of Hecke returns |
| `ClassicalLimit.NoEscape` | no mass of the waves escapes into the cusp (Soundararajan) | as above | **proved, nothing assumed** (2026-12-25, `RH.GravityLaw.NoEscapeProof.noEscape`, `Vendor/Whole/Dec25/NoEscape/`, 26 theorems; three independent checkers: confirmed). For every basis of odd Hecke waves of the table, each of mass 1, the mass above height `Y ≥ 1` is at most `2³² Y^{−1/4}`, uniformly in the wave (`cusp_integral_le`). The arithmetic heart takes only `b(1) = 1` and Hecke's recursion at primes, no bound on the size of `b`: `y · A(x/y)⁴ ≤ 2¹²⁸ · A(x)⁴` for `A(X) = Σ_{n ≤ X} |b(n)|²` (`mass_ratio`). No Ramanujan bound and no estimate on the Bessel function is used. The rate is weaker than the published `(1 + log Y)/√Y` and says nothing below `Y = 2¹²⁸`; the scope is the tree's `NoEscape`: the odd waves on the half table. `QuantumUniqueErgodicity` now rests on `LimitsAreArea` alone (`que_of_limitsAreArea`) |
| `ManyPoints.ContinuumCore T`, every `T` | couplings and insertions of the circle of tables with two uniform bounds, every limit of which has, in the vacuum, commutators that vanish outside the light cone of speed one and of no smaller speed, energies that are not those of finitely many free fields with zero modes on a flat torus, and a unique vacuum | `ContinuumExistence T` (`RH.GravityLaw.FreeString.continuumExistence`); with a Hilbert space, a cyclic vacuum and a unitary evolution, `CircleExistence T` (`circleExistence`) | **proved** 2026-12-30, for every `T`, no hypothesis: `RH.GravityLaw.FreeString.continuumCore` (`Vendor/Whole/Dec30/FreeString/`, standard axioms; an independent checker: confirmed, its corrections of the wording applied). The couplings, `0 < g_n ≤ 1/(n+1)`, are chosen after `n`; then the tables move as a free closed string (`oneStep`), and the insertions are its vertex operators, `e^{θ_v G_n(0)/2} cos(p_v log height/g_n)`, `p_v = 1/(v+1)`. They are steeper than the slopes `C/g_n` to which the refusals of 28 December apply (`not_coreAt_of_slope`, `coreAt_tendsto_zero`), which stand. **What the limit is**: one massless free field, the heights of the tables in units of `g_n`, whose zero mode is not compact. `Interacting` holds for that reason only, no limit has a mass gap (`no_mass_gap`), and the curvature of the table, its walls and its Hecke operators do not enter; the statement does not ask that they do. **What survives is light** (`Light.lean`): the tables on the circle are a network, alive in the sense of `RH.ThesisDirac.only_light`; Wilson's term over it is `¾` of the string's restoring force (`own_ring`), so the string's one wave of frequency zero is the network's light, the same at every table (`light_on_tables`), and it is the state behind `no_mass_gap` (`cm_is_light`). Every solution of `ContinuumCore`, whatever its couplings and insertions, has to lose its lattice gap (`grid_goes_massless`); a mass survives only with a coupling tuned to the number of points, which is what the Yang–Mills gap asks (§2, link 6). A continuum limit that keeps the shape of the table is a stronger statement and is not written here. The necessary conditions and the one-box method of 25 and 28 December stand as theorems (`Dec25/CircleBox/`, `Dec28/CircleTime/`) |
| `Root.RootII` | §3 | §3 | **open**, §3 |

**The chain.** Links are in `Vendor/Whole/Dec24/GravityLaw/` (namespace `RH.GravityLaw`). A link marked proved is a clause of `RootI`
or a theorem of a module with its own `Axioms/` file.

| link | statement | status | Lean |
|---|---|---|---|
| A1 | Einstein's equations as a Lean statement: Christoffel symbols, Riemann, Ricci, Einstein tensor for a metric on an open set of `ℝⁿ`, and `Ric = Λg` | **proved** (coordinates, no manifold) | `Defs.lean` (`christoffel`, `ricci`, `IsVacuum`, `EinsteinEquation`, for `Fin n`; OpenAI's `OAI.SmoothLocal.Geometry` at `n = 2` by `rfl`), `Covariance` (`equations_coordinate_free`), `Identities` (both Bianchi identities, `covDiv_einstein`) |
| A2 | Kerr and Myers–Perry solve the vacuum equations | **proved** | `kerr_isVacuum` (all real `M, a`), `kerrBL_isVacuum`, `schwarzschild_isVacuum`, `kretschmann_kerr`; `mpMetric_isVacuum` (every `n`); AdS holes and BTZ are Einstein (`isEinstein_hole`, `isEinstein_btz`), and so is the turning hole with `Λ` of either sign (`RH.TurningLambda.isEinstein_turning`, join 827); the whole interior of the hole in one chart (`kerr_whole_isVacuum`, `KerrWhole.lean`) |
| B1 | From the equations to the table: Kasner, the DeWitt form, the walls, a bounce `u ↦ u − 1`, and the three walls of Bianchi IX | **proved** | free motion: `Kasner.kasner_isVacuum_iff`, `ordered_vacuum`, `bianchiOne_gauge_geodesic_iff`, `einsteinHilbert_kinetic`, `dewitt_beta`, `pairD_eq_inverse`. The bounce: `BianchiTwo.bianchiTwo_gauge_isVacuum_iff`, `bounce_law`, `bkl_is_taub_transition`. The table: `BianchiNine.bianchiNine_gauge_isVacuum_iff`, `table_of_bianchiNine`, `configuration_space`, `singular_iff_expanding`; `Root.recollapse` (a vacuum Bianchi IX universe does not expand without end; it was an open input until 2026-12-24) and `every_vacuum_approaches` |
| B2 | The classical flow: the billiard flow, its ergodicity, and the solutions follow it | **proved** | `TwoDim.billiard_space`, `GaussErgodic.billiard_ergodic` (`gauss_ergodic`, `gauss_mixing`, `returnMap_conjugate`); the solutions: `BianchiNine.approach`, `approach_inside_iff`, `attractor`, `exists_unequal` (every sequence of rescalings toward the singularity has a subsequence with a limit, and every limit is a billiard) |
| B3 | Wheeler–DeWitt: the quantised constraint, its time variable, the table as its spatial part | **in part** | `DeWittWave.polar_form_hypLap`, `separation`, `exists_wdw_solutions`; `Root.eigen_waves`, `wdw_waves` (the angular part of a separated solution that is `IsTableFn` is a finite combination of the Hecke waves of its eigenvalue). The walls from the potential: `quantum_walls`, `dirichlet_walls` (`QuantumWalls`), slice by slice, in the sector odd under the relabellings. Taken: the ordering, that sector. Not stated: a solution of the full wave equation in `s` follows the Dirichlet evolution at late times |
| B4 | Completeness: the Dirichlet Laplacian on `L²(tile)` is self-adjoint, the Hecke waves are a complete basis, Weyl's law | **proved** | `HeckeWave.half`, `WaveBasis.waves_span`, `exists_waveBasis`, `wave_spectral_theorem`, `WeylLaw.table_weyl_law` (`lapOp_essentially_selfAdjoint`, `weyl_law`: `N(T)/T² → 1/24`, `weyl_remainder`). The even sector is one theorem since 2026-12-30 (`RH.WaveSystem.EvenSector.even_sector`, `Vendor/Whole/Dec30/WaveSystem/EvenSector.lean`): `L²` is the constants, the continuous part, where the Laplacian is `¼ + t²` through the Eisenstein transform, and the cusp part, which splits into finite-dimensional eigenspaces, each holding an even Hecke–Maaß wave with no escape of mass; the cusp end's Lax–Phillips eigenvalues are the zeros of `ζ`, `ρ/2 − ½`. That a nonzero even cusp form exists is Selberg's theorem, named (`SelbergEven`). Not there: one self-adjoint generator for the three parts together, and that the even waves are complete in the cusp part |
| B5 | Evolution: a conserved positive inner product and a unitary evolution | **proved for every state of `L²` of the table** | `Root.exists_complete_family`, `evolution_complete` (`Root/Complete.lean`): a family of waves whose closed span is all of `L²` of the tile evolves in the time `log s` by a strongly continuous unitary group with a self-adjoint generator; `Evolution.waveOpC_eq`, `WaveFamily.field_solves`; `kg_const`, `kg_pos`. Left from the module's check, closed 2026-12-26: `generator² = hypLap − ¼` as an operator identity on all of `L²`, domains included (`RH.GravityLaw.Root.generator_sq`) |
| B6 | The classical limit: equidistribution, or a trace formula over the closed orbits, or Mayer's determinant | **proved on a published theorem** (Lindenstrauss) | proved: `ClassicalLimit.odd_trace_formula` (a clause of `RootI`), `waves_and_cycles` (Mayer's operator is nuclear, the product of its two determinants is the Selberg zeta function, and the parameter of every odd wave is a zero of `det(1 + L_s)`), `determinants_not_entire`, `que_iff_limits`, and since 2026-12-25 `NoEscape` (`NoEscapeProof.noEscape`). Published, not in Lean: `LimitsAreArea`; with it `QuantumUniqueErgodicity` (`que_of_limitsAreArea`). Since 2026-12-30 (`RH.QueEisenstein`, join 566): two of the three steps of the Eisenstein part are theorems, `profileApprox` and `mellinShift` (through the proved RH); the Eisenstein part follows from QUE (`eisensteinPartR_of_que`) and is equivalent to the symmetric square's critical-line integrals tending to 0 (`eisensteinPartR_iff_symSqLine`), so QUE forces that decay (`que_forces_symSq`). The even sector is stated (`RH.WaveSystem.EvenSector.even_sector`, Selberg named) |
| B7 | The waves' arithmetic | **proved**, two of its statements in accepted Lean | proved: `WaveRamanujan.wave_L_inputs` (`Λ` entire, `Λ(w) = −Λ(2 − w)`, an Euler product of degree two), `zeros_in_strip`, `multiplicityOne`, `symTrivial_one_wave`, `unterberger84_iff_ramanujan`. The Hecke operators as sums over the covers of the symmetry torus: `wave_coverAll`, `wave_cover_sum` (`CoverL.lean`: the sum of a wave over all covers is the wave times its `L`-function), `euler_pole_iff_horizon` (`CoverEuler.lean`), Hecke's multiplication law on the covers (`CoverMul.lean`). Proved in constantterm/gln: `RamanujanPetersson`, `WaveZerosOnLine` and the Sato–Tate law of every wave (table above); the edge and `SymSqEntire` are proved here |
| B8 | The first step past one point: `N` coupled points | **proved at every finite `N`** | `ManyPoints.many_points`, `many_points_vacuum` (a self-adjoint Hamiltonian with discrete spectrum and a unique vacuum, decoupling as the coupling `e^{−2τ}` tends to `0`); with the couplings of the Gowdy metric, `Root.exists_gowdyFlow`, `freeFlow_waves`, `flow_decouples`; `Gowdy.gowdy_isVacuum_iff`, `points_decouple`. The continuum limit is §3 |

**What stands between the tree and Root I with nothing left open:**
1. ~~Two wave inputs, `RamanujanPetersson` and `WaveZerosOnLine`.~~ **Proved, accepted Lean**: both follow from two statements that constantterm/gln proves
   (`RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`). Only its build is deferred: 129,496 files on Lean 4.34.1.
2. The classical limit: Lindenstrauss's published theorem `LimitsAreArea`, to be put in Lean (`NoEscape` is proved).
3. The quantisation link as a clause: `quantum_walls` joined into the statement, and the same for the evolution in `s`. First half **proved** 2026-12-26 (`RH.GravityLaw.Root.RootI_quantised`, `walls_resolvent`, `Vendor/Whole/Dec26/GeneratorSquare/Walls.lean`): `quantum_walls` is a clause, and the walls' limit solves `(energy² + 5/4 + η) u = f`, the resolvent of the generator's square. Second half **proved** 2026-12-26 at the level of states (`RH.GravityLaw.Root.wheelerDeWitt_every`, `Vendor/Whole/Dec26/GeneratorSquare/WheelerDeWitt.lean`): the evolution of every state in the domain of `Δ` solves `(∂_τ² + Δ − ¼) Φ = 0` in `τ = log s`. Open: that a solution of the whole equation in `s` with the walls' potential follows it at late times (B3).
4. ~~`generator² = hypLap − ¼` as an operator identity.~~ **Proved** 2026-12-26 (`RH.GravityLaw.Root.generator_sq`, `evolution_generator`, `Vendor/Whole/Dec26/GeneratorSquare/Square.lean`): `lapOp.closure = energy² + ¼` with the natural domain of the square, for every complete family of normalised waves.
5. One `JointExistence`-shaped statement of Root I that the 45 clauses prove.
6. The continuum of points on a circle, `ContinuumCore T`. **Proved** (`RH.GravityLaw.FreeString.continuumCore`, 2026-12-30): what survives is light, one massless free field, the wave that is the same at every table (`light_on_tables`); the table's curvature and walls do not enter.

## 2. The Yang–Mills mass gap

**The target** is `JointExistenceWithGap`: OpenAI's `JointExistence` (`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean:186`; their
theorem, submission of 2026-10-28) with `HasMassGap Δ` added (ym_gap's statement, in this build since 2026-12-28:
`Vendor/Whole/Nov17/YmGapNewer/MassGap.lean:206`). Existence is theirs. The gap is proved at strong coupling, in every large volume, and open at weak
coupling, in four dimensions. Reviewed on 2026-12-30: the ranges of links 3 and 5 are wider; the chain is open at link 5, and link 6 waits for it.

**The chain:**

| link | statement | status | Lean |
|---|---|---|---|
| 1 | The tree's 4D Wilson lattice is OpenAI's Wilson law at `SU(n+1)`: configurations, Haar measure, action, partition function, expectations, gauge | **proved** | `RH.OpenaiLawBridge` (`Vendor/Whole/Dec24/OpenaiLawBridge/`): `measurePreserving_configEquiv`, `wilsonAction_eq`, `wilsonPartitionFunction_eq`, `gibbs_preserving_law`, `wilsonExpectation_eq_public` |
| 2 | The tree's transfer kernel is OpenAI's slice heat kernel; reflection positivity | **proved** | `heat_leafEquiv`, `kin_leafEquiv`, `transferKernel_nnKernel`, `periodZ_eq_boxZ`, `wilsonExpectation_reflection_nonneg` (`OpenaiLawBridge/Slice.lean`) |
| 3 | `UniformGap N β`: one spectral ratio `e^{−δ}` of the transfer operator for every side `L ≥ L₀` | **proved for SU(2) at `β ≤ 11/25`, SU(3) at `β < 9/40` and every SU(N), `N ≥ 4`, at `β < N²/40`** | `RH.CurvatureGap.gap_ranges`, `uniformGap_curvature` (2026-12-31, `Vendor/Whole/Dec31/CurvatureGap/`: the Ricci curvature `N/2` of the group against the pull of the action); SU(2): `RH.PatchWide.uniformGap_wide` (2026-12-29, `Vendor/Whole/Dec29/PatchWide/`). Earlier and narrower: SU(3) at `β ≤ 3/20` and SU(N), `N ≥ 4`, at `β ≤ 1/6` (`RH.SU3Floor.uniformGap_three_twentieths`, `uniformGap_sixth`, 2026-12-29: the centre averages a plaquette's pull); on Shen, Zhu and Zhu's decay of correlations as a named statement, below `N²/48` (`RH.FiveProved.gap_ranges_with_szz`, 2026-12-30: the ranges no longer need it); `RH.PatchGap.uniformGap_two_fifths` (2026-12-25, `Vendor/Whole/Dec25/PatchGap/`: a plaquette charged as one unit), `RH.SpectralWeight.uniformGap_fourteenth` (`Vendor/Whole/Dec25/SpectralWeight/`); before them `RH.TransferOperator.uniformGap_small` (`0 ≤ β ≤ 1/160`, ratio `40(1 − e^{−4β})` at every side), `RH.OneBox.uniformGap_strong` (`β < 1/245760`); any `β` from one box: `uniformGap_of_smallBox`. At the matched coupling of a large Hecke degree: `RH.HeckeCoupling.matched_uniformGap` (`UniformGap 2 (matchedCoupling q)` for every `q ≥ q₀`, since `β*(q) → 0`) |
| 4 | The gap's consequences on the lattice: exponential clustering in Euclidean time, uniform in the volume | **proved** (from 3) | `RH.TransferCluster.uniformGap_cluster`, `torus_cluster` (under `SmallBox`), `hasRatio_cluster` |
| 5 | **`SmallBox N β` at weak coupling**: one box `L₀ ≥ 2` with `1 − Z(2L₀,…)/Z(L₀,2L₀,…)² < 1/80`. Equivalently, up to factors: electric flux confined on one box (`φ < 1/80` necessary) and a gap of the flux-free states (`φ < 1/320`, `u₊ < 1/160` suffice) | **open: the open input**. Proved at strong coupling only: SU(2) at `β ≤ 11/25` (`RH.PatchWide.smallBox_wide`), SU(3) at `β < 9/40` and every SU(N), `N ≥ 4`, at `β < N²/40` (`RH.CurvatureGap.smallBox_curvature`, `gap_ranges`, 2026-12-31). Past `N²/40` the pull `20β/N`, a link's six plaquettes and its fourteen neighbours together, outgrows the curvature `N/2`, and the argument ends. Earlier and narrower: SU(3) at `β ≤ 3/20`, `N ≥ 4` at `β ≤ 1/6` (`RH.SU3Floor.smallBox_three_twentieths`, `smallBox_sixth`); for SU(2) `β ≤ 2/5` (`RH.YMLight.smallBox_two_fifths`, 2026-12-29, from the slab losses with both ends held; `β ≤ 1/8` by influences, `RH.SpectralWeight.smallBox_two_eighth`), every SU(N) at `β ≤ 1/14` (`smallBox_fourteenth`) | `RH.OneBox.SmallBox`, `fluxFrac_le_boxDefect`, `boxDefect_le`, `smallBox_of_sectors`, `boxDefect_two_three`. From the transfer operator's rate: `RH.CentreFlux.boxDefect_le_spectral` (the defect of one box is at most `2 r^{L₀−2}(1 − λ²)/λ²` for a spectral ratio `r` on the side `2L₀`), so `smallBox_rate`: `SmallBox N β` for `0 ≤ β ≤ 1/20000` with the box `L₀ = 3`. For every `SU(N)`: the `Z_N` twist, `chargedFrac_le_boxDefect` (the charged weight is at most the defect); for odd `N` the `Z₂` flux sector is empty (`central_sq_eq_one`). The electric flux weight of a box is the weight of odd 't Hooft flux in the character expansion (`fluxZ_eq_oddWrap`), and for `SU(2)` that sum runs only over patterns with at least `L²` faces of odd flux (`RH.ToricCode.fluxZ_eq_oddWrap_area`, `sq_le_card_odd`, 2026-12-25): the counting half of an area law for the electric flux, with no bound on the weights and no count of the patterns. Since 2026-12-25 (`Vendor/Whole/Dec25/YmChainJoins/`): for `SU(2)` no box of fixed side meets the criterion at all large `β`: `boxDefect 2 β L₀ > 1/80` eventually, for each `L₀ ≥ 2` (`fixed_box_fails`), because the electric flux weight of a fixed box is at least `1/8 − ε` at weak coupling (`fluxFrac_two_ge`, from `⟨(tr P/2)²⟩ ≥ 1/4` for the Polyakov loop, `loop_moment_ge`). So the box of link 5 must grow with `β`. The rate, explicit (`YmChainJoins/Rate*.lean`, checked): a small box at `β ≥ 1` has side `L₀ > (β/(80(2 log β + 58)))^{1/4}` for `SU(2)` (`side_ge_two`), and `L₀ > (β/(200N⁶(2 log β + 58)))^{1/4}` for `SU(N)`, `2 ≤ N ≤ 12` (`side_ge_N`); a power of `β`, against the expected `exp(cβ)`, and with content only from `β ≈ 10⁵`. The other session's `RH.FixedBox.tendsto_boxDefect`: the defect of a fixed `SU(2)` box tends to `1`. The missing input as one inequality: `SmallExcess N c`, a torus of side `L ≤ exp(cβ)` with `log Z(L⁴) − L⁴f(β) < 1/1280` (sufficient, and necessary up to a factor 2). Since 2026-12-28 (`Vendor/Whole/Dec28/BoundedExcess/`): Alpöge and Sussman's cube bound, on this lattice as the named hypothesis `PassageCubeBound`, bounds that correction by a constant uniformly in `β` on such a torus (`RH.CubeExcess.boundedExcess_of_passage`, through the infinite-volume limit); the open part is the constant below `1/1280` (`window_of_passage`). Without their theorem the cube bound holds for SU(2) at every `β ≥ 1` with `K = ℓ⁴(72 + 6 log β)`, from WallDrop's nearly flat fields (`RH.TreeStitch.FeedJoins.cubeBoundAt_log`, join 583), so their theorem is needed only for a constant that does not grow with `β`. Their partition function at `SU(N)` is `boxZ` (`RH.CubeExcess.Theirs.cubeZ_su_eq_boxZ`, the measure identification, 2026-12-28), so their `CubeBound` is `CubeBoundAt` with nothing to translate (`cubeBoundAt_iff_theirs`); their proof of it is not ported. Their cube bound at `m = 2n` is the two-cube defect of `RH.DefectClimb.TwoCubes` (`RH.CubeExcess.cubeDefect_le_of_cubeBoundAt`), so with `K n*⁴ < 1/1280` at the passage `blocked_gap` gives the gap at every large `β` with one mass per passage block (`gap_of_passage`): on the reading of their passage, a mass of fixed physical size. `SmallBox N β` at weak coupling is neither proved nor refuted. Since 2026-12-27 (`Vendor/Whole/Dec27/Condensation/`): up to constants, `SmallBox N β` is one box condensing onto one state at its own temperature and blind to the centre flips (`RH.Condensation.uniformGap_of_condensed`, `condensed_of_smallBox`; `fluxFrac3_eq_seen`: the flux weight is the average of `1 − Z_g/Z` over the seven flips) Since 2026-12-27 (`Vendor/Whole/Dec27/PurityStep/`), in purity: a chain of blocking steps from Wilson's weight to a flat weight, each keeping the box's defect within a finite factor (`RH.BoxPurity.PurityStep`, the fine box `2m + 2` against the coarse box `m + 1`), gives `SmallBox N β` with no uniformity in `β` (`smallBox_of_purityChain`); along the Migdal–Kadanoff flow the hypothesis is `MKPurity hβ` and `uniformGap_of_mkPurity` gives `UniformGap 2 β`. In two dimensions the step holds with `C = 1`, exactly (`purityStep2D`). Open: `MKPurity` in four dimensions Since 2026-12-27 (`Vendor/Whole/Dec27/SameTable/`), for `SU(2)` at one `β`: after bond moving, the box `2L₀` with the weight `ω` is exactly the box `L₀` with `mkStep ω` (`RH.SameTable.moved_eq`, from `decimation`); the true big box differs from it by the free energy bond moving gives up, and has a defect no larger exactly when that loss is at most additive in the period (`purer_iff`). The flat end is proved (`defB_le_of_near`, `exists_entry`), so `SmallBox 2 β` follows from `K` such inequalities at fixed boxes (`smallBox_of_purer`, `uniformGap_of_purer`). Open: those inequalities at weak coupling; they are ym_gap's `CompressionAt` for the Migdal–Kadanoff weight, and `YangMills.BondMoving.D_sandwich_sharp` shows two-sided bond-moving bounds cannot give them. Since 2026-12-27 (`Vendor/Whole/Dec27/DefectClimb/CodeWords.lean`), as an angle: the flux sector `F` of a box `Z` is a hole with the horizons `Z − F` and `F`, of angle `x = ½ log ((Z − F)/F)`. For `SU(2)` a box of fixed side has `x < 1` at every `β` large enough for that side (`RH.DefectClimb.weak_box_angle`), a box with defect at most `1/16` and a flux sector that is not empty has `x ≥ 3/2` (`pure_box_angle`), and from there `n` doublings of the period give at least `2^n` (`pure_box_climbs`). So link 5 contains the statement that the angle of the flux passes from below 1 to `3/2` as the side grows at fixed large `β`; the states without flux need their own bound. On the cube `2^k m` against the blocked cube `m` (`TwistHeat.lean`): the small end is confined at every `β ≥ 0` (`small_box_twist`), and the angle has passed 1 on the big end if the heat of bond moving with a plane of signs exceeds the heat without it by at most `¼` over all `k` steps (`flux_passes_of_heat`). That sum is the free energy of the flux itself (`excess_is_flux_energy`), so this locates the open step and does not weaken it. At every `β ≥ 0`, for `SU(N)` with a central `z`, `z² = 1`, and with no hypothesis: `fluxZ ≤ tanh (β b c)^t · noFluxZ` on every box `t × a × b × c` (`WeakExcess.lean`, `flux_le_tanh`), so the flux's angle has passed 1 once `t ≥ 2 e^{2β b c}`, and on slabs of fixed thickness `ℓ` from a side `2 e^{2β ℓ²}` on (`slab_passes`). By the typical configurations, for `SU(2)`, `β ≥ 1` and a fixed cross-section, the exponent falls from `2β b c` to `130000 (abc)⁴ (1 + log β) β^{3/4}` (`TypicalFlux.lean`, `flux_typical`, `exponent_down`); the constant is a power of the volume, so this does not reach the cube whose side grows. On the cube of side `L` the energy of the flux is at most the smaller of `2β L²` and `L⁴ (72 + 6 log β)` (`TypicalFlat.lean`, `cube_energy_min`), and neither is enough; at a fixed even side the angle is below 1 at every large `β` (`fixed_side_fails`). Open, for the flux: one side `L` at each large `β` where the angle has passed 1 by the time `t = L`. These flux bounds are not a route: they use only a central element of order 2, which `U(1)` has, and it has no gap at weak coupling. On two cubes (`TwoCubes.lean`, 2026-12-27): `SmallBox N β` holds exactly when `16 log Z(L⁴) − log Z((2L)⁴) < 1/80` for one `L ≥ 2` (`smallBox_iff_cubeDefect`), and from two such cubes on the sides `bP`, `2bP` at one coupling the gap in units of `b` does not depend on `b` (`blocked_gap`). OpenAI's blocking keeps the partition function of a cube of its family exactly (`History.partition_eq`; ym_gap's `FamilyDoubling.nativeDefect_eq_level0`), so the link can be read at the bottom of the blocking, at `bar > 650000`. The two volumes would have to share one bare coupling, which that blocking does not give. They need not (`Vendor/Whole/Dec27/OwnTorus/`, 2026-12-27): `Z(2L, L³)/Z(L⁴)²` is an average over the torus `L⁴` itself, so the time defect at the own period is at most `4ε` when the slices at the times `0` and `L/2` of that one torus, at its own coupling, are within `ε` of independent (`own_period_log`), and `ε < 1/4` gives the gap of that torus (`own_torus_gap`); the condition is also necessary, up to a square root (`dep_le_purity`). Down an exact blocking `ε` is `ε₀` at the bottom plus three times the leak of each step (`gap_from_bottom`). Open: `ε₀ ≤ C e^{−ΔP}` for the blocked theory at `bar`, uniformly in the cutoff, and the leaks. The leaks do not follow from OpenAI's estimates, which bound only what the blocking reads (`tilts_nearly_independent`, `hidden_same_eff`). For time without end less is enough (`visible_or_fast`, `ladder`): the decay of each blocked observable, with its own constant, and a least energy, in units of the block, for the states the blocked field does not see; over the levels these take a minimum and do not add. Open: that least energy |
| 6 | From the lattice gap to OpenAI's family: their family runs at couplings above 650000, so the gap is needed there, as `FoldTrajectory.RatioBaseAt` at their reference coupling, and then carried down their levels (`RatioCompressionAt`, `HalfTrajectoryCompressionAt`, `DoublingBoundAt`), giving the target at connected groups (`LeeYangBase.jointExistenceWithGapConnected_of_leeYangBase`); several components need `ComponentsTerminal` | **open** | ym_gap (`.lake/ym_gap`); these modules import OpenAI's whole construction and are not built at our pin; YM_MAP §8.5. **ym_gap has shorter doors, with one input and nothing asked of the levels** (missed on this page until 2026-12-25): `PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt` (own-period defect `≤ e^{−Δ·period}`) and `ConnectedStart.jointExistenceWithGapAt_of_startAt` (`FamilyStartConnected`, equivalently `FamilyThermalStartConnected`), both of 2026-11-21/22, after `BoxDoor.FamilyOwnStart` of 2026-11-18, which is false for groups with several components. Here `YmChainJoins/PhysicalBox.lean` gives the period rate at `SU(n+1)` from one box with `a L₀ ≤ ℓ` and `boxDefect ≤ u < 1/80` (`gap_of_physicalBox`), a sufficient condition for ym_gap's input and not a new route. All of these inputs are open. **At SU(3) links 5 and 6 are one open statement since 2026-12-28** (`Vendor/Whole/Dec28/OneTorusChain/`, `RH.OneTorusChain`): `ChainOpen₃` asks of each torus of the family, at its own coupling, that time slices half a period apart are independent up to `K e^{−Δ·period}` (`FarSlices`). It is equivalent to ym_gap's period rate, up to the rate (`far_iff_periodRate`), gives a gap in physical units on every large torus with no other hypothesis (`chain_su3`), and with ym_gap's door, a hypothesis here, gives existence with a mass gap (`target_su3`); SU(3) is simple in the build (`isSimple₃`). It holds at fixed `β ≤ 1/14` (`exists_far`) and fails for SU(2) tori whose coupling outruns their side (`exists_not_far`). **Open at weak coupling** |
| 7 | OpenAI's Yang–Mills Lean and ym_gap at our pin, so that 1–6 and the target meet in one build | **done for links 1–2, the target's statement, and ym_gap's lattice lines** | `Ports/OpenaiYm`, library `OpenaiYmPort`: 43 modules, the import cone of `RH.OpenaiLawBridge` and `ChallengeSpec` (`intake/raw/plans_2026-12-23/openai_ym_port/NOTES.md`). ym_gap in the build (`Vendor/Whole/Nov17/YmGapNewer/`, 2026-12-24): `SurfaceGravity`, `ErgoHecke`, `BlockAndCurve`, `ZeroPair`, and 25 more by `scripts/ymgap_port/bring_in.py`: `ErgoStiffness`, `HoloCoupling`, the stiffness line (`WilsonLoop` … `StiffnessPair`) and the Tomboulis–Yaffe chain (`SliceGaussLaw` … `KanazawaEndgame`). Since 2026-12-28 also `MassGap`, `PhaseUniqueness`, `EnergyGap`, `Boost`, `Reduction`, `LorentzGap`, `EuclideanGap` and `SU3Group`, so `HasMassGap`, `JointExistenceWithGap` and the step from an energy gap to a mass gap (`lorentzInput_holds`) are in the build; link 6's modules are not |

**Beside the chain: the area law from the stiffness of the sheet** (`RH.PenroseProcess`, 2026-12-24; no route uses it yet).
- On the lattice of OpenAI's statement the Wilson loop is bounded by the stiffness of the pair:
  `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) · pairStiff^{RT/n²}` (`wilson_le_stiffness`, on ym_gap's
  `YangMills.KanazawaEndgame.tomboulis_yaffe`, now in the build).
- The stiffness is the electric flux of one unit and is nonnegative (`stiffness_eq_flux`, `sheet_stiffness_nonneg`), below `½`
  (`stiffness_lt_half`), and at most `(1 − e^{−β · fieldEnergy})/2` (`stiffness_le_start`).
- In two dimensions it falls with the area: `0 ≤ pairStiff ≤ W₁(β/2)^{A−1} s(1)` (`torus_stiffness_le`).
- On the four-dimensional lattice the stiffness falls with the cross-section **at strong coupling** (`RH.ToricCode`,
  2026-12-25): for `SU(2)`, `β ≥ 0` and `576 (1 − e^{−2β}) ≤ ½` (about `β ≤ 1/2304`), `pairStiff ≤ ½ (1152 (1 − e^{−2β}))^{n²}`
  (`pairStiff_sheet_le`), so `|⟨W(R × T)⟩| ≤ 3 (1152 (1 − e^{−2β}))^{RT}` on the lattice of OpenAI's statement
  (`wilson_area_strong`) and on the tree's own (`wilsonExpectation_area_strong`). On the box: `fluxZ/boxZ ≤ ½ e^{−log 2 · L²}` for
  every `0 ≤ β ≤ 1/4608` and every side (`vortexArea_box`). From a deletion bound with only nonnegative terms
  (`word_deficit_le`), the lattice code's duality and distance `L²`, a count of connected sheets (`oddSheetsOf`), and the
  identification `pairStiff = (Z − wordZ)/(2Z)` through `RH.OpenaiLawBridge` (`pairStiff_sheet`).
  For every `SU(N)`, `N ≥ 2`, and any gauge group with a scalar centre element of prime order, in the same range of `β`:
  `|⟨W(R × T)⟩| ≤ (N² + 1) (1152 (1 − e^{−2β}))^{RT}` (`wilson_area_strong_su`, `wilson_area_strong_centre`), from the deletion
  bound on the public lattice (`twisted_deficit_le`) and the sheets modulo a prime (`oddSheetsQ`).
  At the matched coupling of a Hecke degree `q ≥ 4·10⁸`: `|⟨W(R × T)⟩| ≤ 3 (9500 · 2√q/(q + 1))^{RT}`, base at most `19/20`
  (`wilson_area_matched`, `matched_base_lt_one`; `r1_ge` is the linear lower bound on `r₁` it needed).
- Under the one-box input of link 5, at any coupling: `SmallBox 2 β` gives `(Z − Z_seam)/(2Z) ≤ 512 e^{−2cL₀}` on the side `2L₀`
  and `|⟨W(R × T)⟩| ≤ (4^t + 1)(512 e^{−2cL₀})^t` (`sheet_mined_of_smallBox`, `wilson_of_smallBox`, from
  `seam_deficit_le_boxDefect`: doubling the period at most squares the flux weight). Decay in the side, not the area.
- The slab (`SlabDoubling.lean`, `FluxSwap.lean`, `SlabFlux.lean`): the flux sector is a sum of powers in both sides of the
  twist plane (`fluxZ_swap`), so doubling both raises the flux weight to the fourth power. Where `SmallBox N β` holds, with
  its box `L₀`: `fluxZ/boxZ ≤ (8/15)^{4^k}` on `2^k L₀ × 2^{k+1} L₀ × 2L₀ × 2L₀` (`flux_slab_of_smallBox`), an area law in the
  twist plane at fixed thickness, for every `SU(N)` with a central `z² = 1`, `z ≠ 1`, that is `N` even; no hypothesis where the box is proved: SU(2) at `β ≤ 11/25`, even `N ≥ 4` at `β < N²/40`. A transverse side
  is the exact identity `1 − 2φ(2b) = (twisted purity/untwisted purity)(1 − 2φ(b))²` (`FluxBox.transverse_identity`); that
  ratio of purities is the missing input for the box whose four sides grow.
- The block step carries the words (2026-12-25, `WeakCoupling/{SignedBlock, SignedTorus}.lean`): blocking with signs is exact for every pattern of signs
  (`decimation_sign`), and a wrapped plane goes to a wrapped plane, so at every `β ≥ 0` Wilson's `wordZ` on the side `2^k m` is at most the blocked theory's
  with the same plane on the side `m` (`wordZ_le_mkIter`). An upper bound with the plane beside the one without it (`wilson_le_mkIter`); the flux is a ratio, so
  no area law follows from the two.
- The blocked theory confines from every coupling (2026-12-25, `WeakCoupling/{BlockedArea, BlockedCharges}.lean`): for every `β ≥ 0` and `0 < y < 1`, after enough
  block steps, on every side `L` the flux through a wrapped plane costs `y^{L²}` (`blocked_flux_area`) and two static charges a distance `R` apart average to at
  most `y^{min(R, L−R)·L}` (`blocked_charges`). This is the theory with the blocked weight; the comparison with Wilson's theory at `β` is the open step, as for the
  gap (`mk_uniformGapW`).
- The twist cost split over the scales (2026-12-25, `WeakCoupling/ScaleSplit.lean`): in the original measure, with no effective action, the cost of a twist is its
  starting value minus one drop per block scale (`cost_split`), and any one trial function bounds a drop from below (`trial_le_drop`). This is the additive form that
  a separate estimate at each scale does not give. Open: a trial function worth a fixed `σ > 0` at every scale, uniformly in `β`; this is ym_gap's `ShellDropAt`.
  Proved for one gluing of two plaquettes along a link (`WeakCoupling/{TwoPlaquettes, TwoPlaquettesU1}.lean`): the drop tends to `2` for SU(2) as `β → ∞` and to `0` for U(1).
  And at every doubling of a row (`WeakCoupling/{RowDoubling, RowDoublingU1}.lean`): at least `2 · 4ⁿ · m^(2ⁿ⁺¹)` for SU(2), with `m` the mean plaquette; tending to `0` for U(1). Both are
  two-dimensional.
  In every dimension, for one link (`WeakCoupling/{StarGluing, StarLimit, StarGluingU1}.lean`): `2(d−1)` plaquettes meet at it, and the drop tends to `2/(d−1)` for SU(2), `2/3` in
  four dimensions (`tendsto_linkDrop4`), and to `0` for U(1). There the outer links are free.
  With every plaquette of the 4D lattice in the weight, for one link (`WeakCoupling/{LinkMove, LinkTurn, MeanPlaquette, FullLink}.lean`): the SU(2) drop is at least
  `m³/(36 + 27m + 6m/β)` (`linkDrop_ge`), so at least `1/400` for `β ≥ 256` on every side `L ≥ 2` (`linkDrop_pos_uniform`).
  Under doubling (`WeakCoupling/BlockTwist.lean`): a twist written in one fixed colour is lost, its drop at doubling `k` at most `(βA)²/16ᵏ` on every `L` (`flat_drop_unit_flux`),
  so `ShellDropAt` for ym_gap's `unitTwist` is not the statement to prove. The twist has to be put on the walls of the block. Computed there to one loop, not proved: each doubling
  lowers the coupling by the same amount, 0.283, 0.279, 0.270 at `L = 4→8→16→32`, limit `0.2575`. Open: that drop, for the wall twist, at every scale and every coupling.
  The drop is at least a square (`WeakCoupling/DropSquare.lean`): for every current `X`, what a step removes is at least `1/6β` times the square of the turned current still seen after it
  (`drop_ge_square`; at a doubling `step_drop_ge_square`), so averaging one link removes at least the fraction `1/(3β + 1)` (`linkDrop_fraction`).
  Many links together (`WeakCoupling/{SharedFrame, SharedColumn}.lean`): the turn of a whole section costs only where neighbouring colour frames disagree (`many_links`, `edgeCost_aligned`). Along
  a line they agree exactly, so a column of any length has a floor, `m²n²/((4n+2)(2n+1+1/β))` (`columnDrop_ge`). The drops of links that share no
  plaquette add exactly (`WeakCoupling/LinkAdd.lean`, `drops_add`), so that floor grows with the length: at least `⌈n/2⌉ · m²/(18 + 6/β)` (`columnDrop_grows`). For a cube, computed and not proved, the colour carried plane by plane from a corner
  keeps the mismatch bounded, about `1.6/β`, and one colour pays up to about `5β` links across. The tree's proof for two-dimensional rotors (`RH.RotorGap.smallBox`, every coupling) has one frame at
  every distance. Open: a bound on that mismatch, and the step past `5β`, where the coarse links have to take the place of the fine ones.
  The next spacing (`WeakCoupling/{BigLink, NextSpacing}.lean`): with the coarse lattice's own twist current at a big link of side `2ᵏ`, the drop at the doubling `2ᵏ → 2ᵏ⁺¹` is at least
  `m^(2·4ᵏ)/(18 + 6/β)` (`doubling_floor`), so at least `1/73` at every doubling with `256·16ᵏ ≤ β` (`fixed_drop`). Open: the doublings past `log β`. (For the coupling of an exact blocking OpenAI has the fall at every level down to `bar`: `History.Transfer`, `Running`, `reaches`; this floor is for the variance of a twist current in the original measure.)
  One wall twist (`WeakCoupling/WallTwist.lean`): with the inside of a block averaged, the mean of the wall's current is the mean of the flux at any depth and of what leaked on the way
  (`flux_passes`, `wall_after_blocking`). The leak is a commutator, zero where the colours commute, made of two plaquettes (`slip_le`); what a flux loses along its own colour is half the square of
  what it turns (`shrink_eq_half_turn_sq`). Open: a bound on the leak summed over a wall that is not flat, and that the flux is the coarse lattice's own twist current up to a factor and an error.
  Computed: straight coarse lines see 0.3 of the wall's variance at the spacing 2 and about 0.1 at 4, also at `β = 256`, so the coarse links should be averaged ones.
  The wall twist's drops (`Dec27/WallDrop/`, 2026-12-27): at every doubling at least `M²/(36(1 − M²))` for each block of the wall, one current for all (`wall_drop`), at the fourth at least `5` for `β ≥ 650000` (`wall_fourth`); light has this too, it is what the
  thin lines miss. The part light has not, one twist: at least `M²/(9/2 + 6/β)` at every doubling (`one_twist`), `1/5` at the fourth (`slip_fourth`), with `M ≥ 1 − 4ᵏ⁺¹(12 + log β)/β` (`big_sharp`), so for about `½ log₂ (β/log β)` doublings.
  Fine lines end there (`WallDrop/ThinReach.lean`, 2026-12-27): a loop with a straight stretch of `n` links has `⟨½tr⟩² ≤ ((6β + 1)/(6β + 4))ⁿ`, and so has every average of such loops (`straight_loop`, `mixed_loops`), so the floors proved for these drops add up to at most about `(2/9) log₂ β` (`thin_floors`; the drops themselves are not bounded from above). With links averaged
  and made rotations again the fall of the coupling is OpenAI's down to `bar`. Open: the same below `bar`. The slip is not enough for it: it is there with many quark flavours too, where no mass is expected, so what is left of the twist has to be compared with the blocked field's own stiffness (joins record §139, on paper).
  The free turns (`Dec28/FreeTurns/`, 2026-12-28): a sheet of links turned by an element of the group costs nothing on every field exactly when it commutes with the group (`free_iff`), so at every angle for U(1) and only at `±1` for SU(2) (`light_and_gluons`). It separates light from gluons on one lattice and gives no gap.
  The unfolding's own running (`Dec28/CurvatureBite/`, 2026-12-28): one Migdal–Kadanoff step sends the coupling `K` of an SU(2) plaquette weight to at most `K − min K 1/160` (`peak_step`), so at most `160β + 801` steps reach the region of the gap (`steps_linear`; the bound was exponential in `β`), and on a flat line, light, it does not move (`light_stays`).
  Sharp: `K` goes to at most `K − K/(4(K + 2))` (`peak_step_sharp`), and at most `4β + 8 log β + 36` steps are needed for `β ≥ 1` (`steps_sharp`).
  The ceiling on a twist's current: ym_gap's `current_moment` (2026-11-18) and `RH.SharedLink.variance_flatTwist` have `E J² ≤ price/β` for colours fixed in advance. With colours carried by the field (`Dec28/CarriedColour/`, 2026-12-28) the same holds with Gaussian tails, for every `SU(N)`, `L` and `β > 0`
  (`carried_ceiling`, `carried_second_moment`), and neighbours that turn together cost nothing (`together`). Light has the same ceiling (`light_tails`; `current_tails` for every gauge group, ym_gap's modules up to `current_moment` now in this build), so it gives no gap. Joins §188, §190.
  The deficit of colour (`CarriedColour/Deficit.lean`, `TwoCycles.lean`, 2026-12-28): what such a twist pays on a plaquette is the commutator of the turn with the relative colour of its two frames (`swap_price`), zero wherever the colours commute (`light_balanced`), and two cycles with holonomies `A`, `B` leave at least the size of `[A, B]` whatever colour
  is carried (`deficit_floor`). It holds in one field. Summed over the whole grid its cost is the same at every side, in four dimensions only (on paper; for a flat twist `flat_drop_unit_flux`), so what the grid changes is the coupling in front, and that is what is open here. Joins §189.
  On the amplituhedron's cell (`Dec28/CellDefect/`): the gluons' sum falls short of the full theory's by `4 − 2x(1 − x)`, defect less screening, eight to one at every point (`defect_wins`), and OpenAI's slope `11C/24π²` is `C/8π²` times its integral (`slope_from_cell`). The defect is the chance that four copies of the exchange do not agree (`four_words`), and `boxDefect` is that chance for two copies of the box (`box_copies`); four copies below `159/6400` give the gap too (`uniformGap_of_four`).
  It is curvature, with no hypothesis. Open: the same step against the true lattice, where a turn carried round a plaquette does not close and costs a number at each step beside this one.
  The loop that opens is a Wilson loop, and the box's test for the gap (`boxDefect 2 β L₀ < 1/80`) can pass only when the loop of side `L₀` has opened (`WeakCoupling/TwoDefects.lean`,
  `loop_open_of_box`), so `β < 256·L₀⁸` (`box_side_ge`). Open: the other direction, from the part of the opening that does not commute.
  The rotor proof (`RH.RotorGap`: turns of two colours leave the third) is not a way across: ym_gap carried it to the gauge lattice in November (`CommutatorForm` to `PairTrade.family_response_min`, `ModeGain`)
  and records that the noise of the lattice caps its gain near `0.09 log(1/g)` (`PLAN.md` row R8, `scratch_onmodel/NOTES.md`). `WeakCoupling/TwoTurns.lean` has the exact form for one pair of links.
  That cap was found with a jitter put on every link by itself. With the lattice's own jitter most of it is a change of frames, which is undone exactly (`WeakCoupling/FrameNoise.lean`, `decode_free`) and costs the
  whole cell when it is not (`undecoded_cost`). Averaging the links and cleaning them again never adds jitter (`WeakCoupling/CleanAgain.lean`, `clean_again`). Computed, not proved, with
  light's share taken out: after it two turns take the same 0.04 to 0.05 from a twist at every side from 3 to 8, at `β = 8`, `32` and `128`; before it, 0.004 at the side 8 and `β = 8`. Open: a bound on that bite at every
  scale, and the same for the wall twist, which carries the whole running, 0.26 for a doubling, where this one carries 0.035.
  Turok's derivation set against this one (`WeakCoupling/OnePrinciple.lean`): the action as one square with one coupling, blind to the frame, acting on itself only through what does not commute, is
  proved; the running is proved above the coupling 650000 and the gap at `β ≤ 11/25` (one small box there too); the stretch between is the open part, in his theory as in this one.
  The glued plaquettes are a Myers–Perry hole (`WeakCoupling/GluedHole.lean`): with each plane read as the plaquette `U = (r + ia)/√(r² + a²)`, `κ r + ½ = ∑ (½tr Uᵢ)²`, the area is
  `∏ (½tr Uᵢ)⁻²`, and one more plaquette is one more plane, two more dimensions (`temperature_is_plaquettes`, `glue_plane`). The hole keeps the traces only (`hole_is_blind`) and stands still
  under the Ricci flow; the drop is made of what it forgets, the plaquettes that do not commute. No step of the proof rests on this.
- Open: the same at weak coupling, and along a family whose coupling grows (ym_gap's `VortexDecay.VortexArea`). With
  `wilson_area_of_word_deficit` the whole area law is one inequality on the tree's lattice, `Z − wordZ ≤ Z · K x^{n²}` with `x < 1`.

**What is proved at the ends** (YM_MAP §8.4):
- 2D SU(2): a gap at every `β` (`YMCentre.Toy2D.toy2D_vacuum_gap_unconditional`); in the transfer operator's terms, one `δ > 0` for
  every side `L` at every `β > 0` (`RH.TwoDTransfer.uniformGap2D`).
- 2D: the torus and genus-`g` lattice integrals and their continuum limits (`RH.MigdalJoin.migdal_torus`,
  `RH.YangMillsTheta`).
- 4D: the flux and colour sums (`RH.CubeGlue.flux_sum`, `RH.ColourGlue.colour_sum`, `baryon`); the lattice's code of fluxes has
  parameters `[[6L⁴, 6, L²]]` and is the tensor square of the toric code `[[2L², 2, L]]` (`RH.ToricCode.faceCode_parameters`,
  `toricCode_parameters`).
- 4D strong coupling in ym_gap: the infinite-volume gap for `|β| < 0.0039`, the transfer gap for `β < 0.0556`, and the area law.
- 4D strong coupling from the curvature of the group (2026-12-31, `Vendor/Whole/Dec31/CurvatureGap/`, on paper `CURVATURE_GAP.md`, joins §619): **the area law** `|⟨Re Tr W(R×T)/N⟩| ≤ (N^{3/2}/(N²/(4β) − 5)^R)^T` for every SU(N), `N ≥ 2`, `0 < β < N²/24`, so each unit of area costs at least
  `log(N²/(4β) − 5)`, less `(3/2) log N / R`, which goes for wide loops (`RH.CurvatureGap.wilson_loop_area`; the theorem and its range are Cao, Nissim and Sheffield's, arXiv:2509.04688); **Poincaré's inequality** with the share `(N/2 − 20κ)/(N/2 − 6κ)`, `κ = β/N`, for every slab at `β < N²/40` (`poincare_every_box`).
  For one link with the others held, **the log-Sobolev inequality** with constant `e^(12β)/N`, every `β ≥ 0`, every volume (`RH.LogSobolev.logSobolev_link`, 2027-01-02, join 1021); for the slab it is not proved, and no range of `β` is widened by it.
- **One point of space** (2027-01-02, `Vendor/Whole/Jan02/ColourPoint/`, join 1115): `SU(2)` fields constant in space have discrete levels and the gap `g^(2/3) gap(1) > 0` at every coupling (`RH.ColourPoint.colour_at_one_point`, `gap_scaling`), from the commutator alone;
  light has none (`light_no_levels`). No volume is in it, so it is no step on link 5.
- 4D weak coupling on a **fixed** small torus `(ℤ/l)²` with one unit of 't Hooft flux (2026-12-29, `Vendor/Whole/Dec29/TwistedTorus/`): at every `β ≥ β₀(l)` one gap for every long side, and in each electric flux sector a ratio
  `e^{−(log 2)/L₀(l)}` that does not depend on `β` (`RH.TwistedTorus.twisted_torus_gap`, `twisted_torus_uniform`). Not on `ℝ⁴`: `l` is fixed in sites. Joins §244.
  Open: `RH.TwistedTorus.DoublingStep`, the step from `l` to `2l` at one length `a(β)`, one unit of flux on each side. The steps are proved up to `l ≤ c β^{1/66}`, with one `c` (`steps_growing`, `pass_up_to`; joins §262); open are the later ones (`LateStep`), up to `l` of the size of `a(β)`. With `a` fixed it is false at large `β` (`step_breaks`), as for free coloured waves
  (`coloured_light`). With it, and a price of the last unit of flux at most `1/400`: `UniformGap 2 β` (`gap_of_doubling`) and a gap in the units of the continuum (`gap_of_doublingStep`). Joins §257.
  In one step with the coupling running (`RH.TwistedTorus.RunStep b β₁`, open): a good box at `β − b` gives a good box twice as large at `β`. It is proved for `β ≤ 2/5` at one small `b > 0` (`step_two_fifths`), and at every `β` with `b = 0` (`good_double`) or a fall of `1/(8·10⁶ a⁴)` (`step_explicit`); joins §272. Open: a fixed `b > 0` above `2/5`. At any `b > 0` from `β = 2/5` on it gives `UniformGap 2 β` at every `β` (`run_gap`), and at the rate `b` from some `β₁` on
  a gap in the units of a spacing `≤ C 2^{−β/b}` (`run_two`); the two-loop spacing is larger by `β^{51/121}` at the true rate, so no fixed `b` serves there (`RH.YMLight.fixed_rate_unbounded`). The price of the flux is no longer an input (`good_iff_small`). For the electric flux of compact light the step is false at every rate (`light_no_run`). Joins §265.
  The step follows from one inequality on one box, `RH.ActionBound.ActionBound 2 K` from `β = 2/5` on (open): the mean action of the box twice as long is at most `K` above twice that of the box, on boxes at the edge of passing (`step_of_bound`, `gap_of_bound`; for every SU(N) one `K` on each bounded range is enough, `gap_of_local_bound`). On a bounded range this is the same as link 5 there (`bound_iff`). Joins §275.
  Over the states of the box only one has to be bounded: `RH.StateAction.LowestBound N L r β` (open), the lowest excited state has in each time step at most `r` times its mass less action than the vacuum. With one `R` from `β = 2/5` on, at every large side, it gives `UniformGap 2 β` at every `β` with no box and no step (`gap_of_lowest`), and with `r` the rate of the spacing a gap in the units of the continuum (`continuum_of_lowest`; with the two-loop spacing `twoLoop_of_lowest`). Joins §280. Since 2026-12-30 it is needed only past the widest proved gap: from `11/25` for SU(2), `3/20` for SU(3), `1/6` for every SU(N), `N ≥ 4` (`RH.TreeStitch.GaugeJoins.gap_of_lowest_wide`, `gap_of_lowest_su3`, `gap_of_lowest_sixth`; joins §575).
- The target's gap clause: in `WightmanMassGapQFT` the fields `hamiltonian_mass_gap` and `Δ_pos` follow from the others
  (`hamiltonian_mass_gap_of`, `Δ_pos_of`, `Vendor/Whole/Dec24/OSFields/MassGapFields.lean`), so the gap content is `semigroup_mass_gap`
  alone, whose lattice form is `UniformGap`.

**The chain from start to finish** (2026-12-29, `Vendor/Whole/Dec29/ZeroFree/`, joins §283). It has two open facts, and it takes the place of the inputs `DoublingStep`, `LateStep`, `RunStep`, `ActionBound` and `LowestBound` above.
1. Strong coupling: a small box for SU(2) at `β ≤ 11/25`, SU(3) at `β < 9/40` and every SU(N), `N ≥ 4`, at `β < N²/40`. **Proved.**
2. **`RH.ZeroFree.NoZeros`** (**open**): the partition functions of the boxes have no zeros near the real couplings, from there to `β₂`. Then every coupling up to `β₂` has a small box, and with it for each `β₂` the lattice theory has its gap at every coupling (`smallBox_of_noZeros`, `gap_of_noZeros`, `gap_su2`; Tom's Vitali door, with its bound on the ratio no longer asked). Proved for `|Re β| ≤ B`, every `B < 1/18`, one width for every SU(N) and every volume (`RH.GapStrip.noZeros_base`, `strip_sites`, 2026-12-29, joins §291); and in every large box as far as the gap is known: SU(2) up to every `B < 11/25` (`RH.GapToStrip.noZeros_su2`, from the mixing in every region, joins §305), SU(3) up to every `B < 9/40`, SU(N), `N ≥ 4`, up to every `B < N²/40` (`RH.CurvatureGap.noZeros_curvature`, `noZeros_ranges`, 2026-12-31, joins §619; before it `2/27` for SU(3), `RH.SU3Floor.noZeros_su3`, `noZeros_odd`). From there on it is open. In complex time the gap is itself a strip, exactly: `UniformGap` holds when and only when one strip beside the vacuum's pole has no other pole in every large volume (`RH.GapStrip.gap_iff_strip`). With no spectrum in it: `UniformGap` holds when and only when the vacuum has no bottleneck, one `h > 0` for every large side (`RH.Bottleneck.uniformGap_iff_noBottleneck`, 2027-01-01, join 987; an equivalence, and open at weak coupling as before).
3. **`RH.ZeroFree.RunBound`** (**open**): past `β₂` the cost of the box follows the rate of the spacing. Then there is a small box of bounded physical size (`physicalBox_of_run`), so a gap in physical units on every large torus (`gap_in_units_su2`).
4. With Tom's door, a theorem in ym_gap's build and a hypothesis here, existence with a mass gap at SU(3) (`start_to_finish_su3`).
   Since 2026-12-30 (joins §580): inside the proved box range the zero-free input is not needed, since the chain uses it only for a small box at `β₂`: for `β₂ ≤ 11/25` (SU(2)) and `β₂ ≤ 3/20` (SU(3)) the chain needs only `RunBound` past `β₂` and, for SU(3), the door (`RH.TreeStitch.ChainJoins.gap_in_units_su2_wide`, `start_to_finish_su3_box`); and the proved strips are fed in as the named input (`noZeros_at_su2`, `noZeros_at_su3`). (That Lean is written for `β₂ ≤ 3/20` at SU(3); since 2026-12-31 the box itself is there for `β₂ < 9/40`.) `NoZeros` past those ranges matters only to start `RunBound` later.

**The missing link in one sentence:** a gap at one weak coupling that does not close as the volume grows (link 5 here,
`RatioBaseAt` in ym_gap), and its transport along their levels. No route in the record supplies control across the way down
from their coupling (ym_gap's `PLAN.md`), and another door does not change this.

**The same in one input** (ym_gap, 2026-11-18 to 22): the start, or the period rate, along the family (link 6). ym_gap's record has two tests that an
attack on it has to pass:
- **`U(1)`** (`PLAN.md`, on `VortexSquare`): any proof must be nonabelian, since in four dimensions the deficit of `U(1)` cannot fall with the area.
- **The running** (`YMGap/MixCount.lean`, 2026-11-23): the Migdal–Kadanoff count is `44 log 2/(3π²) = 1.030` times asymptotic freedom's, so
  `a · 2^{count} → ∞` and the mixing input at that length is refuted (`not_mixingLengthAt_matched`; `SU(3)` in `SU3Group.lean`). For the doubling
  inputs of `Vendor/Whole/Dec25/WeakCoupling/` (`OneStepAbove`, `MoveRateAbove`) this means that with a bounded total loss they give a lattice gap at
  each coupling, not the rate along the family. `YmChainJoins/BlockedLength.lean` is the length statement at this pin.

## 3. Quantum gravity, Root II, and where the two targets meet

**The target** (NEEDS.md §2): a quantum theory of the whole metric in 3 + 1 dimensions, whose classical limit is Einstein's
equations, with Newton's constant fixed by the theory. Outside status, searched on 2026-12-24: no Lean statement and no
published construction in four dimensions.

**What is stated in Lean**: `RH.GravityLaw.Root.RootII` (`Root/Theory.lean:78`), a proposition, not a theorem. It is the target for
the vacuum metrics with one direction of dependence, the Gowdy space-times: all the points of a circle at once, not yet the metric
with no symmetry. It is written in the style of `JointExistence`. For every Hilbert basis `T` of Hecke waves it asks:
- `CircleExistence T`: the circle of tables with a Hamiltonian that does not depend on the time has a continuum theory, with a
  Hilbert space and a strongly continuous unitary group whose matrix elements are the correlations in real time. **Proved**
  (`RH.GravityLaw.FreeString.circleExistence`, 2026-12-30), so `RootII` and `RootIIRen` are each equivalent to their Gowdy half;
- `GowdyExistence T`: the quantised Gowdy wave map exists, one field `Q ħ` for each `ħ > 0` as a limit of the lattice theories with
  the couplings `g² = ħ Z e^τ`, with the light cones of the Gowdy metric and the decoupling of the arcs of the circle at late times,
  and with every vacuum Gowdy metric as its classical limit while its points stay in one copy of the table.

**The target is `RootIIJoint`** (`Vendor/Whole/Dec30/EinsteinLimit/Target.lean`, adopted by Tom on 2026-12-30), and `RootII`, `RootIIRen` are its earlier forms. **It is a theorem since 2026-12-31, `RH.GravityLaw.EinsteinLimit.rootIIJoint`** (`Only.lean`). The three demands:

| Demand | Status |
|---|---|
| (1) enough points: `N ħ ≥ ħ^(−α)` | **proved**, `α = 1/49` (`rootIIJoint_rate`) |
| (2) every solution in the table is followed by unit states of bounded energy (`EverySolution`) | **proved** (`everySolution_rate`, `rootIIJoint_rate`), for every wave system, all observables and all evolutions; the energy does not depend on `ħ` or the number of points. With the evolution frozen it fails (`not_everySolution_frozen`). On the lattice whose points are relabelled together, without "in the table": `RH.GravityLaw.UnfoldedOnly.everyFollowedU` |
| (3) states of bounded energy follow only solutions of the field equations (`OnlySolutions`) | **proved** (`onlySolutions_rate`, 2026-12-31), for every wave system and every evolution, with observables that are chosen: the distances to the orbits of a dense set of points. On the lattice whose points are relabelled together, without "in the table": `RH.GravityLaw.UnfoldedOnly.onlySolutionsU`; both halves are `rootIIUnfolded` |

What is proved of it and of the earlier forms:
- **With the total momentum round the circle zero: all of Einstein's vacuum equations** (2026-12-31, `RH.GravityLaw.EinsteinLimit.rootIIVacuum`, `Vendor/Whole/Dec30/EinsteinLimit/Vac*.lean`, the proof on paper in `VACUUM.md`; no independent check was finished). On the same points, unit states of bounded energy, whose energy above the lowest tends to that of the metric's waves and whose total momentum round the circle tends to zero (`FollowsVacuum`), follow every Gowdy vacuum metric in the table; and what such states follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations.
  Momentum zero is not enough by itself, on paper: fast ripples of bounded energy, which the fields do not see, can carry a momentum that cancels that of the metric. Without them the momentum of the states tends to that of the metric (`Fw.form_limit`): the energy is in the limit at least that of the wave, and the excess is the square
  of the lattice's steps minus the slope (`bond_square`, `kin_ge`). States without ripples stay so (`Fw.later`, by the first law), and there are such states for every wave in the table (`fol_sharp`). With total momentum zero `λ` exists (`vacuumPair_of_flux`).
  **Across the walls** the same holds on the lattice whose points are relabelled together (2027-01-01, `RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, no hypothesis; `everyVacuumU`, `onlyVacuumU`, `mom_limit`), with the momentum over every stretch of time in place of every time.
- **What is followed solves the field equations for `P` and `P'`** (2026-12-31, `Vendor/Whole/Dec30/EinsteinLimit/Only*.lean`, the proof on paper in `ONLY.md`; an independent checker confirmed it, with corrections of the wording, applied, and its own theorems, `OnlyCheck.lean`). The lattice is unchanged when all its points are moved by one motion of the
  half plane. The two currents of `z ↦ z + s` and `z ↦ e^s z` are linear in the velocities, so they pass to the limit (`current_law`, `velocity_law`, `weak_step`), and their two conservation laws are Einstein's two field equations (`fieldEquations_of_weakLaw`).
  The walls of the table break the symmetry; what that costs is small once the fast part of the state is split off at the start (`exists_slow`), which the Schrödinger equation allows because it is linear.
- **With light in it** (2027-01-02, `Vendor/Whole/Jan02/LightCircle/`, join 1129, no hypothesis): gravity with one polarisation and light with the potential `ψ dσ` is the vacuum metric `((τ − P)/2, ψ, (λ + τ − 2P)/4)` in other letters (`lit_iff_vacuum`), so the same lattices follow every such metric, and what they follow solves Einstein's and Maxwell's equations (`rootIILight`). Open: both polarisations with light.
- **Every Gowdy solution of Einstein's equations in the table is a classical limit of the quantum lattice** (2026-12-30, `Vendor/Whole/Dec30/EinsteinLimit/`, `RH.GravityLaw.EinsteinLimit.einstein_limit`, standard axioms, no
  hypothesis). There is one choice `N ħ → ∞`, the same for every wave system, all observables and all solutions, for which the lattices with `Z = 1` and insertions `f v` satisfy the clause `ClassicalLimit` as it
  stands. `wave_followed`: the wavy metric of `wavy_vacuum_in_table` is followed. `frozen_fails`: the lattices with their evolution replaced by the identity fail the clause. On the way: `follow_rayPath` (at a fixed number of points a Gaussian packet follows the classical lattice, the error going to `0` with `ħ`),
  `exists_lattice_near` (the classical lattice `IsLatticeWaveMap` stays near every `C³` Gowdy wave map as `n → ∞`), `isWave_of_vacuum`, `isWave_smul`. The order of the limits is the other one from `GowdyExistence`:
  there `n → ∞` first, at each `ħ`. **The number of points can be a power of `1/ħ`** (`einstein_limit_rate`, `fol_rate`): `ħ (n + 1)⁴⁸` small is enough, the same power for every solution, so `N ħ = ⌈ħ^(−1/49)⌉` serves. The
  power has no meaning beyond the estimates; that there is one uses the stability of the classical lattice, whose small disturbances grow at most like `(n + 1)²` (`exists_lattice_stable`). The lattice has the field equations for `P`, `P'` and also follows a wave map
  whose total momentum round the circle is not zero, which no vacuum metric has (`follows_nonzero_flux`, from the independent checker): the momentum constraint is a condition on the states (`rootIIVacuum`, above). Without it the metric solves Einstein's equations with a stream of light that has the missing momentum (`RH.RipplesLight.rootII_light`, 2026-12-31).
- Of the finite theories: `exists_separating`, `renormalised_one`, `exists_gowdyFlow` (a unitary evolution at every number of points
  for the Gowdy couplings, so the first three conjuncts of `GowdyExistence` hold with `Z = 1`, `A = f`), and `flow_decouples` (each
  evolution tends to that of independent billiards, after a time that depends on the number of points).
- From it: `RootII.gowdy`, `CircleExistence.continuum`, `GowdyField.weyl_add`, `Clauses.commute_late`,
  `ClassicalLimit.of_fieldEquations`, `total_flux_zero`. The classical clause is not empty: `wavy_vacuum_in_table`.

What its check found in the statement (`notes/Root.verify.md`, third pass; not repaired):
1. The clause for the unitary evolution of the Gowdy field has no content. `H τ`, `φ τ`, `U τ σ` enter only through `W`, and a field
   with `U = 1` has the same clauses (`gowdyExistence_frozen`, `compute/sage/gravity_law/Root/verify/Frozen.lean`).
   `CircleExistence` is not affected.
2. `Renormalised` asks `A → f` and `Z → 1` uniformly in the number of points, which excludes an insertion factor that grows with
   it. In the analogue with a circle for the table the smeared field then tends to `0` for every `ħ > 0` (numerical, `pass3.py`:
   power `−ħ/2π`). Nothing is proved for the table either way.
3. That the continuum field becomes independent billiards is not stated; it is a theorem at each finite number of points.

Next step in `notes/Root.md`: convergence along subsequences of the correlations of `latState` for the Gowdy couplings, uniformly in
the number of points (the time-dependent analogue of `ManyPoints.Compactness`).

**That step, 2026-12-25** (`Vendor/Whole/Dec25/RootIILimit/`, 47 theorems, checked by three independent agents; Root II is still
not proved).
- At each finite number of points the Gowdy lattice evolution is unique and commutes with the translation of the circle
  (`gowdyFlow_unique`, `flow_translation`); the evolved lowest state is not the lowest state later (`lowest_not_followed`).
- The convergence holds, along a subsequence of any sequence of lattices, under one named bound, `UniformTimes` (the insertions
  are continuous in time uniformly in the number of points): a `GowdyField` with `IsLimit` and nine of the thirteen clauses
  (`exists_isLimit_gowdy`). The four missing are `time_slice`, `causal`, `signal`, `decoupling`.
- `UniformTimes` (`RootIILimit/Times*.lean`, checked): proved with nothing assumed when the coupling of neighbouring points
  does not depend on the time, for insertions with gradients bounded uniformly in the number of points
  (`uniformTimes_static`); so the Gowdy lattices with the coupling frozen at one time have a limit field with the nine clauses
  (`frozen_gowdy_limit`; nothing excludes that it is a trivial field). For the Gowdy couplings it is **not** proved: it follows
  from `UniformSpeed`, a uniform bound on the matrix elements of `[H, e^{iΦ}]` (`exists_isLimit_gowdy_of_speed`). One insertion
  is uniform in the number of points at every coupling, because the zero-point energy drops out (`insertion_energy`); what is
  open is the growth of the energy above the lowest one while the coupling `e^{−2τ}` changes. In a free analogue, computed and
  not proved, that energy grows like `log n`, so the stronger input `UniformEnergy` is probably false.
- `LatticeCausal` (`RootIILimit/Causal*.lean`, checked): **not** proved for the Gowdy lattices, whose neighbour coupling `d²`
  is unbounded on the table. With the coupling cut at `κ` there is a speed bound uniform in the number of points, with cone
  `(3κ²/ζ)|e^{−2τ} − e^{−2σ}|` (`gowdyCut_cone`, from a Lieb–Robinson bound that keeps the unbounded Laplacians,
  `lieb_robinson`); it is inside the Gowdy cone at late times (`gowdyCut_late`) and is lost as the cut is removed. The linear
  lattice `φ'' = e^{−2τ}φ_θθ` has no signal outside the Gowdy cone in the limit (`linear_causal`; one-sided). With
  `UniformTimes` and `LatticeCausal` the limit field has ten clauses (`exists_isLimit_gowdy_causal`).
- `UniformSpeed` (`RootIILimit/Speed*.lean`, checked): proved for the Gowdy couplings only where `ħ Z (n+1)²` stays bounded,
  and that end is degenerate: if `ħ Z (n+1)² → 0` every limit field with dense states stands still and `Clauses` fails
  (`still_weak`, `not_clauses_weak`). With the fluctuations suppressed nothing moves. At `Z = 1` it is open. The speed of
  an insertion is bounded by the root of the energy above the lowest state (`comm_le_root`).
- The speed without the cut (`RootIILimit/Cone*.lean`, checked): the energy half is a theorem. Because the squared distance
  has gradient of length twice the distance (`eikonal`), the energy current is bounded by the energy density with no bound
  on the distance, and the weighted energy of the uncut quantised lattice spreads no faster than the Gowdy cone itself, with
  `ħ` and `Z` cancelling and no renormalisation of the lapse (`current_le`, `gowdy_energy_le`). The commutators do not follow:
  every state has energy at least `4π²` at every point (`zero_point`), so the far energy of a state is never small.
  `LatticeCausal` stays open; `VelocityCone` restates it.
- The statement: `RootII'` adds a clause tying `U` to the lattice evolutions through reference states for each time, and a
  decoupling clause; `RootII' → RootII`. `RootIIRen` also weakens `Renormalised` so that the insertion factor may grow with the
  number of points; it is the version that addresses all three defects, and it does not give `RootII`. `U = 1` is still
  allowed after the repair (the content is in the overlaps of the reference states), and neither statement is known to be
  satisfiable.
- The window as a theorem (`RootIILimit/Window*.lean`, checked): `core_window` collects the necessary conditions (`Z → 0`,
  `ħZ(n+1)²` bounded below, the gap closing like `1/n`, heat not bounded); `core_no_velocity`, `window_empty_of_expGap`
  exclude more only under the unproved `BoundedVelocity` or `ExpGap`. No field is proved in the window.
- The running of the coupling (`RootIILimit/Run*.lean`, 4 modules, checked; necessary conditions, stated from the limit
  fields themselves, so they apply to `RootIIRen` and `RootIIWindow` and not only to the route through `CoreInputs'`). If the
  lattices have limit fields with the clauses and the clause on the evolution, and the insertions have slope at most
  `C·S(n)`, then `(n+1)·gap ≤ C·S(n)²` at every time, for any coupling (`gap_le_scale`). At the slope the window allows,
  `C/√(ħZ)`, this bounds the gap of the evolution in the time `τ` uniformly in the number of points (`rate_gap_bounded`), and
  with `weakGap` it forces `Z ħ n → 0` there too (`Z_zero_normalised`, `root_gap_bound`): where the fields exist the first
  clause of the window is forced by the rest (`renWindow_iff_of_limits`). With slopes bounded in `n` the same gap tends to
  `0` (`rate_gap_zero`). The bound is from above only. The clause `tests`, on constant test functions, forces the average
  over the lattice of an observable scaled by `1/√Z` to tend to `0` in the starting states
  (`tendsto_charFun_of_uniformTests`); where one observable is bounded below by a positive constant `tests` fails and there
  are no limit fields (`not_uniformTests_scaled`, `not_hasFields_scaled`), and `RenWindow` admits such data
  (`renWindow_not_core`). Not excluded: insertions with a constant subtracted, and the tree's witness `smoothObs`.
  `RootIIWindow` is neither proved nor refuted. With `ExpGap` (not proved) the logarithmic point is excluded for these
  insertions too (`zLog_excluded_of_expGap`). A factor `Z(ħ, n)` with `Z → 1` as `ħ → 0` that serves a cover is `1` and has no
  limit (`covariant_iff_one`, `no_fields_covariant`); a factor of `ħ/L` serves every cover (`family_covariant`). Open: a
  window statement in which the average over the circle is treated apart; a lower bound on the gap of the evolution.
- The window statement with the average over the circle treated apart (`RootIILimit/Split*.lean`, 3 modules, checked).
  `RootIISplit` is a statement, not known to be satisfiable: the field `2k` is the observable itself, with bounded slope and
  any test function; the field `2k+1` may have slope up to `C/√(ħZ)` and takes only test functions of mean zero; every
  clause is restricted to these pairs (the restricted definitions are proved equal to the originals when nothing is
  restricted), and the classical limit is asked of the even fields. A constant test function no longer meets a field of the
  larger slope (`not_adm_constTest`). It still forces `Z ħ n → 0` and a bounded gap of the evolution (`split_root_gap_bound`).
  It keeps the tension with the classical limit: where the heat of the made states is at most `ℓ` with `ħZℓ → 0` the even
  fields do not depend on the time and there are no data, whatever the odd fields are (`split_no_small_heat`); with `ExpGap`
  and a heat of the size `log n`, none at all (`split_empty_of_expGap`, conditional on both). The larger slope is permitted,
  not demanded (`GowdyExistenceWith.split`). So what binds Root II is the heat floor, `ħZ ·` heat bounded below
  (`core_heat_floor`): the size of the heat of the made states on the lattice is the open quantity.
- The tie is ruled out (`RootIILimit/SplitTied.lean`, checked). The split statement with the odd fields required to be the
  even ones divided by `√Z` is false for every table, with nothing assumed (`not_gowdyExistenceSplitTied`,
  `not_rootIISplitTied`): a field smaller than one with a continuous limit by a factor tending to `0` is the identity in that
  limit (`W_eq_one_of_scale`), so the even fields are the identity against every test function of mean zero
  (`even_eq_one_of_tied`), the classical limit could follow only solutions that do not depend on `θ`
  (`const_of_classicalLimitEven`), and the tree has a vacuum solution that does (`wavy_vacuum_in_table`). `RootIISplit` itself
  is neither proved nor refuted. The heat floor in its true forms (`SplitFloor.lean`, checked): at every small `ħ` the heat
  is unbounded in the number of points (`split_heat_unbounded`); a floor at one `ħ` for all large `n` does not follow
  (`floor_model`); an odd insertion at the largest slope adds a bounded heat (`split_heat_square`). Thermal states
  (`ThermalCollapse.lean`, checked): with `Z` bounded below, at a fixed low temperature and a late time they collapse onto
  the lowest state exponentially in the number of points (`thermal_collapse`); nothing is said of the made states or of
  `Z → 0`. Record: `dag/plans/2026-12-23_missing_joins.md` section 29.
- The heat of the made states, read as a classical energy (`RootIILimit/{SpeedExact, DirQuiet, KickSign, HeatShort,
  HeatHecke, HeatDrop, TouchHeat, KickMoves, HeatBench}.lean`, each checked; `PictureJoins/LehmerTurn.lean` by hand). With the rate `ħZ(n+1)/2L` and the coupling `e^{−2τ}/(ħZ)²`, `ħZ` plays
  Planck's constant and `ħZ × heat` is a classical energy; an insertion that `RenSplit` permits changes it by an amount
  that tends to `0` on states where it is bounded (`split_insertion_free`), and a kick reaches the floor's size only at
  the size `1/(ħZ)`, which the statement does not permit (`kick_heat_le`). The commutator of the Hamiltonian with an
  insertion is the gradient of the insertion against the gradient of the states, exactly (`comm_exact`), so the necessary
  condition can be stated with no energy in it: for some field, test function and made state, the state's gradient along
  that field, times the rate, must not vanish (`core_dir_floor`, `split_dir_along`). On the linear lattice the `log n`
  sits in waves shorter than any fixed wave, and at the logarithmic point the floor's inequality holds while a field
  smeared with bounded weights is still (`log_point`). No mode flips more than `sinh²(t/2)` over the time `t`, the Wick
  distance of the Hecke step at `q = e^t`, and that is the least upper bound (`occ_le_sinh`, `occ_isLUB`): the lattice's
  form of Hecke's trivial bound, not of Ramanujan's. The evolved lowest state is heated by at most the drop of the lowest
  energy, still of the size `(n+1)²` (`heat_ceiling`). At a prime `p` the extreme flip over one touch, the boost of the
  vacuum's value `p + 1` and Hecke's trivial bound for a wave are one number, and Ramanujan–Petersson is that the waves'
  boost is at most zero (`touch_heat`; the last clause is the definition rewritten). On the lowest state the energy of a
  kick and the speed it gives a field are exact (`enN_kick_eq`, `kick_comm`), and an insertion on the table moves at every
  number of points (`kick_moves`). A mode of the linear lattice over a time `t` is one of Penrose's benches, an element
  of `SL(2, ℝ)` of trace `2 Re α`, and `boost (trace) ≤ flips ≤ boost (vacuum's value)` (`bench_chain`); the centre of the
  band, trace `0`, is where Lehmer's statement sits: no prime step of `Δ` is a quarter turn, proved below
  `396156469247999` (`no_quarter_turn_lt`), and Deligne with Lehmer is `|τ(p)| = 2p^{11/2}/cosh u` for a real `u`
  (`deligne_lehmer_iff_rapidity`). The amplitude work meets the made states in `RootIILimit/MadeAmplitude.lean` (by hand):
  the tree's one-site and two-site wavefunctions are integrals over imaginary time of a mode's response to insertions
  (`integral_two_site`), and the amplitude of a made state on its levels lies between the one-site wavefunction at the
  injected energy and the one with its heat added (`psi_le_madeAmp`, `madeAmp_le`). All of this is necessary conditions
  or statements at one number of
  points; the size of the table's heat stays between `log n` and `n²`. Record: section 30.
- Open, in order: the fields of `CoreInputs'` for a renormalisation inside the window (`Z ħ n → 0`, no faster than
  `1/(n+1)²`), where none is yet proved or refuted except `tests`: `UniformSpeed` there; the commutators from the energy
  bound (`VelocityCone`); seeds, one folium, equal-time cyclicity; slice, signal, locality; the decoupling; a normalisation
  of the insertions that gives the classical limit. Whether the statement should be `RootIIRen` with that window written in.
- **How the energy is to be read** (Tom, 2026-12-25: "the metric expands when energy is pumped into the lattice", "the flipping
  is energy", "that's why we have all the thermo derived"). The energy that goes into the lattice while the coupling `e^{−2τ}`
  changes is not a term to bound away. Classically it is the metric: the third function of the Gowdy metric has `λ_τ` equal to
  the energy density of `(P, Q)`, and `λ_ττ − e^{−2τ}λ_θθ = −2e^{−2τ}(P_θ² + e^{2P}Q_θ²)` (`LambdaEquations`,
  `Gowdy/Ricci.lean`, with `gowdy_isVacuum_iff`). On the lattice the same law holds for the energy above the lowest state,
  whose rate is `−2(⟨V⟩ − ⟨V⟩_lowest)` (found by the `UniformTimes` builder, not yet a stated theorem), and
  `lowest_not_followed` says the state leaves the lowest one as that happens: that leaving is the flip. The tree's
  thermodynamics is the statement of it: the flip rate is the temperature (`RH.FlipTemperature.flipRate_eq_temp`), heat per
  step (`RH.HeatStep`), the cost per flip (`RH.HorizonHecke.photon_cost`), the entropies of the hole
  (`RH.FabricEntropy`), `κ = Ω sinh η` (`ThermoHalf`), and the first law `dM = (κ/8π)dA + Ω dJ`
  (`RH.GravityLaw.Horizon.first_law_mass`).
- **The first law of the lattice** (`RootIILimit/Flip*.lean`, checked; nothing assumed beyond `ħZ > 0`, `L > 0` and a
  normalised state of the form domain). `gowdy_first_law`: `dE/dτ = −2ρε⟨V⟩` for an evolved state, the same for the lowest
  state (pure work), and for the heat `Q = E − E₀ ≥ 0`, `dQ/dτ = −2ρε(⟨V⟩ − ⟨V⟩_lowest)`. The flip is the energy: `Q` is the sum
  over the excited levels of the height of the level times its probability (`heat_hasSum`), `gap × flipProb ≤ Q`
  (`gap_flip_le_heat`), `Q = 0` exactly when the state has not flipped (`heat_eq_zero_iff`), and the lowest state of any time
  has flipped within every later interval (`flips_at_once`). The energy is the metric: the lattice's mean `λ`, with `λ_τ` the
  expected energy density, obeys the circle-integrated law of the classical `λ` in expectation (`lattice_lambda_law`,
  `circle_lambda_law`), and the flips are the part of `λ` above the zero-point part (`heat_lambda`). The direction: it is
  along `−τ`, in which the symmetry torus grows, that energy goes in and `log g_θθ` grows at `(energy density − 1)/2`
  (`circle_expands`); along `τ` the total energy never increases (`gowdy_energy_antitone`).
- **A field needs the heat** (`FlipGap.lean`): with `Z` bounded below, if a limit of the lattices has the clauses of a field
  then the heat of the states made by insertions is not bounded uniformly in the number of points
  (`heat_unbounded_of_field`). `UniformEnergy` there would make every state made by insertions the same state up to a phase
  (`collapse_of_uniformEnergy`). So `UniformEnergy` is not a target; it is what a universe with nothing in it looks like.
- **The hole's thermodynamics are readings of its Gowdy fields** (`RootIILimit/Thermo*.lean`, checked; classical, one family):
  at the outer horizon `lim e^{(λ+τ−2P)/4} = κ₊`, `−lim Q = Ω₊`, `∫λ_τ = 2√(M² − a²) = κA/2π = 4TS`, the area, `J` and `M`
  as integrals of the fields (`outer_reading_iff`), and the readings satisfy `dM = (κ/8π)dA + Ω dJ` with heat term
  `(E/4)dA/A` (`hole_gowdy_first_law`: the tree's first law with each letter a reading, not a derivation from the Gowdy
  equations). The energy of the hole's metric is four times temperature times entropy; it is not the mass, and its change is
  not 'heat plus work' (`energy_is_not_the_mass`). The hole's path approaches the horizon at the flip rate `T₊` in the
  tortoise time (`flip_rate_outer`), and `κ₊` is the only such rate in any tortoise coordinate of the interior
  (`tortoise_rate_is_gravity`, `ThermoTort*.lean`, checked); the zeroth law (`HoleEnd.zeroth_law`); `M` and `J` as Komar
  integrals over the outer horizon (`komar_mass`, `komar_spin`).
- **Temperature, entropy and the lattice's heat, joined on the linear lattice** (`RootIILimit/Heat*.lean`, checked; Tom: "we
  have to join the temperature and entropy and lattice heat"). On the mode equations of the linear Gowdy lattice: the flip of
  a mode is Bogoliubov's number, `|α|² − |β|² = 1`, and its heat is the frequency times `|β|²` (`heat_eq_occ`), the mean
  energy of an explicit wave function that starts in the lowest state (`psi_energy`); the probability that nothing has
  flipped is `∏ 1/|α_k|` (`survival_prod`); the entropy is that of the count of quanta in a pair of modes (`pair_law`); the
  temperature by detailed balance is the tree's Planck relation (`occ_planck`, with `planck_of_bogoliubov`). The first law:
  `dQ = Σ T_k dS_k + Σ B_k dW_k` at every time (`modes_first_law`), with `T dS/dt` the kinetic less the potential energy. The
  floating-point pattern is a theorem (`flips_not_heat`): the number of flips, their entropy and the probability that
  nothing has flipped are bounded for every number of points, and the heat lies between two multiples of `log n`. Toward
  the singularity the temperature of a fast mode tends to `1/2π`, which in the tortoise clock is `κ/2π`, the temperature of
  the tree's Hawking packets (`late_temp`, `hole_temp`). To keep with it: `dQ = T dS + B dW` is the chain rule once `T` is the
  conjugate of the entropy, its content being `Q = W|β|²` and `T dS/dt = K − V`; the two temperatures agree by two separate
  computations and Hawking radiation is not derived from the lattice; the hole's `4TS` is not the heat of a gas of modes at
  its `T` and `S` (that gas has an eighth of it, `hole_gas`). On the table the dynamics of the flips is not proved: a bound on
  the entropy of the flips (`UniformFlipEntropy`, named) does not bound the heat (`entropy_not_heat`).
- **Temperature, entropy and heat on the tree's own lattice** (`RootIILimit/Gibbs*.lean`, checked; every finite number of
  points, nothing assumed). For every state of norm 1 in the form domain and every temperature, the entropy of the flips is
  at most the heat over the temperature plus the logarithm of the partition function of the one-box method, with equality
  exactly for the thermal weights (`flipEntropy_le`, `flipEntropy_eq_iff`, `thermZ_eq`). Along the thermal states
  `dQ = T dS` (`thermal_dQ`); every positive heat has exactly one temperature, and the thermal weights have the most entropy
  at that heat (`exists_temperature`). With the coupling of the Gowdy lattice running, `d(ρQ) = Θ dS − 2ρε(⟨V⟩ − ⟨V⟩_lowest)dτ`
  for thermal states (`gowdy_thermal_first_law'`), the work term in the form of `gowdy_first_law`. The flips, the entropy and
  the heat of any state: `h(flipProb) ≤ entropy ≤ heat/T + log Z` and `gap·flipProb ≤ heat` (`flip_heat_entropy`). This
  entropy is that of a measurement of the level, not von Neumann's; nothing says the evolution thermalises. For a mixture of
  levels thermal at one time and carried by the evolution, the mean of `e^{−W/ϑ}` is the ratio of the partition functions, and
  the mean work is at least the change of the free energy (`RH.LatticeWork.gowdy_work_identity`, `gowdy_second_law`, join 670); its heat later has
  exactly one temperature, and the thermal entropy there is at least that of the start, in either direction of time
  (`gowdy_entropy_rises`, join 671). No bound on
  `log Z` uniform in the number of points is proved.
- **One pair of equations, three bodies** (`Gibbs*`, `ActionHeat*`, checked): the lattice's thermal states, the anti-de Sitter
  hole (the tree's `entropy_of_action`) and the rotating hole (from its Gowdy readings) each satisfy
  `S = βE − βΩJ + log Z` and `d log Z = −E dβ + J d(βΩ)` (`three_bodies`). For the rotating hole `log Z = −βM/2`, and the
  energy of its metric is `E = 4TS = 4(M − ΩJ − G)` with the free energy `G = M/2` (`hole_ledger`); `E = S_R/(πM)`, so the
  extremal hole has no energy and no right entropy (`extremal_limit`). The equations are the Legendre relation, which any
  family with a first law satisfies; the bodies are not the same (`hole_not_thermal`, `rotating_not_thermal`), and the
  rotating hole's Einstein action is not computed.
- **The lattice's modes at a temperature** (`Planck*`, checked; linear lattice): the thermal heat and entropy are bounded for
  every number of points (`thermal_uniform`), unlike the zero-point energy and the heat of the evolved lowest state; per unit
  length of a long circle they are `(π/6)T²` and `(π/3)T` over the speed (`thermal_density`); the tree's Cardy formula is that
  entropy for two directions of motion at `T_L`, `T_R` with `c = 1`, and with `c = 12J` and the hole's temperatures it is a
  quarter of the area (`hole_entropy`; `c` and the temperatures are inputs). The mean number of a mode at the flip
  temperature is the function of the tree's Hawking limit (`thermal_eq_hawking`).
- **What the lattice inputs force on the statement** (`Seed*`, `SeedRun`, `Slice*`, `Billiard*`, `Speed*`, checked; all for
  insertions of slope bounded in the number of points). `CoreInputs'` forces the gap of the lattice to close like `1/n`
  (`gap_closes`), and the gap is bounded below at weak coupling (`weakGap`), so `Z ħ n → 0` as `n → ∞` (`core_Z_zero`) and
  `Z = 1` is excluded (`no_core_one`). Under `Renormalised` no field has both the evolution clause and the field's clauses
  at small `ħ` (`renormalised_no_field'`): the core of `RootII'` cannot be met with such insertions (`RootII'` itself is not
  refuted; `Renormalised` does not bound slopes). If `ħ Z (n+1)² → 0` the limit stands still (`still_weak`); if `Z` grows
  faster than `√n` every smeared field is a number and `signal` fails (`gowdy_all_but_signal`); a ceiling `ħZ = O(log² n)`
  (`root_ceiling`). So for `RootIIRen` the renormalisation must run: `Z ħ n → 0`, no faster than `1/(n+1)²`. The clauses do
  not force the classical limit (`BilliardClassical`): the insertions need a normalisation as `n → ∞`.
- **The generation step at the ramified prime** (2026-12-26, `Vendor/Whole/Dec26/LongWaveFricke/`, `RH.LongWaveFricke`, standard
  axioms; Tom: "then the missing link"). TouchHeat's open link asks the step from one generation to the next to act by the Hecke
  operator at `p`. At the ramified prime of a definite algebra that operator is one element, the uniformiser, whose matrix is
  Fricke's (`RH.HalfTurns.uniformiser_is_fricke_jB`). The lattice's long-wave bench over one touch tends to the vacuum's boost
  `diag(1/√p, √p)` as `ω → 0`, uniformly in the mode (`bench_close`, `bench_tendsto`, `longBench_touch`), and that boost followed by
  Penrose's crossover is `(1/√p)` times Fricke's matrix (`longBench_mul_cross`, `fricke_limit`), so the FLT tree's uniformiser is
  `√p` times the long-wave step times the crossover (`uniformiser_is_longwave_cross`; unconditional at `167`). Not claimed: a Hecke
  operator of the interacting lattice (the unfolded lattice has one since 2026-12-29, `RH.HeckeUnfolded`, below), or that the generation step is this product. At every prime, where the points are relabelled together: what makes the sum over the `p + 1` covers is that
  nothing depends on the labels of the torus; a rule on the covers that forgets them is a multiple of `T_p` (`RH.LatticeWork.gravity_forces_hecke`, join 684, 2026-12-31). On the table lattice, where each point has labels of its own, that operator commutes at no coupling (`heckeAll_never_commutes`); gravity has no such freedom: the axes of the torus are symmetries of the metric only if they are the same over all of space (`axes_fixed`, `space_forces_hecke`, join 686).
- **Where the uniformiser goes: the sign of each functional equation** (2026-12-26, `Vendor/Whole/Dec26/EichlerW2/RootNumber.lean`,
  `RH.EichlerW2`, standard axioms; Tom: "chase it to where it goes"). On the Brandt module the uniformiser `1 + i` acts on each
  eigenvector by its eigenvalue at 2 (`ρ_piH_fvec`), so `W₂` acts on each eigenform of Eichler's link by `w 2^{n/2}`
  (`eichler_link_fricke`), and `Λ₂(s) = 2^{s/2} Λ(g, s)` satisfies `Λ₂(k − s) = i^k w Λ₂(s)` (`functional_equation_sign`, from
  Mathlib's FE pair and `W₂ = S · diag(2, 1)`). The root number is the uniformiser's sign; `ε = −1` forces `L(g, k/2) = 0`
  (`central_zero`), and it happens at weight 14 (`weight_fourteen_central_zero`; the kernel gives `heckeTr 12 2 = 0`). The touch
  `½ log 2` is the factor `2^{s/2}`, and the reflection is Li's `w ↦ 1/w`. Not claimed: zeros on `Re s = k/2`; primes other
  than the ramified one.

**The rotating hole inside this statement** (2026-12-24 evening and 2026-12-25; each module has its `Axioms/` file).
- The interior of the hole is a Gowdy space-time. `KerrInterior`, `KerrMirror`: the two wedges where the area of the symmetry torus
  is a time. `KerrWhole`: the whole interior in one chart with the bulk time `u` (`kerr_whole_isVacuum`,
  `kerr_whole_fieldEquations`). `KerrVelocity`: it reaches its horizon with asymptotic velocity `1`.
- The classical clause on a domain of dependence: `ClassicalLimitOn` (`HoleLimit.lean`), a proposition about the quantum theory.
  `ClassicalLimit.followsOn`, `ClassicalLimitOn.kerr`, `kerr_hypotheses_met` (a hole `M : a : k = 41 : 9 : 40` meets the hypotheses).
  Not there: a proof of `ClassicalLimitOn`, or of it from `ClassicalLimit`.
- The path of the hole crosses the walls. It leaves every copy of the table (`HoleTable.rung_leaves_every_copy`) and meets a wall
  after every time (`WallCrossing.crosses_for_ever`). A wall crossing is a relabelling of the two cycles of the torus
  (`pullback_cycleChart`, `rel_isVacuum_iff`). `ClassicalLimitWalls`: the clause without the hypothesis on the table, a proposition;
  `ClassicalLimitWalls.kerr`, `rung`. The path closes up under a cycle of `W` with the period `ℓ(p) = 2 arcosh x` of a Pell equation
  (`HoleBilliard.hole_cycle`, `rung_closes_up`), and `ℓ(p)/log p` is irrational (`two_clocks`). Not there: a proof of
  `ClassicalLimitWalls`; the order in which the walls are met.
- The lattice on which a wall between neighbouring points can be followed: `UnfoldedLattice` (the points in the half-plane, one
  common relabelling; `hamU_isSelfAdjoint`; at coupling `0` it has no lowest state, `no_ground_state`). It has a unitary evolution at
  every number of points: `exists_unfoldedFlow`, `exists_unfoldedGowdyFlow` (`UnfoldedFlow.lean`, through `FormFlow/`, the evolution of
  a form that depends on the time with no basis of eigenvectors). **The first half of Root II holds on it, and there universes may cross the walls** (2026-12-31, join 693, `Vendor/Whole/Dec31/UnfoldedLimit/`, no hypothesis): on
  `⌈ħ^(−1/49)⌉` points every periodic Gowdy vacuum metric that no relabelling fixes as a whole at any time is followed by unit states (`RH.GravityLaw.UnfoldedLimit.everySolutionU`, `unfolded_follows`); the case of one copy of the table
  is contained (`moves_of_inTable`), and a metric that lies across `|z| = 1` is followed (`wavy_followed`). **So does the second half** (2026-12-31, join 736, `Vendor/Whole/Dec31/UnfoldedOnly/`): the states have bounded energy, and what such states follow solves Einstein's field equations for `P`, `P'`, across the walls
  (`RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, no hypothesis; `onlySolutionsU`, `wavy_both`). **And so do all of Einstein's vacuum equations** (2027-01-01, join 782, `Vendor/Whole/Jan01/UnfoldedMomentum/`, `RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, no hypothesis): with the energy of the metric's waves and momentum zero over every stretch of time the states follow every such vacuum metric and only vacuum metrics, for metrics that meet the walls in a null set of space and time.
  **On a wall** (2027-01-01, join 784, `Vendor/Whole/Jan01/OnTheWall/`): the second half for `P`, `P'` needs no condition on the walls (`RH.GravityLaw.OnTheWall.onlySolutionsAll`, `rootIIAllWalls`, no hypothesis), and polarised vacuum metrics are followed if at no time `P` is the same all round the circle (`polarised_followed`).
  Not there: the momentum constraint for metrics on a wall on more than a null set; in the first half the metrics that a relabelling fixes as a whole at some time, but for those polarised ones. Propositions, not proved: `UnfoldedLimitClause`, `DecouplesU`.
- The covers of the symmetry torus act on the family of quantised theories: a cover of degree `N` multiplies `ħ` and the circle by
  `N` (`CoverPlanck.flow_cover`, `classicalLimit_cover`); a cover of a cover of a space-time is a cover (`CoverCompose.lean`).
- The Hecke operators act on the interacting lattice (2026-12-29, `RH.HeckeUnfolded`, `Vendor/Whole/Dec29/HeckeUnfolded/`): on the unfolded lattice the
  diagonal `T_p`, the same map at every point, commutes with `hamU N ε` at every coupling (`heckeU_commutes`) and with a unitary evolution of the Gowdy wave
  map (`exists_hecke_gowdyFlow`); at the shapes of a space-time at the lattice points `log p` later it is the sum over the `p + 1` covers of degree `p`
  (`heckeDiag_sampled`). On the table lattice, for two or more points, the diagonal `T_p` is a symmetry at no coupling (`heckeAll_never_commutes`) and `T_p` at
  one point only at coupling zero (`heckeOne_not_commutes`). Finitely many points; no open input is discharged.

| link | statement | status | Lean |
|---|---|---|---|
| A3 | Horizon quantities from the metric: Killing horizon, `κ`, area, first law | **proved for the listed quantities** | `Root.KerrPath` (35 clauses, no hypothesis): `horizon_radius` (the surfaces `r = const` are null exactly at `rp`, `rm`), `tendsto_surfaceGravity`, `area_eq_integral`, `first_law`, `smarr`, `first_law_of_metric` (`Horizon`). The Penrose process on these objects (`RH.PenroseProcess`): `mass_sq_two_horizons`, `christodoulou`, `area_grows_iff`, `superradiant_iff_area`, `extractable_le` (`M − M_irr ≤ (1 − 1/√2) M`); every even dimension, `mp_first_law`. `M` and `J` as Komar integrals over the outer horizon, from the hole's Gowdy fields (`HoleEnd.komar_mass`, `komar_spin`, `Vendor/Whole/Dec25/RootIILimit/ThermoTortKomar.lean`) |
| A4 | Dynamics on the hole: the wave equation of Kerr, its separation, geodesics, scattering | **in part** | `separation`, `cas_cms_eq_nearOp`, `casimir_eq_neg_lap_iff` (`KerrWave`); `photonOrbit_iff_BL`, `carter_const`, `isco` (`KerrGeodesic`). Scattering (`Greybody`): `hole_flux` (`ω(1 − R̄R) = (ω − mΩ₊) T̄T` for the reflection and transmission coefficients `R`, `T`), `superradiant_iff`. **Mode stability on the real axis** for the scalar wave, every `0 ≤ a < M`, real `ω ≠ 0`, `ω ≠ mΩ₊`: `hole_noMode_all` (`Greybody/ModeStability.lean`, by Whiting's transformation), so `exists_hole_scattering_all`, `holeR_gt_one` on the band, `hole_area_increases_all`. Not there: spin `±1`, `±2` (Teukolsky), complex frequencies, the extremal hole (`NoModeP` is a hypothesis on its band). The near-region Casimir comes out as `−s(1−s)`: on `Re s = ½` no integer azimuthal number, and no boundary condition selects `s` |
| C1 | More than one point of space: the points coupled through the constraint's gradient terms, decoupling near the singularity | **proved at every finite number of points** | §1, B8: `many_points`, `many_points_vacuum`, `lamN_decoupling` (`ManyPoints`, with the coupling `ε∑d²` chosen, not derived); `exists_gowdyFlow`, `flow_decouples`; Gowdy derived from Einstein's equations (`gowdy_isVacuum_iff`, `asymptotic_velocity`, `points_decouple`) |
| C2 | The construction: a state space and dynamics for the metric | **for the Gowdy metrics: proved on the lattice, with `ħ → 0` on `⌈ħ^(−1/49)⌉` points; open** at a fixed `ħ` with the points taken to infinity | `rootIIJoint` (above); the earlier form `RootII`. `ManyPoints.continuumExistence_of_core`: `ContinuumCore T` gives `ContinuumExistence T`, and `ContinuumCore` is a theorem (§1); so is the first half of `RootII` (`RH.GravityLaw.FreeString.circleExistence`). Open: the quantised Gowdy wave map |
| C3 | The classical limit is Einstein's equations, with Newton's constant determined | **proved for the Gowdy metrics, both ways**: the quantum lattice follows every solution in the table, and what states of bounded energy follow solves the field equations for `P`, `P'` (`rootIIJoint`); with energy that of the waves and total momentum zero, all of Einstein's vacuum equations (`rootIIVacuum`). **Open**: the metric with no symmetry, Newton's constant. Since 2026-12-31 also for probabilities: every finite one on such metrics is followed by a pure state, and superpositions are mixtures (`RH.UniverseMix.rootII_mix`, `superposition`); and every metric of positive weight in a finite mixture that is followed is a solution by itself (`RH.GravityLaw.MixConverse.only_mix`, `rootII_mixtures`). With no condition but bounded energy, what is followed is exactly Einstein's equations with streams of light as the source (`RH.RipplesLight.rootII_light`) | `RH.GravityLaw.EinsteinLimit.rootIIJoint`, `rootIIVacuum` (2026-12-31), `einstein_limit_rate`, `einstein_limit`, `wave_followed` (2026-12-30): the lattice of quantum tables satisfies the clause `ClassicalLimit` of `RootII`, no hypothesis. `einstein_dust_iff_poisson`, `newton_acceleration` (`Linearised`): Newton from the weak field, with `κ = 8πG` put in |
| C4 | The weak field: a massless spin-2 field with two polarisations | **proved classically** | `first_order_ricci`, `planeWave_null_or_gauge`, `finrank_graviton`, `spin_two` (`Linearised`). On the lattice of the 24 ways as well (`Vendor/Whole/Dec30/ThesisDirac`): a curvature of the ways that no move of the sites changes to first order, equal to `linRicci`'s for quadratic fields (`wayCurv_is_linRicci`), and `= κ` times the load on every way exactly if Einstein's weak equation holds (`ways_weak_einstein`); no such rule that reads finitely many ways gives the field a mass (`long_waves_free`). The rule is that of Regge's calculus (`RH.WaysJoins.regge_is_wayCurv`, `Vendor/Whole/Dec30/WaysJoins`), and of the twelve lengths of a site ten are the metric, free, and two are heavy (`left_over_twelve`, `free_iff_metric`). On the lattice the two polarisations run at `1 ± c q²` times the speed of light, `c = |a⁸ + 14a⁴b⁴ + b⁸|/12` in the spinor of the direction (`waves_part`, `speeds_near`, `split_spinor`); Hurwitz's units allow no other form (`forced`), and on the rung `m` the number is a coefficient of the Hecke eigenform `η(2z)¹²` (`rung_split`, `rung_eigenform`), at a prime a trace of Frobenius (`split_is_frobenius`); every wave of it is `e^(−at)` times a turn, `a` real and not 0 (`spins_and_grows`). On every odd rung with `N(m) ≠ 0` both waves are there (`rung_waves`), and the third rung has every wave of the first (`first_and_third`). It is not reached by a flow; nothing quantised |
| C5 | Entropy from a count: `exp(A/4)` states | **open**; on the fabric's holes not as an exact count of equally likely states | `entropy_of_action` (`AdsHole`) is the Euclidean action, not a count. Since 2026-12-30 (`RH.ShannonGravity`, join 559): for algebraic `λ`, `q` `exp(A/4)` is transcendental, so `A/4 ≠ log W` for every whole `W` (`area_ne_log`, from the named `OAISchanuel`); `A/4` is the limit of the Shannon entropies of the thermal numbers of quanta (`area_is_shannon`, with `c = 12J` and the temperatures as definitions); the quantised lattice has a state in its first `W` levels with that entropy exactly when `A/4 < log W` (`gravity_carries_area_iff`). The count itself (`RH.StateCount`, join 563): one free field has fewer than `e^(A/4)` pairs of states up to the levels `6M⁴` and `6(M⁴ − J²)`, and the logarithm reaches `A/4` as `M` grows, at every spin (`holeCount_lt`, `holeCount_ge`); so do the theories on `E₈` and Leech (`e8_counts`, `leech_counts`); the interacting lattice needs a number of points that grows like the area over `log E` (`points_need_area`). The two levels are fixed by the areas of the two horizons, read from the hole's Gowdy fields, and `12J` comes out as the length of the circle, the same in both directions (`levels_from_areas`, `levels_of_readings`, `circle_of_readings`, join 568); the field is the linear lattice's from some number of points on (`hole_on_lattice`, `area_on_lattice`). Left, put in and not derived: that the inner horizon carries the difference of the two directions; one field and not two; that the interacting lattice has the linear lattice's vibrations among its excited states (not next to its lowest one: its first gap stays bounded at every coupling, `RH.StiffLattice.gap_bounded`, join 571, while vibrations are expected to go up like `√ε`); that a state of it is the hole (the metric's energy `E` is not the energy of the levels) |
| C6 | Hawking radiation from a quantum field on the hole | **in part** | `KerrPath`'s last clauses: the wave operator of `kerrBL` on a separated mode is the radial operator, and for wave packets of the outgoing mode the mean number of particles tends to `1/(e^{q/T} − 1)`, `T = κ₊/2π` (`Bogoliubov.hawking_kerr`); with `Ω` and `κ` read off the metric, neither relation assumed (`Bogoliubov.hawking_metric`). The packets are functions of one variable and are not shown to solve the wave equation of `kerrBL`. With the hole's own coefficients: `hawking_greybody`, `emission_pos` (`Greybody`). Not there: that the particles reach infinity with probability `greybody` |
| C7 | Matter and the unification: Yang–Mills on a dynamical metric, and a Brandt or Hecke object carried into a 4D theory | **open**; its first case, one point of space, is **proved** (2027-01-02, join 1124): `RH.ColourRoot.walls_with_colour`, the `SU(2)` field in a closed universe leaves the quantum states near the singularity the Hecke waves | OpenAI's `JointExistence` is on flat `EuclideanSpace ℝ (Fin 4)`; at strong coupling a 4D lattice observable does carry Hecke eigenvalues (`hurwitz_loop_fourD`), and each wave's Frobenius elements sample the one-link Wilson law of SU(2) (`RH.GLnGalois.wilson_of_wave`, accepted Lean); neither gives a 4D theory at weak coupling. On a dynamical metric the **classical** field is proved since 2026-12-31: the radiation of every closed universe is an `SU(2)` field that solves Yang–Mills on the metric together with Einstein's equations (`RH.GaugeUniverse.isGaugeUniverse_iff`, `every_universe_has_a_field`); the quantum theory there is untouched (last bullet of this section) |

Also in the folder, not tied to one item: `Friedmann` (Einstein's equations for FLRW ⇔ the Friedmann equations, `einstein_iff`;
bounces, de Sitter, the sheet swap `a ↦ 1/a`), `TwoDim` (the half-plane is Einstein, its geodesics, `waveOpC = −hypLap`, the
tile's area `π/6`), `AdsHole` (Hawking–Page from the action, `hawkingPage_action`; the AdS temperature joined to the tree's Hecke
factor, `hecke_horizon_of_einstein`).

**The root, 2026-12-27** (`RH.PastExtremal`, `Vendor/Whole/Dec27/PastExtremal/Root.lean`; Tom: "what should be the root be for our proof", "Write it"). Both open targets are one statement about a step with a vacuum read at `q`: every state above the vacuum is past extremal, its hole `(q + 1) l / vac` with spin `√q/2` in the band, the vacuum alone outside it (`Step.Root`, `Step.StrictRoot`, `vacuum_two_horizons`). Root I's `RamanujanPetersson` is the root on the odd Hecke waves (`rp_iff_root`); the gap of §2 is the strict root at one `q > 1` in every large volume (`uniformGap_iff_root`, from `uniformGap_iff_past`). It is proved on the supersingular network at every prime level (`every_level_root`); on the odd Hecke waves, since `RamanujanPetersson` is proved in accepted Lean (`RH.GLnWaves.ramanujan_of_gln`); and on the lattice wherever the gap is, by the equivalence: SU(2) at `β ≤ 11/25`, SU(3) at `β ≤ 3/20` and every SU(N), `N ≥ 4`, at `β ≤ 1/6` (written out first for `2/5` and `1/14`, `root_two_fifths`, `root_fourteenth`). The equivalences are restatements: they put the two inputs in one statement and made neither easier. The waves' half is now proved; the gap at weak coupling is what is left of it. `WaveZerosOnLine`, `LimitsAreArea`, `ContinuumCore` and Root II are not covered.

**The root carried over, 2026-12-27** (`Vendor/Whole/Dec27/PastExtremal/CarryOver.lean`). To the lattice: at the matched coupling one `SU(2)` link has the network's ratio `2√q/(q + 1)` (`link_is_network`), every excitation in every volume has at most its fourth power (`excited_at_network`), and one box paying the vacuum's share below that ratio makes every larger side a strict root (`su2_root_of_box`); `SU(N)` with the quark's link (`colour_root_of_orbits`), where the network behind `q` would be the definite `U(N)`; its root holds since 12-31 on constantterm/gln's purity where Frobenius has different eigenvalues (`RH.GLnRoots.unitary_root`). To the waves: only through closure (`wave_root_of_network_limit`, `rp_of_network_limits`), an equivalence since the network's values fill the band (`NetworkDense`, a theorem for every prime, `RH.SerreLaw.networkDense_supersingular`). What is left is link 5 of §2 as one box. Both made exact the same day (`PastExtremal/OneBox.lean`, `Serre.lean`): one box with defect `u`, `80u < netRatio(q)^{L₀}`, or a condensate `1 − ε` with `160ε < netRatio(q)^{L₀}`, gives the gap for every `SU(N)` (`root_of_box_defect`, `uniformGap_of_condensed_at`); and `NetworkDense` follows from Serre's moments on the networks' spectra (`networkDense_of_serre`), which are Eichler's trace asymptotic at every level (`SerreMoments`), a theorem since 2026-12-28 (`serreMoments_supersingular`). The way there: the first moment, the same day: at every prime level `p ≥ 5` the supersingular network's trace at `ℓ ≠ p` is at most `(ℓ + 1) · deg Φ_ℓ(X, X)` (`RH.PastExtremal.TraceBound.every_level_trace_le`); the higher traces were reduced the next day (`PastExtremal/HeckeRelation.lean`, `SupersingularSerre.lean`): the modular polynomials satisfy the Hecke relation `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}} Φ_{ℓ^{m−1}}^c` over `ℤ` (`resultant_eq`), the diagonal `Φ_N(X, X)` is nonzero at every level, the square ones included (`diagPoly_ne_zero`), and `SerreMoments ℓ` holds for the supersingular networks once a loop of the cyclic matrix `c_m` sits at a root of `Φ_{ℓ^m}(X, X)` (`serreMoments_of_cycDiag`). That diagonal follows from the relation read mod `p` (`HeckeMatrix.serreMoments_of_entryMult`) once the network's entry is the root multiplicity of `j(y)` in `Φ_ℓ(j(x), Y)`. That entry is proved the same day (`PastExtremal/EntryMult.lean`, `entry_eq_rootMult`, from the FLT body's norm formula along `κ(j) ⊂ κ(j, j_ℓ)`), so `SerreMoments ℓ` holds for every prime `ℓ` with no hypothesis (`serreMoments_supersingular`), and `NetworkDense` with it. Two primes at once the next day (`Dec28/SerreLaw/Coprime.lean`): the Hecke relation at coprime levels, `Res_Z(Φ_M(X, Z), Φ_N(Z, Y)) = Φ_{MN}` over `ℤ` (`resultant_coprime`), gives `c_a(T_q) c_b(T_r) = N_{q^a r^b}ᵀ` on the networks and `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]` for primes `q ≠ r` (`RH.SerreLaw.pairTrace`), the thesis's fixed-pair input at `q ≠ r`. The same pass gives the joint law (`Dec28/SerreLaw/JointLaw.lean`): the joint eigenvalue pairs of the two networks equidistribute in `μ_q ⊗ μ_r` (`RH.SerreLaw.jointLaw`). With one prime twice (`same_trace`, the tree's walk counts) and the class-number normalization, this is the thesis's fixed-pair input on the actual networks (`RH.SerreLaw.fixedPair_error`). Its one consumer, ported tower-free, runs on the networks: their twisted `V`-trace Gram tends to the diagonal prime packing `Σ_{n prime power} ‖e(n)‖²` for every summable edge family (`RH.SerreLaw.twistedTraceGram_tendsto`), the prime side of Weil's explicit formula once `e` is the thesis's Pólya edges. The edges are ported on the tree's own Pólya kernel, and the networks' Gram tends to the Pólya prime energy of every window (`RH.SerreLaw.twistedTraceGram_tendsto_window`). Joined to the Weil form (`Dec28/SerreLaw/WeilJoin.lean`): `W_x(g) = archPart g + E(g/Φ) − diagEnergy(g/Φ)` on every window, so the networks' Gram plus the pole and archimedean terms, less a diagonal potential, tends to `RH.Thesis.weilForm x g` (`RH.SerreLaw.weilForm_network`), and RH is the statement that the networks' limit is at least `diagEnergy(g/Φ) − archPart g` (`RH.SerreLaw.rh_iff_network`). The diagonal is one potential, `V(w) = Σ_n (Λ(n)/√n)(Φ(w + log n) + Φ(w − log n))/Φ(w)`: `W_x(g) = archPart g + E(g/Φ) − ∫ g² V` (`RH.SerreLaw.weilForm_eq_primePotential`).

**Where the targets meet.** Five places, each a link of both chains:
- **Ramanujan.** The arithmetic built for the shtukas (§4) is `RamanujanPetersson` for the gravity waves (§1) and the spectral gap
  of the Brandt walks on the Yang–Mills side. For the walks it is proved at every prime level with no hypothesis (§4).
  Since 2026-12-25 it has a third instance, on the gauge group itself: the walk on `SU(2)` by the Hurwitz quaternions of norm
  `p` has, at spin `n/2`, the Hecke eigenvalues of weight `n + 2` and level 2 (`RH.EichlerLink.eichler_link`, every `n` and `m`),
  and its Ramanujan bound `RH.HurwitzWalk.RamanujanAtTwo` has the same shapes as the waves' (`ramanujanAtTwo_iff_no_two_horizons`,
  `_iff_local_rh`, `_iff_walk`: the walk's bound is `2√p/(p + 1)`, the Wilson factor at the bridge coupling and the inner
  horizon's angular velocity). Proved by the kernel at `p = 3`, spins 3, 4, 7; in general it is Deligne's bound at level 2,
  proved in accepted Lean: `RamanujanAtTwo` at every odd prime and every spin, with the equidistribution and the Sato–Tate law of the walk
  (`RH.GLnGalois.formsRamanujan_of_gln`, `hurwitzWalk_of_gln`, through `deligne_at_two_gives_all`).
- **The covers.** The Hecke operators are sums over the covers of the hole's symmetry torus, and the sum over all covers is the
  wave times its `L`-function (`wave_cover_sum`); the poles of each Euler factor are the horizons of the wave's hole
  (`euler_pole_iff_horizon`).
- **The stiffness.** The share of a hole's mass that can be mined is ym_gap's stiffness of the pair of horizons,
  `1 − irrShare = pairStiff` (`RH.PenroseProcess.mined_eq_stiffness`), and the Wilson loop on the lattice of OpenAI's statement is
  bounded by that stiffness (`wilson_le_stiffness`, §2). Since 2026-12-25 (`RH.ToricCode`, `SheetHole.lean`, `SheetRoot.lean`): the
  time sheet's pair is the hole with `M = Z/2` whose outer and inner horizons are the weights of the states without and with
  flux (`sheet_levels_flux`, `sheet_hole`); at strong coupling its mined share and its spin squared are at most
  `const · (1152 (1 − e^{−2β}))^{m²}` (`sheet_mined_le`, `sheet_spin_sq_le`), and at the matched coupling of `q ≥ 4·10⁸` the base is
  `9500 Ω₋` with `Ω₋ = 2√q/(q + 1)` the inner horizon's angular velocity of the prime's hole (`sheet_hole_at_prime`). Where the
  one-box input holds the share falls exponentially in the side (`sheet_mined_of_smallBox`). The root's `RamanujanPetersson` is
  the bound of every wave's Hecke ratio by that same `Ω₋` (`rp_iff_inner_omega`); the number is shared by the definition of the
  matched coupling, and no statement bounds a 4D observable by a wave's eigenvalue.
- **The class model.** The Brandt walks have a gap from Ramanujan. The step from the walks to the `ℤ⁴` lattice (`ClassDefect`)
  is open, and it is the one place a Brandt object could meet link 5 of §2. At a large Hecke degree the matched coupling is in the
  range where the 4D gap is proved (`RH.HeckeCoupling.matched_uniformGap`). Since 2026-12-25: ym_gap's class *block* models are
  not that place. `ClassBlockInput` and its eight variants are each equivalent to the decay of the two descent terms, with no
  class in it (`RH.YmGapSupplied.class_inputs_tfae`, `coarseClassInput_iff`), so Ramanujan cannot help with them; what is open on
  that route is `DescentDecay`. Reading A (`ClassTimeModel`, an equation between the transfer step and the half-step) is false for every `SU(N)`, `SU(3)` among them, since 2027-01-01: no fixed
  network carries the lattice in every volume (`RH.FixedNetwork.no_fixed_network_su3`; joins §842).
- **C7.** Yang–Mills on a dynamical metric is the statement in which the two targets are one. Since 2026-12-25 (`Vendor/Whole/Dec25/HurwitzGauge/`) a
  Hecke object is a gauge weight in Lean: the conjugation-averaged Hurwitz step on each plaquette. In two dimensions its
  Wilson loops and torus partition function are given by the level-2 Hecke eigenvalues, with an area law and nothing assumed
  (`hurwitz_loop_gap`, `hurwitz_torus`). In four dimensions `k ≥ k₀(p)` steps give a gap uniform in the volume
  (`hurwitz_fourD_gap`), but only because the weight is then nearly constant: the same theorem holds for any non-central
  element of `SU(2)`. A 4D observable does carry the eigenvalues (`HurwitzGauge/Obs*.lean`, checked): the Wilson loop of
  spin `n/2` round a `T × 1` rectangle, in any plane of any `(ℤ/L)⁴`, is `κ_n(p)^{kT}` up to an explicit error independent of
  `L` (`hurwitz_loop_fourD`), so at spins with `M² < |κ_n(p)|` its tension is `−k log|κ_n(p)|` to leading order in `k`
  (`hurwitz_tension`; some even `n` at every odd prime; `n = 6, 8` at `p = 3`), with `κ_n(p)` the sum over the `invDim n`
  eigenforms of Eichler's link; and for an even number `≥ 8` of steps the transfer operator is positive
  (`transferW_dens_nonneg`). It is the strong-coupling end and width one: the energy of two sources one lattice step apart.
  The loop theorem is generic (any nearly constant class weight; any non-central element): only the value `κ_n(p)` is
  arithmetic. No rectangle wider than one, no tension as `T → ∞` at fixed `k`, no trace formula joining loop and gap. The
  half of C7 on a dynamical metric has its first theorems, classical ones (2026-12-31, `Vendor/Whole/Dec31/GaugeUniverse/`): one `SU(2)` field, the same
  at every point of space, solves the Yang–Mills equations on the metric of a closed universe and is the source in Einstein's equations. No quantum
  field on such a metric, and nothing on its gap. Since 2027-01-01 the law of gravity there is any law that is a form and turns with the frame, and its number is the heat of its empty space (`RH.OneThread.one_thread`). C7 stays open.

## 4. The proved inputs, and what each feeds

All in Lean, standard axioms. Built here unless the entry says "accepted Lean".
- **RH, GRH, ERH.**
  - `RH.riemann_hypothesis` and `RH.generalized_riemann_hypothesis` (`lake build FinalCheck`): RH from OpenAI's ERH as ported
    (`RH.OpenAIERH.riemannHypothesis`), GRH from grh-compact's `New.grh`.
  - Alpöge's ERH on the tree's statements, by `rfl` (`RH.AlpogePortErh.erh`), and his Artin holomorphy and Dedekind's
    conjecture (`RH.AlpogePortTargets`); the two proofs on one shtuka (`RH.ProofStitch`).
  - Feeds: the waves' `L`-functions (B7: `DedekindFactor`, `WaveZerosOnLine`), every RH-equivalent door's hypothesis
    (`RH.TieOutFill`), Weil positivity at every level for `ζ`, `ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)` (`RH.FieldWeilLevels`). Since 2026-12-25 for every number
    field: the functional equation of the completed Dedekind zeta function and Weil positivity at every level
    (`RH.InputJoins.DedekindFE.completedDedekind_one_sub`, `weil_nonneg_field`).
  - Since 2026-12-26, an unconditional consequence of the elliptic RH (`curveL_zero_re_eq_one`): for every elliptic curve over `ℚ`, `|Σ_{p ≤ x} a_p log p| ≤ C x log² x` (`RH.CurveExplicit.curve_trace_sum_bound`, `Vendor/Whole/Dec26/CurveExplicit/`), by the wave's explicit formula made generic (`ExplicitInput`, `primeSum_bound`); the same statement for the waves is their open zeros input (`explicitInput_wave`, `RH.WaveExplicit.waveZerosOnLine_iff_primeSum`).
- **The shtuka, Ogg and Deuring line** (`RH.OggShtuka`).
  - Deuring both ways at every prime.
  - The reduction criterion an iff for `j = 8000, 287496, 54000`, and inert for `1728, 0, −3375, 16581375`.
  - `RH.ClosedPolynomial.hasse_8000`.
  - All 24 FLT inputs of the quaternion–modular bridge are theorems (`RH.FltInputs`, `FromFlt.lean`; 7,104 modules of the Fermat
    tree's own proofs built into `Vendor/FLT`). So Ramanujan holds for the supersingular Hecke family at every prime level `p` and
    every prime `ℓ ≠ p` with no hypothesis (`RH.FltInputs.ramanujan_every_level`), and Ihara's Riemann hypothesis for the
    supersingular 2-isogeny graph at every odd prime level (`ihara_rh_every_level`). The 59 theorems of the tree that took FLT
    inputs have them supplied (`Applied`, `AppliedInner`).
  - Ogg's theorem with no hypothesis: on the curves (`RH.OggTheorem.oggCurves`), in the rings (`oggRings`) and on the shtuka over
    every algebraically closed field of characteristic `p` (`ogg`). Deuring's Frobenius criterion (`RH.FltInputs.deuringFrobenius`).
  - Feeds: Ramanujan for the Brandt walks (§3), and Hartnoll–Yang's level-`p` model.
- **Hartnoll's arithmetic.** BKL's four other CM epochs are points of the level-`p` model at their inert primes (`cmEpoch_end`,
  `cm28Epoch_end`). The Schwarzschild epoch and the flux corner are the algebras `(−1, −p)` and `(−3, −p)`. Feeds: the
  billiard's arithmetic, at a prime.
- **The inversion path** (`RH.InversionPath`). One inversion `r ↦ a²/r` carries:
  - the code chain's hole to Kerr's;
  - Turok's turning points to a hole's horizons;
  - the sheet swap at 167 to an edge of `brandt167`.
  The Frey curve is the sheet-swap quotient (`frey_is_sheet_quotient`), with abc, Beal and Schanuel on it. Feeds: the Kerr side
  of A3–A4 and the arithmetic of the holes.
- **Yang–Mills existence.** OpenAI's `JointExistence` (§2).
- **BSD, the rank statement** (`RH.DensityFunctional.weakBSD_rat`, `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`). For
  every elliptic curve over `ℚ` the order of `L(E, s)` at `1` is the rank of `E(ℚ)`: OpenAI's `weakBSD`, its whole cone of 14,697
  modules compiled here. Mordell–Weil is Stoll's (`RH.MordellWeil`). From it (`WeakBSDApplied.lean`):
  - `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite (`curveL_one_ne_zero_iff_finite`, `curveL_one_eq_zero_iff`);
  - the parity of the rank: the sign of `Λ(2 − s) = w Λ(s)` is `(−1)^rank` (`sign_eq_neg_one_pow_rank`), so sign `−1` gives a point
    of infinite order (`exists_infinite_order_of_sign`);
  - with OpenAI's `EllipticRank.arithmetic`, every zero of `L(E, s)` with `Re s > 0` is on `Re s = 1` (`curveL_zero_re_eq_one`);
  - the theorems of `RH.BsdRank` and `RankJoins` that took `WeakBSD` as a hypothesis, without it; `L(E, 1) ≠ 0` for the Fermat cubic
    `y² = x³ − 432` (`curveL_fermatCubic_one_ne_zero`).
  - Feeds: the rank on the densities, `−rank E(ℚ)` as the residue of the excess (`rank_density_curve_unconditional`).
  - **Its Frobenius law** (`Vendor/Whole/Jan01/CurveSatoTate/`, 2027-01-01, join 843): inside the proof, for every curve, the Frobenius phases at the good primes
    are equidistributed in log windows for Haar measure on a full group (`RH.CurveSatoTate.curve_law`, `frobenius_law`). So the mean of `a_p²/p` is `1`
    (`second_moment`), the prime number theorem for `Sym² E` (`symSquarePNT`, no hypothesis), and Birch and Swinnerton-Dyer's product at the centre is
    Conrad's condition for the curve with nothing else assumed (`deepRHCentre_iff_conrad`).
  - **Congruent numbers** (`Vendor/Whole/Dec25/CongruentNumbers/`): every squarefree `n ≡ 5`, `6` or `7 mod 8` is the area of
    a rational right triangle (`RH.CongruentNumber.isCongruent_of_mod_eight`, from `isCongruent_of_mod_eight_eq_five`,
    `isCongruent_of_mod_eight_eq_six`, `isCongruent_of_mod_eight_eq_seven`). In each class `1, 2, 3 mod 8` an infinite family
    is not congruent (`not_isCongruent_mul_primes`, `not_isCongruent_two_mul_prime`, `not_isCongruent_prime`). Open there:
    Tunnell's criterion, which needs Waldspurger's formula for `L(y² = x³ − n²x, 1)`.
- **BSD, the leading coefficient** (**proved, accepted Lean**; `RH.StrongBSD`, `Vendor/Whole/Dec29/StrongBSD/`). OpenAI's `strong_bsd`, their release of 25 December, accepted by the comparator. Its source is in
  the tree (`Ports/OpenaiErh/OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean:72`), its build is deferred, and the tree uses it word for word as `StrongBSD E`. The order clause needs no
  hypothesis at all: `L(E, s)` has an entire continuation whose order at `1` is the rank, with a leading coefficient that is not zero (`RH.FiveProved.strongBSD_order_clause`). Feeds: the
  leading coefficient of the product of the densities (`density_leading`), and the order of Ш from the `L`-function (`sha_eq_of_continues`).
- **`GL_n` over number fields** (**proved, accepted Lean**: constantterm/gln, accepted on 2026-12-30 by Andrew Sutherland's comparator, standard axioms, no `sorry`; 129,496 files on Lean 4.34.1, not built here). Its
  statements are copied into `Vendor/Whole/Dec29/{GLnWaves, GLnGalois}/` and `Vendor/Whole/Dec31/{GLnSatoTate, GLnHasseWeil, GLnLanglands}/`. Feeds: reciprocity for `GL_n` at every rank (`RH.GLnGalois.reciprocity`), every symmetric power of an elliptic curve automorphic over every number field (`curve_symPow_automorphic`),
  several waves as independent plaquettes with the two-dimensional area law from the primes (`RH.DistinctWaves.distinct_waves_area_law`, for any different waves), the `SU(3)` plaquette from Loeffler's published form (`RH.SU3Form.loeffler_wilson`), Ramanujan's bound and the zeros on the line for every wave of the billiard (`RH.GLnWaves.ramanujan_of_gln`,
  `waveZerosOnLine_of_gln`), their Sato–Tate law (`RH.GLnGalois.satoTate_of_gln`), `Δ`'s `ℓ`-adic representation and Deligne's bound (`deligneDelta_of_gln`, `deligneBound_of_gln`), level 2 and the walk on SU(2)
  (`formsRamanujan_of_gln`, `hurwitzWalk_of_gln`), and rank 16 up to `CountCL` (`rank16_of_gln`), which is Chenevier–Lannes's published theorem (`RH.TreeStitch.ChenevierLannes`). Not in it: quantum unique ergodicity, BSD.
- **The Weil conjectures** (2026-12-28, 29). AxiomMath's proof, every dimension, compiled at this pin (`Ports/AxiomWeil`); it is not imported by `Vendor.lean`,
  because two of its names clash with the tree's. `RH.WeilDischarge.weilConjectures` discharges the tree's own statement of them, and with it every theorem that
  took it as a hypothesis; the Riemann hypothesis and Lang–Weil for every smooth proper geometrically irreducible variety over a finite field
  (`RH.WeilRH.riemannHypothesis`, `langWeil`). Feeds: Deligne's bound `|τ(p)| ≤ 2p^{11/2}`, proved in two halves since 2026-12-29. The tower identity
  `TowerLefschetz` is a theorem at every prime `p ≥ 5` (`RH.TowerShape.towerLefschetz`), and from it Weil II on the surface `{4A³ + 27B² ≠ 0}`, for the tenth symmetric power of the curve's monodromy, gives the bound
  (`RH.Sym10Weil.exists_sym10_hasDeligneConclusions`, `RH.RamanujanTau.ramanujan_tau_of_towerLefschetz`, `deligneBound_of_towerLefschetz`); the occurrence `Sym10Occurs` is not needed on that route. One Lean statement of both
  halves waits only on the twenty names that the two ports share. Feeds too the rank-16 rung, one prime at a time (`RH.WeilShtuka.SheafTowerAt`).
- **The even unimodular lattices** (2026-12-25). Classified at rank 8 (`RH.WittEight.mordellRank8`, `mordellR8`: `E8` alone), at
  rank 16 (`RH.WittSixteen.wittRank16`: `E8 ⊕ E8` or `D16⁺`) and at rank 24 (`RH.NiemeierClasses.niemeier`, `niemeierR`: exactly one
  of the 24 classes). The rank is divisible by 8 (`RH.WittSixteen.rank_dvd_eight`). At every prime the number of Kneser neighbours
  is `photonCount n p` (`card_nbSet_eq_photonCount`). Hecke's theorem at every rank: `Θ_L` is a modular form of weight `n/2`
  (`RH.ThetaEveryRank.hecke_every_rank`). Feeds: the rank-16 rung below, where `WardBalanced16` and reciprocity no longer take a
  hypothesis.
- **Sphere packing** (`RH.PackingJoins`, in OpenAI's constants, with Math Inc's proofs in the build). The packing constants in
  dimensions 8 and 24 (`spherePackingConstant_eight`, `spherePackingConstant_twentyFour`); the kissing numbers `240` and `196560`
  (`kissingNumber_eight`, `kissingNumber_twentyFour`); of the 24 Niemeier lattices only the Leech lattice is optimal
  (`niemeier_optimal_iff`). Joined to the tree's lattices, codes and theta series; on neither chain yet. Since 2026-12-30
  (`RH.HermiteJoin`): the bounds behind Hermite's constants `γ₈ = 2`, `γ₂₄ = 4`, with Leech the only lattice of `ℝ²⁴` of
  covolume 1 at the bound (`min_two_iff_leech`) and `E8` the only one of `ℝ⁸` (`e8_extremal_iff`). Both bounds are ceilings on a gap met by a free abelian theory, so they give no floor for
  link 5.

**Standing facts:**
- Three thesis axioms prove `False` (`deligne_bound`, `gramPoint_exists_unique`, `lee_yang_circle_theorem`;
  `intake/raw/thesis_lean_framework/rh_proof/lean/RHProof/`), so every theorem that uses them is vacuous.
- `RH.Euler.not_eulerProduct_converges` makes the Euler-product doors vacuous.
- `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall` (`intake/raw/openai_bridge/lean/OAI/Bridge/`) still carry the retracted
  long-row penalty.
- `TowerProbe.visible_zero_le`'s `0 ≤ β` fails for the far-left zeros; `Qlevel` is centred at `Re s = 1`.
- No limit of Hecke stages or of coupled prime ferromagnets reaches `ξ` (`stages_not_tendsto_xi`,
  `coupled_primon_stages_not_tendsto_xi`).
- Distinct prime Brandt levels are not a Hecke-compatible tower; the `T₂` joins are `17 → 113`, `19 → 37`, `23 → 67`, `23 → 199`,
  `31 → 211`, and the tower that works is `167·N` (§5, 2026-11-06 and 11-07).
- No Gram of level vectors reproduces the Weil form, quadratic or linear (§5, 2026-11-14).

**The arithmetic that is left:**
- Closed 2026-12-28: the split direction of Deuring for `D = −7`. `y² = x³ − 35x − 98` has a rational `ω` with `ω² − ω + 2 = 0`
  (`RH.OggShtuka.exists_cm7_omega`, from its 2-isogeny with kernel `(t, 0)`, `t² + 7t + 14 = 0`), so `2ω − 1` squares to `−7`
  (`exists_cm7_sqrt_neg_seven`) and Deuring's criterion is an iff for `j = −3375` and `16581375` (`deuring_criterion_neg3375`,
  `deuring_criterion_16581375`). `RH.ClosedPolynomial.hasse_3375` and `ssRootsTwo_eq_coins` are theorems on the standard axioms at
  every prime `q ≥ 5`, `q ≠ 7` (`Vendor/Whole/Dec28/SqrtNegSeven/`).
- Rank 16: **`CountCL` is proved on a published theorem** (2026-12-31): Chenevier–Lannes, Théorème V.2.2 (i), the Kneser eigenvalue `p⁴(p⁷ − 1)/(p − 1) + p⁷ + τ(p)(p⁴ − 1)/(p − 1)` on `[E₈ ⊕ E₈] − [E₁₆]` at every prime, proved there from Ikeda's lift of `Δ` with Eichler's commutation relations and, independently, by triality. It is the tree's `μ₁₆(p)` term for term and the tree's `CLSpectrum genusNbr` (`RH.TreeStitch.ChenevierLannes.mu16_eq_chenevierLannes`, `chenevierLannes_iff_countCL`). It is the Hecke relation of one Siegel form, the Schottky form (`RH.EichlerProof.countCL_iff_schottkyEigen`), and is proved from the lattices at `p = 2` and `3` (`RH.Rank16Joins.countCLAt_lattices`).
  `DeligneDelta` and `DeligneBound` are proved, accepted Lean (`RH.GLnGalois.deligneDelta_of_gln`, `deligneBound_of_gln`), so `CountCL` alone gives the glue as one Galois object and its gap at every
  prime (`RH.GLnGalois.rank16_of_gln`). The whole shtuka picture of the lattices, every field, follows on gln from `CountCL genusNbr` and Lehmer at the primes (`RH.TreeStitch.LinksGlnShtuka.shtuka_picture_of_gln`, 2026-12-30), and under `CountCL` Lehmer at an odd prime is the lattices' cusp count off the window's centre, so the picture rests on the neighbour counts alone: `CountCL genusNbr`, and `691·cuspT(p) ≠ (1 + p + p² + p³)(1 + p¹¹)` at the primes `p ≥ 396156469247999` in three classes mod `151653648384000` (`RH.TreeStitch.LinksGlnCounts.shtuka_picture_of_counts`); with `CountCL` published, on Lehmer alone past `396156469247999` (`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`, 2026-12-31). Lehmer enters one of its sixteen fields, the phases of `Δ`: the other fifteen hold with no Lehmer hypothesis, as one theorem (`RH.TreeStitch.PictureButPhases.picture_but_phases_of_published`), and the picture is exactly those and the phases (`shtukaPicture_iff`). `WardBalanced16 genusNbr` is proved (`RH.WittSixteen.wardBalanced16`). `ShellInertia` is proved; an extension
  unramified at the shells is open, and Gross–Koblitz is not in Lean.
- Rank 24 (2026-12-31): the Frobenius equation of the Niemeier genus holds on constantterm/gln, Weissauer's 4-dimensional representations of the four Siegel forms of genus 2 and Chenevier–Lannes's Théorème E (their Theorem IX.4.10, on Arthur's classification), both published and named here; the other seven constituents, `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` and `Sym² Δ`, have their representations from gln, the last built as a map `GL₂ → GL₃` (`RH.TreeStitch.Rank24Gln.globalHolonomy_rank24_of_published`, `constituents_of_gln`). At rank 32 every eigen-system the theta series sees holds on gln, and the Siegel side is left (`RH.TreeStitch.Rank32Gln`).
- `LehmerTau` (`τ(p) ≠ 0`) holds at every prime below `396156469247999` and is open on three residue classes mod
  `151653648384000` (`RH.LehmerClasses.lehmer_lt_396156469247999`, `lehmerTau_iff_residual16384`); it is equivalent to no prime shell of `E₈` being a spherical 8-design, or 11-design (`RH.DimensionVelocity.lehmerTau_iff_no_design`, join 404).
  Rank 16 does not wait for it (`rank16_of_gln` does not take it); the shtuka picture's phase independence does (`RH.TreeStitch.LinksGlnShtuka.delta_phases_of_gln`). On gln, `τ(p) ≠ 0` at a prime gives `τ(pᵏ) ≠ 0` at every power (`tau_pow_ne_zero_of_gln`, 2026-12-30).
  - The rank-16 gap needs only `WardBalanced16` at `p` and one `D16⁺`-neighbour of `E8 ⊕ E8`: spectrum `{0, 691 t(p)}`
    (`RH.D16Rung.massGap16_of_ward`). `CountCL` fixes its value (`countCL_iff_gap`) and is `CLSpectrum` under `WardBalanced16`
    (`clSpectrum_iff_countCL`).
  - The row sums of `WardBalanced16` are proved for `E8 ⊕ E8` and `D16⁺` at every odd `p`: `d16Neighbours p` isotropic lines
    (`RH.D16Rung.kneserCount_e8e8`, `kneserCount_d16p`).
  - The counts are defined from the lattices (`RH.D16Rung.genusNbr`: lines of `L_i/pL_i` by whether their neighbour is
    isometric to `E8 ⊕ E8`), with row sums `d16Neighbours p` (`ward_rows_genusNbr`). `E8 ⊕ E8` has a `D16⁺`-neighbour at every
    odd `p` (`exists_d16_neighbour`), so the walk `rank16 genusNbr` has a positive gap and unique vacuum at every odd prime
    with no hypothesis (`massGap_lattices`). At `p = 2` too, from the lattices (`RH.D16Rung.TwoNeighbours`): each has `32895`
    singular lines in `L/2L`, and `D16⁺` is a 2-neighbour of `E8 ⊕ E8`; so the walk of the lattices' own counts has a positive
    gap and unique vacuum at every prime (`massGap_lattices_every_prime`). The first row at 2 is exact from the lattice:
    `14670` lines give `E8 ⊕ E8`, `18225` give `D16⁺` (`RH.D16Rung.count2_certH`), so `τ(2) = −24` from a count of lattices
    (`tau_two_of_lattice`). The second row is exact too: `12870` lines of `D16⁺/2` give `E8 ⊕ E8`, `20025` give `D16⁺`
    (`RH.D16Rung.count2_certD`), so the whole measured table is the lattices' own (`latNbr_two`) and `rank16 genusNbr` carries
    the lattices' counts at every prime (`rank16_nbr_eq_latNbr`). Reciprocity is proved at every prime for the lattices,
    `N_p(E, D) |Aut D| = N_p(D, E) |Aut E|`, by double counting under the isometry group, with the Aut ratio `405 : 286`
    from the table at 2 (`RH.D16Rung.recip_lattices`, `nbCount_balanced`); with Witt's classification (`WittRank16`, cited)
    it gives `WardBalanced16 genusNbr` and the gap `691 t(p)` at every prime (`wardBalanced16_lattices`,
    `massGap_lattices_691`). Witt holds for every lattice with a frame of sixteen orthogonal roots, by 2-neighbour steps
    from `E8 ⊕ E8` (`RH.D16Rung.inG_of_rootFrame`). Witt's classification is proved (`RH.WittSixteen.wittRank16`), so
    reciprocity at every odd `p` and `WardBalanced16 genusNbr` hold with no hypothesis; the root side's identifications
    have a second proof from frames (`RH.D16Rung.identifyE8E8_frames`, `identifyD16_frames`). `CountCL` at the primes `p ≥ 5` is Chenevier–Lannes's theorem, published, not in Lean.
- Nodes left on old roads to RH, which is proved, so nothing waits for them: `XiIsLeeYangLimit`, Connes–Consani N1 and N2, `KappaOne`. `ClassSetHeckeLaws` is a definition of the Fermat tree with no proof here. `jacobi_throat` is proved
  (2026-12-29, `RH.JacobiThroat.jacobi_throat`, by the `su(1,1)` coherent state; join 225). Deuring's CM window `CMWindow.LevelOf.cm_window` is an input field (exact in Sage). `L(η)` zero-free right
  of ½ from ERH through `ζ_H = ζ_K · L(η)²` is not stated.

## 5. Register (by date)

**This section is history. Do not take a status from it.** "Open", "left", "still" and every range are as of the entry's date; what holds now is in §§1–4. The entries of
2026-10-27 to 12-21 are from the attack on the Riemann hypothesis, which is proved: they bound those routes, and nothing in §§1–3 waits for them.

The rule: a negative, a test or a correction goes in here the day it happens, with its receipt or Lean name; an entry comes
out, or carries a note in place, when a later theorem, receipt or notes file overtakes it. A theorem that closes or widens a row of §§1–4 changes that row too, the same day. Tags: **NEG** refuted or false as stated; **TEST** a numerical
test and its number; **COND** conditional on an unproved input; **FIX** an error found and corrected; **DECISION** a choice
made; **PROVED** in Lean. The receipt's `RESULTS.md` has the numbers and controls of each run.

### 2026-10-27
- NEG (`h88_os`, receipt `compute/receipts/2026-10-27_h88_os`, hint H88; entered 2026-12-24, and H88's status in
  `dag/plans/2026-10-26_hints_register.md` set the same day): the truncated form `Q^(2.5)` is not reflection-positive under `w ↦ −w`.
  - On the one-sided spans tested (34 cases at six levels) every case is indefinite.
  - Nor is it reflection-positive by construction: the archimedean term is a negative crossing kernel, and each prime-power term
    and the dual remainder is indefinite.
  - The limit `Q_η` has inertia (7, 0, 9) on `(log 46)/2`, and the cone of reflection-positive forms is closed, so no
    reflection-positive finite form (a Wilson action or another) converges to `Q_η` on that span.

### 2026-11-03
- READING, the archimedean ladder (no Lean). At rung `D` the kernel is `Re ψ(D/4 + it) − log π`, with floor `k_D(0) = −5.37,
  −3.11, −1.72, −0.72, +0.11, +0.56` at `D = 1, 2, 4, 8, 16, 24`, crossing 0 at `D ≈ 14.51`. Exactly,
  `k_{D+4} = k_D + (D/4)/((D/4)² + t²)`. So Weil's negative low end is the first few `Γ(s/2)` poles (the trivial zeros), each an
  explicit positive-definite piece. This is not a positivity: `W₁ = W_up − Σ(those pieces)`, with the primes unchanged.
- READING, Tom's mechanism (his words, then the exact reading in the record):
  - "the wick rotation and flip is the photon": the flip at `i` (Fricke `S`, order 2) is the photon. Weil's archimedean kernel
    is the (2,3,n) cusp-limit kernel minus the order-2 term (`archKernel_eq_cont_sub_order_two`).
  - "D gives you the spin axes … spin planes is (D−1)/2 and you can have half": rung `D` has zeros on `Re w = ½` and on
    `Re w = (D−1)/2`, with midpoint `D/4` (`fold_door/`). An off-axis zero `β + iγ` would occupy four lines, and the midpoint
    meets it exactly at `D = 4β`.
  - "the [111] is the line but the others sit on other spin axes in higher dimensions": each rung has three axes. ½ is the photon
    line (`ζ`), `(D−1)/2` is `ζ`'s copy, and `D/4` is the cusp forms' critical line (Δ at `D = 24`, `Re 6`). The matter axis
    merges with the photon line at `D = 2`.
  - "the monster is leech": `Θ_Leech/Δ = j − 720 = ch V♮ + 24`, `196884 = 196560 + 324` (`ladder_ring/`). Every level-one form is a
    polynomial in `Θ_E8` and `E₆` (`levelOne_generated`).
  - "colour (3) imbalanced, defect, YM mass gap": the photon is the all-ones Perron–Frobenius vector, with eigenvalue 3 at
    `ℓ = 2`. Imbalance costs the gap `(√ℓ − 1)²` at every finite level. For `ζ`'s own Weil form, the photon-free ground energy
    tends to 0 (`parity_gap`): stable but gapless.
  - "the cone involutes or is produced from the arch, kerr involuting": `θ′ = archKernel/2` (`rsTheta_hasDerivAt`), and the cones
    are the thermal correlator at the complex times `2πik/n` (`ellipticKernel_imageSum_sinh`).
  - "it converts to amplitude as we go down": at `D = 2` the matter part's positivity is a sum of squared CM amplitudes
    (Gross–Waldspurger; `amplitude_split_vendored`).

### 2026-11-06
- NEG (Sage on `m8_levels.json`, exact; Tom: "Yes, check 67 → 107"): **67 → 107 does not exist**. `T₂` at 67 has eigenvalue 2 and
  the pair `(−3 ± √5)/2`, which are absent at 107. Over all 58 FillM8 levels, under the rule that each `(T₂-factor, Fricke-sign)`
  block of `q` must occur in `q′`, only `23 → 67`, `23 → 199` (and the trivial level 13) join; nothing leaves 67, 107, 167, 199.
  Distinct prime levels do not form a Hecke-compatible tower. The join list is corrected on 2026-11-07 below.
- FIX (Tom: "putting a certificate in lean is not proving it in lean"): FillM8 Parts 5–6 (levels `167·3`, `167·5`,
  `map167_501`, `map167_501T`, `map167_835`) and the 58 levels are kernel-checked certificates of Sage data. They do not prove
  that the integers are the Brandt modules, nor that degeneracy maps are Hecke-compatible in general.
  - Proved in general, with no data: `formC_pull`, `pull_hecke`, `pull_fricke`, `toCascadeLevelC`, `scaleForm`, and the
    eigenline construction of `map23_67`.
  - The level-15 run (`gen_167x15.sage`) failed: level 5 recomputed in that run does not reproduce `l167x5.json`'s `T₂`. The
    cause was not found; it is not the field modulus.

### 2026-11-07 — the Brandt joins, recomputed (Tom: "Brandt tower joins", "Also Lean intake")
- CORRECTION (to the join list of 2026-11-06; exact, from the FillM8 integer data; computed by `scripts/brandtview.py`, shown in
  `dag/viewer/brandt.html`). Under the same criterion, decided by exact division of the Fricke-sector characteristic polynomials
  of `T₂`, the joins among the 58 levels besides level 13 are `17 → 113`, `19 → 37`, `23 → 67`, `23 → 199`, `31 → 211`, not only
  the two recorded.
  - The three added joins move `λ = −1`, `λ = 0` and `x² − x − 1`, all Fricke-even. They are kernel-checked in
    `Vendor/Whole/Nov07/Joins.lean` (9 theorems, `decide +kernel`).
  - Nothing leaves 67, 107, 167 or 199. The golden pair `x² + x − 1` is Fricke-even at {23, 67, 199} and Fricke-odd at
    {107, 167, 191, 251}.
- READING (not proved): every join starts at a level whose Fricke involution fixes every class. In the data these are exactly
  Ogg's supersingular primes 11 … 71, confirmed at all 58 levels (`plans_2026-11-18/brandt_primes/NOTES.md`) and for
  `p ≤ 9999` (`2026-12-14_ogg_shtuka`). The joins use `T₂` alone: with every Hecke operator, maps between the new parts of
  distinct prime levels cannot exist (strong multiplicity one). So a bridge that needs primes beyond 2 cannot run through
  prime-level joins; the `167·N` degeneracy maps avoid this.
- NEG (`rung_two_magic`): an LP search for a `RungMagic 2` certificate (`widen_core_of_rungMagic`) finds no `ε > 0`. It gives
  `ε = −0.383, −0.281, −0.228` at `T = 40, 60, 80`. The ℓ¹ tail constraint binds at every size, so the negative is about a
  finite, non-decaying cosine sum, not about the rung.
- NEG (`golden_split`): on even photon-free windows the golden Weil form of `ζ · L(χ₅)` has a minimum that falls 3.2–3.4× per
  level from 10 to 21 (`m(21) = 1.1e−8`, still positive). The split primes 11 and 19 do not stand out, so the gap's fall is not
  driven by single primes at these levels.

### 2026-11-08
- FIX (the formalisation; `Vendor/Whole/Nov08/WindowTowerRefuted.lean`). `RH.NaturalHodgeWiring.windowRealisation_tower` cannot
  hold as written (`not_windowRealisation_tower`; the node now states its negation). The one field that fails is `weil_eq` on
  every photon-free window of level `x`. At `x = 2` a rank count gives a nonzero photon-free window with `v 2 g = 0`, where the
  form is positive.
  - Not touched: a tower realising the form on finite-dimensional visible subspaces, or one whose Brandt size depends on more
    than `x`.
  - The natural-Hodge idea stays open with that parameter changed.
- NEG (narrow, as registered; `Vendor/Whole/Nov08/JacobianSpecZ/ThetaOrbits.lean`, `jacobian_specZ/NOTES.md`). van der
  Geer–Schoof's `h⁰` does not extend from `cℤ` to the prime circles `cℤ[1/p]` with anything new.
  - The theta sum there is not summable.
  - The exhausting chain gives `h0Ar(−log c + k log p)`, so on `C_p` `h⁰` is `h0Ar` plus the period `log p`.
  - Untested: adelic theta sums with `p`-adic coset data, shift-invariant functionals of the chain, 𝕊-algebra Riemann–Roch.
- NEG (`dedekind_transfer`, narrow): for the `ℚ(i)` form, `widen_budget`'s K2 (projection monotonicity) fails at every step
  `n = 2 … 11`. K3 (gap absorption) holds at steps 2–4 (margins 1.13, 0.65, 0.35) and fails from step 5, where the split prime
  5 enters. This concerns these two inequalities on the even Legendre basis only.
- NEG (`magic_transport_untapered`): thesis script 160's transport of the dim-8 magic function, rerun without the `u < 2` taper,
  overlaps the certified minimiser 0.995 (`x = 5`) and 0.988 (`x = 13`), not ≈ 0. So the selection rule is refuted, and 160's
  near-orthogonality came from the taper.

### 2026-11-10
- NEG (proved; `Vendor/Whole/Nov10/CoupledNoGo.lean`): no sequence of coupled prime ferromagnets converges to `ξ` locally
  uniformly on `Re s > ½` (`coupled_primon_stages_not_tendsto_xi`). Every Ising weight is at most 1, so each stage is bounded on
  `σ ≥ 4`, while `ξ` is unbounded there. Not touched: the normalised t-plane form with free constants, which is
  `XiIsLeeYangLimit`, the Lee–Yang route's remaining input.

### 2026-11-12
- NEG (`born_exact`; `RH.BornPhoton`, `Vendor/Whole/Nov12/BornPhoton.lean`). With the photon at its exact angle (its term
  `2M₀²`, the Weil form's pole term), the thesis's Born witness still does not approach the Weil form. Over Brandt levels
  101 … 3001 it grows in proportion to the dimension. A Born witness from Hecke-2 eigenvalues at one prime measures their
  average under Serre's `μ₂` (not Sato–Tate), not the Weil form.
- NEG (`breathing_ladder_2`, Part A). On rung 2 (`ℚ(i)`, `x = 2 … 20`) the two claims of the breathing reading are not seen:
  zeros are not exchanged at avoided crossings (1 of 14), and nothing jumps at the split prime 13.
  - What is seen, post hoc: the ground state locks onto the zeros of `ζ_{ℚ(i)}` one by one in increasing order and keeps them,
    as on rung 1 (Connes–Consani–Moscovici). It reads the zeros and does not constrain them.
  - Part B (POS, known): Brandt Hecke angles at `p = 2 … 13` follow Serre's `p`-adic Plancherel measure rather than Sato–Tate.
- NEG (`prolate_harmonics`). The door's states are prolate in shape (correlation ≥ 0.98 with `S₀`, `S₁`), but their band is not
  the gap below `γ₁`: it rises with the level toward `(γ₁ + γ₂)/2`.
- NEG (`sturm_commutator`). The door's form commutes with the best prolate operator no better than with its primes scrambled.
  The harmonic ordering of the states does not come from a commuting second-order operator.
- NEG (`sampled_polya`). The sampled Pólya approximant with a hard window equals `Ξ/Ξ(0)` on `|t| ≤ 10` but has roots off the
  circle (36 and 60), from the truncation. A tapered window was tried later and is worse
  (`plans_2026-11-17/leeyang_opening/NOTES.md` §C1). This is about this family, not about `XiIsLeeYangLimit`.

### 2026-11-13
- NEG as registered, P positive (`2026-11-04_weil_levinson`, the entropy canary).
  - On B-spline lag translates, positivity of `ζ`'s Weil form is "every Levinson prediction error `E_k > 0`", which holds to
    `x = 54.6`.
  - Controls that change one prime lose positivity zero to seven lags after its term enters, in either direction. The entropy
    rate gives no warning before.
  - The parity of the failure: raising the prime weights fails in the even sector, lowering them in the odd sector.
- PROVED (`Vendor/Whole/Nov13/LevinsonStep/LevinsonEquiv.lean`, `OddSectorTwo.lean`, `CrossPairing.lean`).
  - Levinson's step `statPos_iff_cross`: positivity one length up is Cauchy–Schwarz between two copies.
  - `RH.LevinsonEquiv.rh_iff_statPos`: RH ⇔ the stationary Weil form is nonnegative on every compactly supported smooth function,
    even or not.
  - With the RH root, `oddPos_of_rh` and `cross_of_rh` hold.
  - `RH.CrossPairing.weilSB_of_disjoint_kernel` writes the cross term between disjoint pieces explicitly: the pole, the trivial
    zeros and the primes.

### 2026-11-14
- NEG (`linear_gram`): no Gross Gram of level vectors linear in the window reproduces the pole-free Weil form. The distance is
  `0.49 … 0.82` over 16 candidates, two spans and three levels, and a random spectrum does as well from 20021 on.
  - The 2026-10-24 negatives (`pontryagin_index` F, `gram_dual`) stand only for their quadratic recipe, whose Gram is quartic in
    the window.
  - Gross's matrices in the record: the height Gram `heightGram_posSemidef`, the Born–height door (now read off the root by
    `RH.TieOutFill`), and the Gross lattices `RH.GrossLattice`, `RH.Gross23` (`Vendor/Whole/Nov07/`), used by nothing outside
    their files.
- PROVED (`RH.PhotonPole.tendsto_photonFunctional`, `Vendor/Whole/Nov14/PhotonPole.lean`): the photon line carries the pole.
  `X^{-1/2} Σ h(log(X/n)) n^{-3/2} σ₁(n) → (π²/6) · poleMoment h`.
- PROVED (`RH.Sections`, `Vendor/Nov14/Sections.lean`, `SectionsGrassmann.lean`, `Vendor/Whole/Nov14/SectionsStep.lean`).
  - The sections of `Spec ℤ` and the Nyman–Beurling door in the record's objects (`riemannHypothesis_of_dist_xi`).
  - The Grassmann determinant over a finite set of primes inverts the Poisson-sum map (`grass_periodized`), and its error is the
    Euler error (`euler_error_le`).
  - The sealed level kernel is the Grassmann determinant's (`Ex_eq_archKernel_sub_logDeriv`) and a sum over loops (`Ex_loops`,
    2026-11-15, `Vendor/Nov15/GrassmannLoops.lean`).
- NEG (`RH.SCount`, `Vendor/Whole/Nov14/SCount.lean`; both Connes–Consani papers read): their Riemann–Roch count for `ℤ` is not
  quadratic on the square (genus 0, additive for sums of divisors). A count with quadratic growth on the primitive part is the
  missing object.
- TEST (`ward_sections`, POS): the mean-square Ward/Grassmann convergence holds in the sections door's norm, but the
  certificate is short. A height `T` costs `P ≈ e^{2T}`, so this door decides nothing the zero computations have not.
- NEG (`step_domination_v2`): the sealed stretching step is false as a form. `W_{n+1}(g) − ½W_n(g stretched)` has least value
  `−0.366, −0.665, −0.833` at `n = 2, 3, 4` (`not_domination_of_stepForm_neg`, `SectionsStep.lean`).
- NEG (`photon_inheritance`): `λ_PF(x+1) ≥ λ_full(x)` fails at `x = 2.0 … 2.3`. Forbidding the photon costs about one level.
- TEST (`photon_lock`): the photon-free minimum is `0.63937 … 0.63988` times the full form's second eigenvalue at every integer
  level 4 to 10. The two weakest directions couple to the pole as `4 : 3` to one part in a thousand.
  - Later reading (`plans_2026-11-17/zero_side_minima/NOTES.md` §4, from overlaps, no receipt): the limit is
    `q∞ = 0.641243` from `Ξ²`'s moments, not `16/25`. `16/25` is passed near `x ≈ 10.7`, and the `4 : 3` is 0.748.

### 2026-11-15
- PROVED (`RH.IharaKM`, `Vendor/Whole/Nov15/WilsonCycles/`).
  - `trace_W_pow`: the trace of a power of the edge matrix is the sum of the Wilson loops over closed reduced paths.
  - `cycle_expansion`: `u ζ′/ζ = Σ N_k u^k`, Matsuura–Ohta (2.10).
  - `RH.WalkCounts.elemList_traces`, `elemList_getLast`: Newton's identities return the determinant. The thesis's open
    `fl-equals-det-bridge` is closed (`det_of_walkCounts167` gives `−27`).
- PROVED (`Vendor/Whole/Nov15/GoldenDoor.lean`, `Vendor/Nov15/LevelJoins.lean`).
  - `goldenRH_iff_dedekind`: `GoldenRH` ⇔ the continued Dedekind zeta of `ℚ(√5)` (times `s − 1`) has no zero on `Re s > ½`.
  - `cross_iff_sectors`: Levinson's cross inequality at `log n, log (n+1)` is exactly both sectors at level `n + 1`, pole term
    included.

### 2026-11-16
- NEG (`ward_completion`): the Ward counterterm `exp(li(x^{1−s}))` adds to the level kernel exactly the photon at weight 2 plus a
  far tail, and nothing beyond the photon on photon-free windows. With the photon at its best weight, the kernel's minimum is
  still `−3.39 … −4.96` at `x = 3 … 10`.
- NEG (`grassmann_banach`): the Grassmann approximants do not meet `BanachWiden`'s hypotheses. `hpos` fails at every
  `n = 3 … 8` already from the archimedean term alone, and the errors are indefinite.

### 2026-11-17
- NEG (`RH.GrossKeatingHeight`, `Vendor/Whole/Nov17/GrossKeatingHeight.lean`; H106): Gross–Keating intersection numbers cannot
  supply the height half of the Born–height door.
  - A Gross–Keating-type statement gives the door only the sign of its coefficients. A height half exists iff
    `‖b x g‖² ≤ weilForm x g` (`heightHalf_iff`), the RH-strength inequality at `b = 0`.
  - The thesis's "Step 4 via Gross–Keating" is a vanishing at the ramified place, not a height positivity.
- NEG (`additive_overdraft`, H105; `Vendor/Whole/Nov17/PoleWeight.lean`): the thesis's per-prime-power squares overdraw at the
  window edge by about `ψ½(x) = Σ_{n<x} Λ(n) n^{−1/2}`. Entering primes as whole Euler factors refunds nothing. A completion
  of `Ex` forces its photon weight to 2, to within `10⁻⁸ … 10⁻²⁸` by level (`weilForm_ge_of_grass_completion`, even half).
- NEG (`RH.GhostParity`, `Vendor/Whole/Nov17/GhostHost.lean`; H51): Bateman–Turok's weak ghost symmetry does not transfer to the
  Weil form. Its ghost parity is reflection in the critical line, and a window's ghost part has Krein square
  `−Σ m sinhPart²`. Weak ghost symmetry of a window is `W(g) ≥ 0` itself.

### 2026-11-21
- DECISION (Tom: "no more sealing bullshit"): no freezing, sealing or statement lock; files in `Theorems/`, `Definitions/`,
  `Vendor/` are edited and retested like any file. New Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` (`CLAUDE.md`).
- PROVED (`RH.HconvCore`, `Vendor/Whole/Nov21/Hconv/`): the deficit doors' convergence is RH and nothing less
  (`hconv_iff_rh`, `hconv_iff_coin_pays`). With the RH root it holds.
- NEG (same file): a map that sees a window only at the points `log m` cannot converge to `ζ`'s deficit on level
  `4 < y < 5` (`pointValue_not_hconv`).
- NEG + TEST (`RH.LevelPencil`, `Vendor/Whole/Nov21/LevelPencil/`): the levels' pencils, traced and summed over the levels, bound
  `ζ`'s prime sum only by about `x²` (`gz_le_of_pencils`).
- TEST (`plans_2026-11-21/exponent_lower/`): the level witness in exponent form is not a lower bound of `ζ`'s deficit.
- PROVED (`RH.ExponentLadder`, `RH.ExponentLevels`, `RH.ExponentDeficit`, `RH.ExponentEveryLevel`).
  - The ladder's doubling `t ↦ t² − 2` is a law of the exponents.
  - Summed over a level, the Hecke deficit is a point count minus Weil's lower bound (`sum_deficit_eq_points`; level 167:
    `71 = 20 − (−51)`).
  - On the FLT inputs, every rung is `2ℓ^{x/2} cos(xθ)` (`rung_every_level`).
- PROVED + COND (`RH.ClosedPolynomial`, `Vendor/Whole/Nov21/ClosedPolynomial/`).
  - `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²`, and `Φ₄(X, X)`.
  - The Hasse criteria of `j = 1728` and (2026-12-24) `j = 8000` at every prime `≥ 5` (`hasse_8000` from
    `RH.OggShtuka.hasse_f8000_iff`).
  - `j = −3375`'s criterion was `sorry` for all primes. **Overtaken 2026-12-28**: `RH.ClosedPolynomial.hasse_3375` is a theorem at every prime `q ≥ 5`, `q ≠ 7` (§4).
  - Kernel-checked at the 58 certified levels (`ClosedCerts.lean`), as are the coin formulas of rungs 1 to 3.
- PROVED (`RH.HodgeKernel`, `Vendor/Whole/Nov21/HodgeKernel/`): the Weil form is the pole-free form with the kernel of `ξ` removed
  (`weilForm_eq_H0`). `HodgeIndex` and `RelPositive` are each Weil positivity (`hodgeIndex_iff_stability`), so they hold with
  the root.

### 2026-12-13 — the Weinberg angle (receipts `2026-12-13_weinberg_walk`, `…_weinberg_phi_running`, `…_neighbour_exchange_coupling`, `…_class_gauge_bridge`)
- NEG + TEST: the thesis's `sin²θ_W = Tr(B₂(167)³)/147 = 34/147` does not run with the shtuka's dimension. The closed 3-hop
  count on `B₂(N)` takes 17 values with no drift in `N`, and 34 occurs at `N = 103, 167, 223, 271`.
- TEST + NEG: `φ⁻³ = 0.236068` is not a measured `sin²θ_W`. The alternating series `φ⁻³ − φ⁻¹¹ + φ⁻¹⁹ − ⋯ = φ/7 = 0.2311477`
  misses the Z pole by 2.4σ, below the running curve at leading log.
- TEST + NEG: the rank-16 genus's exchange flux runs 0.2293 (`p = 2`) → 0.2426, covering the measured running, but no prime
  matches.
- TEST + NEG: the one-link SU(2) coupling `β*(q)` with `r1(β*) = sech(½ log q)` is inside the Lean bounds
  (`RH.ClassGaugeBridge.couplingStar_bounds`), but `β*(2)` is not the deconfinement crossover.

### 2026-12-14
- TEST + NEG (`multi_tag`, `deep_occupation`): tags add only for separated factors (`RH.TensorPhysics.local_le_shifted_tags`).
  One phase raised to the `n`-th power carries one tag. It fails the `n`-tag test at depth wherever its slope is below `n d_p`,
  except at `(p, n) = (2, 2), (2, 4)`, where `θ^{2^j}` has slope exactly `2^j d_p`.
- TEST (`paired_rows`, POS): OpenAI's separation identity holds (`RH.TensorPhysics.separate_phases`). The pairing costs a carry
  count, the base-`p` digit sum (`pair_coeff_valuation`), so Lemma r:pairrows's constant is `c/2`.
  - Alpöge's side: his lifted period rows (`LinkS`) are the archimedean twin, with their shape proved over ℤ (`LiftAux`).
    `lift_on_windows` is open. His tree is at `Ports/AlpogeZeros`.
- NEG (`proof_stitch`, read the same day): the matter seam, grh-compact's `sphericalCompat_std` to `UnitaryHolonomy5040`, is not
  a definitions match. His theorem is for `U(n)` over a CM field containing `μ₅₀₄₀`, which cannot start from `ℚ(√−D)`.
  Gross–Koblitz holds numerically with OpenAI's `π` (`p ≤ 13`) and is not in Lean.
- TEST + NEG (`hecke_angle_law`): the one-link Wilson law equals the Hecke edge at spin ½ only, by construction; it falls below
  it by 0.28 % to 75 % at `k = 2 … 6`. The Hecke angle law is SU(2) Haar with one adjoint letter (`plancherel_ne_wilson`).
- TEST + NEG (`lepton_invariant_gaps`): 216 fixed rules on the Hecke gaps at the thesis's levels (197, 263, 349) give no lepton
  ratio within 1 %. Under Ramanujan two gaps at `q` differ by at most `coth²(η/2)` (34 at `q = 2`), below `m_μ/m_e`.
- PROVED + NEG (`RH.ShellDoor`, `Vendor/Whole/Dec14/ShellDoor/`): at most one twist mod 5040 is unramified at the shells 2, 3, 5,
  7, and the tear `ρ ⊗ χ₋₃` is ramified at 3. Fields containing `ζ₅₀₄₀` cannot fix the twist however they overlap. `ShellInertia`
  was proved later (`RH.ShellInertia.shellInertia_of_mem`, `Vendor/Whole/Dec15/ShellInertia/`).
- TEST (`moonshine_levels`, MIXED): the flip at level `N` is Aricheta's count (270 of 270 pairs). At all 64 genus-zero levels
  `N ≤ 120`, the rationality primes are those whose Fricke element commutes with the Monster's class of order `N`. NEG as
  proposed: the label `X₀(N)⁺ ↔ NA` fails at 16, 28 and 33.

### 2026-12-21
- NEG (`one_class_bound`): E8's one class, used term by term, gives only `|λ_p| ≤ N_p` (`|τ(p)| ≤ p⁴(p³ + 1)`) at the octavian
  rung, weaker than `RH.HeckeTau.tau_isBigO`. `T_p` acts through the rotations to E8's `N_p` Kneser neighbours, not on a point.
  - TEST: at `p = 3, 5`, `λ_p = p⁵ + p⁴ + p² + p + τ(p)²/p⁸` exactly.
  - The Ramanujan window is reached only through cancellation between neighbours, of size `p³ = √N_p`.
  - Not shown: that no other use of the one class gives more.

### 2026-12-24
- FIX (said in another session today, "the rank-16 mass gap depends on its `CLSpectrum` hypothesis"): the gap's existence does not.
  With Kneser's count and reciprocity at `p` the spectrum is `{0, 691 t(p)}`, positive exactly when `E8 ⊕ E8` has a
  `p`-neighbour in the class of `D16⁺` (`RH.D16Rung.massGap16_of_ward`). `CLSpectrum`, equivalently `CountCL`, gives its value
  `(1 + p + p² + p³)(1 + p¹¹ − τ(p))` (`countCL_iff_gap`, `clSpectrum_iff_countCL`).
- PROVED (`RH.D16Rung`, `Vendor/Whole/Dec24/D16Rung/`, 25 theorems): Kneser's count for the two rank-16 lattices at every odd
  prime (`kneserCount_e8e8`, `kneserCount_d16p`), from the splitting of sixteen squares over `𝔽_p` (`card_sumSq16_eq_hyp`).
- PROVED (`RH.D16Rung.Neighbours`, `D16Neighbour`, 65 theorems): the rank-16 neighbour counts defined from the lattices, and a
  `D16⁺`-neighbour of `E8 ⊕ E8` at every odd prime: along `c = (1,1,1,0,1,0,0,0 | w, 0)` with `w · w = 2p − 4` (Lagrange for
  `p − 2`) the neighbour is the reflection in `c` of a permuted `D16⁺` (`nbrOf_family`); `D16⁺ ≇ E8 ⊕ E8` by roots
  (`d16_not_e8e8`). Hence the positive gap at every odd prime (`massGap_lattices`). TEST behind the family (Sage, stdout): all
  sampled lines of this shape at `p = 3 … 23` gave `D16⁺`; lines on smaller supports gave `E8 ⊕ E8`.
- PROVED (`RH.RungCount`, `Vendor/Whole/Dec24/RungCount/`, 15 theorems): Kneser's count at every rung. A sum of `4m` squares over
  `𝔽_p` is split (`card_sumSqN_eq_hyp`), so Construction A of any binary code of length `n`, `4 ∣ n`, has `photonCount n p`
  isotropic lines mod every odd `p` (`kneserCount`): the `kneser` field of `Shtuka k` at rung `8k` (`kneserCount_rung`), for
  `E8^k`, the Golay lattice and both rank-32 lattices.
- PROVED (`RH.D16Rung.TwoNeighbours`, 65 theorems): the rank-16 neighbours at `p = 2` from the lattices. Certified bases make
  `L/2L = 𝔽₂¹⁶` with a hyperbolic form, `32895` singular lines for each lattice (`card_lines2`); the 2-neighbour of `E8 ⊕ E8` along
  `2g`, `g` a `d₁₆⁺` word outside Hamming ⊕ Hamming, is `D16⁺` (`nbr2_v2`). With the odd primes: the gap at every prime
  (`massGap_lattices_every_prime`).
- PROVED (`RH.D16Rung.TwoTable`, 68 theorems): the first row of the 2-neighbour table from `E8 ⊕ E8` itself, `(14670, 18225)`,
  equal to the measured `nbr16Two 0`. Root reflections keep a line's class (`class2_Tr`); a norm-4 vector in the class makes the
  2-neighbour the reflected lattice (`nbr2_eq_refl4`); the `135²` lines with both halves singular are one orbit, that of the
  `D16⁺` line (`not_class2_of_S8`). `CountCL` at 2 and `τ(2) = −24` from the count (`countCL_two_lattice`, `tau_two_of_lattice`).
- PROVED (`RH.D16Rung.TwoTableD`, 67 theorems): the second row of the 2-neighbour table from `D16⁺` itself, `(12870, 20025)`,
  equal to the measured `nbr16Two 1`. In the frame basis `2f₀, s, f₀ + f₂, …, f₀ + f₁₅` the roots `fᵢ − fⱼ` swap tail
  coordinates of `L/2L` (`Tr_swap`), so a line's class depends only on `(c₀, c₁, tail weight)` (`class2_congr`); 24 of the 28
  singular types hold a vector of half-norm 4 (`rep4_ok`) and give `D16⁺`; the types `(a, 0, 7)`, `(a, 0, 8)` are one
  reflection orbit with a line whose 2-neighbour is Construction A of Hamming ⊕ Hamming (`nbr2_vH`). So `latNbr 2 = nbr16Two`
  (`latNbr_two`) and `(rank16 genusNbr).nbr p = latNbr p` at every `p` (`rank16_nbr_eq_latNbr`).
- PROVED (`RH.D16Rung.Reciprocity`, 66 theorems): reciprocity for `E8 ⊕ E8` and `D16⁺` at every prime. Neighbours are
  defined intrinsically in `ℚ¹⁶` (`nbV`), carried by isometries, symmetric (`symm_nbV`) and even unimodular (`goodLat_nbV`);
  the automorphism groups are finite (`finite_stab`); the lines of `L/pL` and `L/2L` are the neighbours (`card_lines_odd`,
  `card_lines_two`). Double counting the isometries `g` with `g(D16⁺)` a neighbour of `E8 ⊕ E8` gives
  `N_p(E, D) |Aut D| = N_p(D, E) |Aut E|` (`recip_lattices`); at 2, `18225 |Aut D| = 12870 |Aut E|` (`aut_ratio`), so
  `N_p(E, D) · 2¹⁵ 16! = N_p(D, E) · 2 · 696729600²` at every prime, unconditionally (`nbCount_balanced`). With
  `WittRank16`: `BalancedAt (rank16 genusNbr) p` at odd `p`, `WardBalanced16 genusNbr`, gap `691 t(p)`.
- PROVED (`RH.D16Rung.Witt16`, 24 theorems): Witt's classification for lattices with a frame of roots. The classes
  `E8 ⊕ E8`, `D16⁺` are closed under 2-neighbours (`inG_of_mem_NbV`); frame lattices `2ℤ¹⁶ ⊆ M ⊆ ℤ¹⁶` are joined by
  2-neighbour steps (`FrameLat.inG_of_inG`), so Construction A of every doubly-even self-dual code of length 16 is one of
  the two (`FrameLat.inG`); sixteen orthogonal roots make a lattice Construction A (`exists_frameLat_of_rootFrame`). So
  `FrameRank16 → WittRank16 → WardBalanced16 genusNbr` (`wittRank16_of_frames`, `wardBalanced16_of_frames`).
- PROVED (`RH.D16Rung.IdentifyFrames`, 18 theorems): the root side's `IdentifyE8E8` and `IdentifyD16` from frames of
  roots. Integer combinations of the simple roots give sixteen orthogonal roots (`FE_frame`, `FD_frame`), so the lattice
  is `E8 ⊕ E8` or `D16⁺`; `E₈ + E₈` simple roots generate the lattice and `D16⁺`'s roots do not (`le_closure_of_e8e8`,
  `d16_roots_le`); the roots of `E8 ⊕ E8` each lie in one block, so no `D₁₆` diagram sits in it (`root_block`).
- PROVED (`RH.GravityLaw.Root.RootI`, `Root/Path.lean`, commit `7ee59301e`; entered 2026-12-25): Root I as one theorem of 45 clauses
  with no hypothesis, and `KerrPath` of 35. `Root.recollapse` proves `BianchiNine.Recollapse`, which was an open input: a vacuum
  Bianchi IX metric on `t < t₀` has a time at which its volume grows. `exists_gowdyFlow`, `flow_decouples`: the lattice with the Gowdy
  couplings has a unitary evolution at every number of points, and it tends to that of independent billiards.
- NEG (`notes/Root.verify.md`, third pass; entered 2026-12-25): `RootII` as stated has a clause with no content. The unitary
  evolution of the Gowdy field enters only through `W`, and the field with `U = 1` has the same clauses (`gowdyExistence_frozen`,
  `compute/sage/gravity_law/Root/verify/Frozen.lean`).
- TEST (the same check, `compute/sage/gravity_law/Root/verify/pass3.py`): with a circle in place of the table and `f = cos u`,
  `⟪vac, Φ(1)² vac⟫` falls like `n^{−ħ/2π}` in the number of points (fitted power `−0.15915` at `ħ = 1`), so under `Renormalised` the
  smeared field tends to `0`. Nothing is proved for the table.
- FIX (`notes/ManyPoints.verify.md`, third pass; entered 2026-12-25): the second pass's paper argument that `ContinuumExistence T` is
  false for every `T` is about definitions no longer in the module (a bounded field at a sharp point, with no smearing). With the
  present clauses the list is consistent (`clauses_consistent`), and existence is conditional on `ContinuumCore T`.
- PROVED (`Greybody/ModeStability.lean`, `hole_noMode_all`; commits `7e1d253dd`, `490cd2d78`): mode stability of the Kerr hole on the
  real axis for the scalar wave, every `0 ≤ a < M`, by Whiting's transformation; checked independently.
- PROVED (`RH.FltInputs`, commits `0010ea51b`, `68170ca3c`): all 24 FLT inputs of the quaternion–modular bridge are theorems, so
  `ramanujan_every_level` has no FLT hypothesis.

### 2026-12-25
- PROVED (`RH.DensityFunctional.weakBSD_rat`, commit `30079395d`): BSD's rank statement for every elliptic curve over `ℚ`. OpenAI's
  `WeierstrassCurve.Affine.Rat.weakBSD` with its whole import cone, 14,697 modules of `Ports/OpenaiErh`, compiled at Lean `v4.33.1`;
  the repairs changed proof lines only (`intake/raw/plans_2026-12-20/bsd_rank/NOTES.md`). `WeakBSD` is no longer a hypothesis of
  `RH.BsdRank`.
- PROVED (`Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean`, 12 theorems, commit `fcc208a35`): for every elliptic curve
  over `ℚ`, `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; every zero of `L(E, s)` with `Re s > 0` on `Re s = 1`; the sign of the
  functional equation is `(−1)^rank E(ℚ)`. The analytic step of the parity: `Λ(z) = (z − 1)^m g(z)` with `g(1) ≠ 0` and
  `Λ(2 − z) = w Λ(z)` give `(−1)^m g(2 − z) = w g(z)`, so `w = (−1)^m` at `z = 1` (`sign_eq_neg_one_pow_order`).
- PROVED (`RH.OggTheorem.oggCurves`, `oggRings`, `ogg`; commits `25adfaea9`, `e73376e31`, `f4a9909fb`): Ogg's theorem on the curves,
  in the rings and on the shtuka, with no hypothesis; the 28 theorems that took it as a hypothesis, with it supplied.
- PROVED (`RH.WittSixteen.wittRank16`, `RH.WittEight.mordellRank8`, `RH.NiemeierClasses.niemeier`): the even unimodular lattices
  classified at ranks 16, 8 and 24; `RH.WittSixteen.rank_dvd_eight`: the rank is divisible by 8.
- PROVED (`RH.GravityLaw`, `exists_unfoldedFlow`, `UnfoldedFlow.lean`; commit `68a1c2f34`): the lattice whose points are in the
  half-plane has a unitary evolution at every number of points.
- PROVED (`RH.GravityLaw.WaveRamanujan.lambda_ne_zero_edge_of_im_ne`, `Vendor/Whole/Dec25/WaveEdge/OffReal.lean`; Tom: "you should be able to
  look and find the missing connections and solve"): no zero of a wave's `Λ` on `Re w = 3/2` off the real point, from the Euler
  products and the Rankin–Selberg pole already in the tree. `RH.GravityLaw.Root.waveEdge_iff_real`: the open input `WaveEdge` is
  `Λ(3/2) ≠ 0` for every wave.
- PROVED (`RH.GravityLaw.Root.waveEdge`, `Vendor/Whole/Dec25/WaveEdge/{LocalCoeffs, Continuation, RealPoint, Edge}.lean`, written by one
  Opus agent to a brief and checked here: built, 37 axioms lines standard, statements read): the open input `WaveEdge` of Root I, with
  no hypothesis. Seven of the eight fields of `OpenInputs` are left.
- FIX (this page; Tom: "review where we are in the proof and update the proof path"): §1 said that no declaration states Root I and
  listed `BianchiNine` as unchecked; `RootI` had been a theorem since 2026-12-24 14:19. §§1–4 were read against the Lean and
  rewritten; the header's "Where it stands" is the result. The Yang–Mills chain is open at the same link, link 5.
- PROVED (`Vendor/Whole/Dec25/CongruentNumbers/`, 10 modules, standard axioms): **every squarefree `n ≡ 5` or `7 mod 8` is a
  congruent number** (Tom: "come on man are you looking at this math? We're solving this", "Do n ≡ 5 mod 8 first").
  `y² = x³ − n²x` is the twist of `y² = x³ − x` by `χ = (· / n)`. The twist of a weight-two cusp form by a primitive quadratic
  character has Fricke sign `−w χ(−N)` (`twistF_fricke`, from two matrix identities in `GL₂(ℚ)` and the Gauss sum), and its
  Euler data match `y² = x³ − n²x` at every prime (`twistAtlas_poly`: point counts over `𝔽_p`, OpenAI's `IsModel` at good
  primes, `Δ = p⁶·unit` at `p ∣ 2n`). `y² = x³ − x` has rank `0` (Fermat: `x⁴ − y⁴ = z²` has no solution, `fermat_minus`),
  so sign `+1`, and its level is `2^k`. `y² = x³ − 9x` has rank `0` (`3` is not congruent, `not_isCongruent_three`, by
  descent), which makes `k` odd. So the sign at `n` is `(−1/n)(2/n)^k = −1` for `n ≡ 5, 7 mod 8`, the rank is odd, and a
  point of infinite order gives the triangle.
- PROVED (`Vendor/Whole/Dec25/CongruentNumbers/{Two, Ten, TwoAdic, SixModEight}.lean`, standard axioms): **every squarefree
  `n ≡ 6 mod 8` is a congruent number** (`isCongruent_of_mod_eight_eq_six`; Tom: "Do even n"). `n = 2m`, and
  `y² = x³ − n²x` is the twist of `y² = x³ − 4x` by `(· / m)`. `y² = x³ − 4d²x` (`d` odd) is economical at `2` although
  `v₂(Δ) = 12` (`economical_cn_two`: an integral model with `u ∈ 2ℤ₂` gives `(4w²a₂ + (wa₁)²)² = 48w⁴a₄ + 12d² + 24w⁴a₁a₃`,
  impossible mod `8`), so its local polynomial at `2` is `1` and the twisted Euler data match at every prime
  (`twistAtlas_poly2`). `y² = x³ − 4x` has rank `0` (`2` is not congruent, `not_isCongruent_two`, from Mathlib's
  `not_fermat_42`), so sign `+1`, and its level is `2^k`; `y² = x³ − 100x` has rank `0` (`10` is not congruent,
  `not_isCongruent_ten`, by descent on the hypotenuse), which makes `k` even. So the sign at `n` is `(−1/m)(2/m)^k = −1` for
  `m ≡ 3, 7 mod 8`, the rank is odd, and a point of infinite order gives the triangle.
- PROVED (`Vendor/Whole/Dec25/CongruentNumbers/Genocchi.lean`, standard axioms): **Genocchi's families in the classes `1, 2, 3
  mod 8`** (Tom: "Do n ≡ 1, 2, 3 mod 8"). There the sign is `+1` and parity decides nothing: some `n` are congruent (`34`,
  `41`, `219`), some not. Not congruent, by descent on the hypotenuse with `−1` and `2` non-squares mod `p`: every prime
  `p ≡ 3 mod 8` (`not_isCongruent_prime`), every `2p` with `p ≡ 5 mod 8` prime (`not_isCongruent_two_mul_prime`), every `pq`
  with `p ≠ q` primes `≡ 3 mod 8` (`not_isCongruent_mul_primes`; mod `8` forces the parts of `m ± n` to agree, mod `p` kills
  `p` in `m`, `m ± n`, and both primes in `n` is the descent). The full answer in these classes is Tunnell's criterion
  (counts of `2x² + y² + 8z² = n` against `2x² + y² + 32z² = n`), which needs Waldspurger's formula for `L(E_n, 1)`; that
  formula is not on disk in any form (only the numerical Gross–Waldspurger receipts at Brandt levels).
- PROVED (`Vendor/Whole/Dec25/{EichlerHurwitz, EichlerTheta, EichlerLink}/`, 14 modules, 113 theorems, standard axioms; commits
  `1f7719e45`, `a29a1b621`, `cccd625a7`; Tom: "Prove the link for every p and n, starting from what's already in the tree"):
  **Eichler's link at the Hurwitz order.** For every `n ≥ 1` there are `invDim n` normalized Hecke eigenforms `g_i` of weight
  `n + 2` on `Γ₀(2)` with `Σ_{N x = m} tr Symⁿ(x) = 24 Σ_i a_{g_i}(m)` for every `m ≥ 1` (`RH.EichlerLink.eichler_link`). ym_gap's
  `HalfStepLetters` had it by the kernel for `m ≤ 3`, `n ≤ 14`.
- PROVED (`Vendor/Whole/Dec25/EichlerNew/`, 9 modules, checked here; not committed): `dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1` for every even
  `k` (`dimGammaZeroTwo`), so `dim S_{n+2}(Γ₀(2)) = invDim n + 2 dim S_{n+2}(SL₂ℤ)`; every form of the link has `a(2)² = 2ⁿ` and
  `U₂² = 2ⁿ` on their span. That the `g_i` are exactly the forms new at 2 is conditional on `MultOne` and `EichlerBasisAt2`
  (`eichler_jacquet_langlands_two'`); neither is proved.
- PROVED (`Vendor/Whole/Dec25/{HurwitzWalk, SpinCharacters}/`, 14 modules, checked here; not committed): the link as the spectrum
  of the walk on `SU(2)`; Hecke's bound from the quaternion side with nothing assumed; `RamanujanAtTwo` in seven shapes; spin 0 is
  the photon; the first coefficients of the level-2 newforms of weights 8, 10, 14, 16 as theorems (they agree with LMFDB's
  `2.8.a.a`, `2.10.a.a`, `2.14.a.a`, `2.14.a.b`, `2.16.a.a`). On Deligne's bound at level 2
  (`RH.SpinCharacters.FormsRamanujan`; **overtaken 2026-12-30**: proved, accepted Lean, `RH.GLnGalois.formsRamanujan_of_gln`): the Sato–Tate law of the Hurwitz angles and the equidistribution of the Hurwitz points.
- PROVED (`Vendor/Whole/Dec25/YmGapSupplied/`, checked here; not committed): nine of ym_gap's class-model inputs are each
  equivalent to `DescentDecay` (`class_inputs_tfae`); the lattice collaboration's `TwoWidthBound` and `ProjectedTwoWidthBound` hold
  from the root (RH in another form). NEG, read in ym_gap's source and not compiled here: `FamilyBlockStart` and `FamilyBoxStart`
  give `FamilyPeriodRate`, which ym_gap refutes (`PeriodRateRefuted.not_periodRate`); five more listed inputs are reported false by
  the same kind of chain and were not confirmed here.
- PROVED (`Vendor/Whole/Dec25/TwinObjects/`, checked here; not committed): on every `L⁴`, for `SU(2)`, a 't Hooft twist has a flat
  twisted configuration exactly when `n₀n₅ + n₁n₄ + n₂n₃ = 0`; hard twists have `Z(n)/Z(0) → 0` as `β → ∞` (`flat_iff`,
  `hard_ratio_tendsto`). The `β₀` depends on `L`, so this does not touch link 5.
- STARTED (2026-12-25, ten agents; **all have reported since**, their results are the entries below; Tom: "you should be scouring and understanding the rootsII what needs to
  close", "putting a bunch of agents to stitch all this stuff together"): Root II's compactness and the repair of its three
  defects; `ContinuumCore` by the one-box method; `NoEscape`; `SymSqEntire`; the doors to `RamanujanPetersson` and
  `WaveZerosOnLine`; the Hurwitz walk as a gauge theory's weight (C7); the hole's torus, covers and closed orbits (C1, C3, C4 of
  the big picture); the Yang–Mills chain's joins at links 5 and 6; `CountCL` at odd primes; inputs proved in the ports, wired.
- PROVED, with the open input still open (`Vendor/Whole/Dec25/CircleBox/`, 28 theorems, checked by two independent agents:
  confirmed with caveats; not committed): `ContinuumCore T` is **not** proved. Necessary conditions on its coupling with
  nothing assumed (`core_coupling`, `core_gap_bounded`); the one-box criterion on the circle of tables with the two-way defect,
  conditional on the named input `SpaceSpectral` (**proved later the same day**, below); `ym_slab` on the Yang–Mills side. NEG: the size defect `1 − Z(2n)/Z(n)²`
  alone does not give a gap (shown for an abstract sequence, `space_defect_blind`); reflection through a link fails for one
  link at very small steps (`link_weight_not_positive`).
- PROVED, headline corrected by the check (`Vendor/Whole/Dec25/HurwitzGauge/`, 48 theorems; three independent checkers; not
  committed): the Hurwitz step as a lattice gauge weight. 2D: loops `κ_n(p)^A`, an area law with nothing assumed, the torus over
  the level-2 eigenforms. 4D: a uniform gap for `k ≥ k₀(p)` steps. NEG on the reading: the 4D gap uses only that the weight is
  nearly constant (the same theorem compiles for one arbitrary non-central element), so it carries no Hecke structure into four
  dimensions; positivity of that transfer operator is not proved.
- RESTATED, not proved (`Vendor/Whole/Dec25/SymSqEntire/`, checked): `SymSqEntire ↔ RankinDivisible ↔ SymSqSeriesEntire`.
- PROVED, a constraint on link 5 (`Vendor/Whole/Dec25/YmChainJoins/`, 32 theorems; three independent checkers, confirmed with
  caveats; not committed): for `SU(2)`, `boxDefect 2 β L₀ > 1/80` for all large `β` at each fixed `L₀ ≥ 2` (`fixed_box_fails`).
  The box of the one-box criterion must grow with `β`. Links 5 and 6 stay open. Also: `UniformGap` is ym_gap's `SliceRatio`
  at every large side (`uniformGap_iff_sliceRatio`); `HasRatio` as "no negative plane" of the Krein pencil
  (`hasRatio_iff_no_negPlane`). The `ChainOpen` theorems are bookkeeping.
- PROVED, with Root II still open (`Vendor/Whole/Dec25/RootIILimit/`, 47 theorems; three independent checkers, confirmed with
  caveats; not committed): uniqueness of the Gowdy lattice evolution; a limit field with nine of the thirteen clauses,
  conditional on `UniformTimes`; the statement repaired as `RootII'` and `RootIIRen`. FIX to the builder's report: the
  unconditional fixed-`n` continuity is `insertion_continuous`; `uniformTimes_all` assumes `UniformTimes`.
- PROVED (`Vendor/Whole/Dec25/InputJoins/`, 21 modules, 141 theorems, each join checked by a second agent; not committed):
  **Weil positivity at every level for every number field** (`RH.InputJoins.DedekindFE.weil_nonneg_field`), with the
  functional equation of the completed Dedekind zeta function from Alpöge's port; **`SemistableModularity`**
  (`RH.InputJoins.Modularity.semistableModularity`) and the modularity of every elliptic curve over `ℚ` in the Fermat tree's
  sense, from OpenAI's `LT.modularity`, so the Frey route keeps `MazurRibet` alone; the six-field bundle of Alpöge's
  Zilber–Pink proof; complex multiplication forces an integral `j`, so the Frey curve of a coprime pair has none. On theorems
  proved in Alpöge's Lean and not built at this pin: Zilber–Pink (effective Chebotarev), the Frey curve's full image (Serre uniformity), Szpiro.
- REDUCED, not proved (`Vendor/Whole/Dec25/LimitsAreArea/`, checked): `LimitsAreArea` from the vague form or from three named
  Props.
- PROVED (`RH.GravityLaw.NoEscapeProof.noEscape`, `Vendor/Whole/Dec25/NoEscape/{HeckeSums, Count, Primes, Large, Bootstrap, Cusp,
  Join}.lean`, 26 theorems, written by one Opus agent to a brief; three independent checkers, soundness, meaning and claims:
  confirmed, each with its own compiled restatement): **the open input `NoEscape` of Root I, with no hypothesis.** Six of the
  eight fields of `OpenInputs` are left.
  - The arithmetic: for any sequence with `b(1) = 1` and Hecke's recursion at primes, with no bound on its size,
    `A(x/y) ≤ 2³² y^{−1/4} A(x)` for `A(X) = Σ_{1 ≤ n ≤ X} |b(n)|²` (`mass_ratio`, `arith_bound`); Soundararajan's method
    (Annals 2010), with the primes from Mathlib's Chebyshev bounds (`many_primes`).
  - The wave: the mass above height `Y` is `∫ W(t/Y) |a₁(t)|² dt/t²` by Parseval on horizontal lines and `t = ny`
    (`mass_eq`), so the arithmetic bound applies with no estimate on the Bessel function (`cusp_le`, `cusp_integral_le`).
  - `QuantumUniqueErgodicity` from `LimitsAreArea` alone (`que_of_limitsAreArea`).
  - Limits, from the checkers: the rate is `2³² Y^{−1/4}`, weaker than the published `(1 + log Y)/√Y`, and says nothing
    below `Y = 2¹²⁸`; the scope is the tree's definition, the odd waves on the half table `0 < Re z < ½`, `|z| > 1`
    (Soundararajan's theorem covers the even waves too); the match to the paper's lemma numbers was checked in substance,
    not line by line.
- RESTATED, neither input moved (`Vendor/Whole/Dec25/WaveDoors/`, 50 theorems; two independent checkers): `RamanujanPetersson`
  and `WaveZerosOnLine` were as open after it as before (**overtaken 2026-12-30**: both proved, accepted Lean, §1). The folder writes the wave bound and the Hurwitz walk's `RamanujanAtTwo` in one
  form (`Band l q := l² ≤ 4q`) and restates it; every form is an unfolding or an existing lemma applied again. Proved with
  nothing assumed, about other objects: Artin Euler factors have roots of modulus 1 (`artin_euler_roots`); a `Λ` dividing a
  shifted Dedekind zeta has its zeros right of `½` on the line, by ERH (`zeros_on_line_of_divides`). FIX to the builder's
  report: `WaveAngleGroup` has no containment of the wave's angles and is not a Sato–Tate object for the waves.
- PROVED, joins (`Vendor/Whole/Dec25/TorusJoins/`, 29 theorems; two independent checkers, confirmed with caveats): the cycle of
  the hole of `p` is a closed orbit of the odd trace formula, with length `ℓ(p)` and its summand evaluated (`hole_orbit`,
  `hole_trace_term`); at `p = 3` it is a square, so `ℓ(p)` is a period and not always the least (`not_primitive_three`).
  The Gowdy metric on its symmetry torus is `e^{−τ} · latQ z`, with Epstein zeta `2e^{sτ}E*(z, s)` (`quad_torus`,
  `torusEpstein_gowdy`); for the hole, on one wedge of the interior. Hurwitz quaternions of norm `ℓ` modulo left units are
  `P¹(F_ℓ)` (`qline_eq_iff`, `qline_card_fibre`). NEG from the check: the sums over quaternions built on that are
  relabellings, and the `ℓ + 1` covers are not matched with the Brandt neighbours.
- PROVED, C7 still open (`Vendor/Whole/Dec25/HurwitzGauge/Obs*.lean`, 8 modules, 37 theorems; one independent checker,
  confirmed with caveats): a 4D Wilson loop that returns Hecke eigenvalues, `hurwitz_loop_fourD` and `hurwitz_tension`, for
  width-one rectangles at strong coupling; the transfer operator positive for an even number `≥ 8` of steps. Generic in the
  group element; arithmetic only in the value `κ_n(p)`. Wider rectangles are not proved, and a perimeter law is expected at
  integer spin.
- PROVED, link 5 still open (`Vendor/Whole/Dec25/YmChainJoins/Rate*.lean`, 5 modules, 29 theorems; one independent checker,
  confirmed with caveats): the side of a small box is at least a power of `β`, explicit, for `SU(N)`, `2 ≤ N ≤ 12`
  (`side_ge_two`, `side_ge_N`); the missing input is the one inequality `SmallExcess`. FIX to the builder's report, from the
  check: that the defect of a fixed `SU(2)` box tends to `1` is a theorem of the other session
  (`RH.FixedBox.tendsto_boxDefect`), not a hand estimate; an earlier explicit rate was `RH.FixedBox.log_le_of_small`.
- PROVED, Root II still open (`Vendor/Whole/Dec25/RootIILimit/Times*.lean`, 5 modules, 16 theorems; one independent checker,
  confirmed with caveats): `UniformTimes` for a coupling that does not depend on the time (`uniformTimes_static`), and the
  reduction of the Gowdy case to `UniformSpeed`. NEG, by computation only: `UniformEnergy` grows like `log n` in a free
  analogue.
- PROVED, Root II still open (`Vendor/Whole/Dec25/RootIILimit/Causal*.lean`, 6 modules, 27 theorems; one independent checker,
  confirmed with caveats): a speed bound uniform in the number of points for the cut coupling (`gowdyCut_cone`), no signal
  outside the Gowdy cone for the linear lattice (`linear_causal`). `LatticeCausal` itself is not proved. FIX to the builder's
  report, from the check: `linear_causal` is one-sided, not "exactly the Gowdy cone"; the docstrings are corrected.
- PROVED, Root II still open (`Vendor/Whole/Dec25/RootIILimit/Speed*.lean`, 5 modules, 20 theorems; one independent checker,
  confirmed with caveats): `UniformSpeed` and the limit field for the time-dependent Gowdy couplings when `ħ Z (n+1)²` is
  bounded (`uniformSpeed_weak`, `exists_isLimit_weak`). NEG, proved: that limit stands still and fails `Clauses` when
  `ħ Z (n+1)² → 0` (`still_weak`, `not_clauses_weak`). `Z = 1` is open. FIX to the builder's report, from the check:
  `mode_velocity` gives twice the starting value, not the starting value; `log(n+2)` fails the hypothesis at `n = 0`.
- PROVED, Root II still open (`Vendor/Whole/Dec25/RootIILimit/Cone*.lean`, 7 modules, 27 theorems; one independent checker,
  confirmed with caveats): for the uncut quantised Gowdy lattice the weighted energy spreads no faster than the Gowdy cone
  (`gowdy_energy_le`), from `|∇d²| = 2d` (`eikonal`). `LatticeCausal` is not proved (`zero_point` is why). FIX from the check:
  `waveMap_causal` is about the kinetic energy.
- PROVED (`Vendor/Whole/Dec25/CircleBox/Space*.lean`, 10 modules, 38 theorems; one independent checker: confirmed, no caveat on
  the Lean): **`SpaceSpectral T ε` for every `ε ≥ 0`** (`spaceSpectral`), the named input of the one-box method on the circle of
  tables. `ContinuumCore T` is **not** proved: this removes one of its inputs. Consequences with nothing else assumed: a gap
  uniform in the number of tables for `0 ≤ ε ≤ ε₀` (`exists_uniform_gap`); `gap_of_box`; `continuumCore_of_box'`.
- DESIGNED (`Vendor/Whole/Dec25/SymSqEntire/Shimura/Interface.lean`, compiles): Shimura's integral for `SymSqEntire` as six
  pieces and a join, each a Prop on the tree's objects; `symSqEntire_of_pieces`. Seven builders started, one per piece.
- PROVED, five pieces of six and the join (`Vendor/Whole/Dec25/SymSqEntire/Shimura/`, 21 modules, 51 theorems with `#print
  axioms`; seven builders, seven independent checkers: six confirmed, one conditional as reported): `thetaMultiplier`,
  `unfolding`, `foldedHolomorphy`, `zeroMode`, `localFactors`, `eisFourier`, `join`, each the Prop of the interface, imported
  and unchanged. The sixth, `EisArith`, is reduced to `EisArithZero` and `EisArithNonzero` with all its analysis proved
  (`eisArith_of_factor`). `Assembly.lean` (compiled here): `symSqEntire_of_factor`. At that point `SymSqEntire` rested on
  those two identities (**overtaken the same night**: `symSqEntire` is a theorem, next entry). FIX to the design, found by the builders: `ξ(½) ≠ 0` was in the tree (`RH.Shot.riemannZeta_ne_zero_of_real`);
  the cusp decay of a wave was in the tree (`HeckeWave.cusp_decay`). A design-then-build job is on the two identities.
- PROVED (`RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire`, `Vendor/Whole/Dec25/SymSqEntire/Shimura/`, 30 modules, 85 axiom
  lines, all standard; two designers, fourteen builders, fourteen checkers of the pieces, then three independent checkers of
  the whole chain, soundness, meaning and claims: confirmed, each with its own compiled restatement and numerics): **the open
  input `SymSqEntire` of Root I, with no hypothesis.** Five of the eight fields of `OpenInputs` are left. The checkers derived
  from it the classical form: for every odd Hecke wave an entire `G` with `G(1 − w) = G(w)`, `G(1) ≠ 0`, equal to the Gamma
  factors times the Euler product of `L(Sym²)` for real `σ > 1`. Limits, from the check: odd level-one waves only; the Maass
  case of Shimura's method (Gelbart–Jacquet 1978), not Shimura's 1975 theorem itself; the proof term contains OpenAI's ERH
  port (through `gaussSign`) and Alpöge's Dedekind functional equation; no bound and nothing on the other five inputs; no
  theorem yet takes `SymSqEntire` as a hypothesis. The entry below is how it stood before the check.
- PROVED, the join on the tree's lattice (`Vendor/Whole/Dec25/RootIILimit/{Gibbs*, Planck*, ActionHeat*}.lean`, 16 modules,
  three builders, three independent checkers, confirmed with caveats; Tom: "we have to join the temperature and entropy and
  lattice heat"): Gibbs' inequality for the flips with the one-box partition function (`flipEntropy_le`), `dQ = T dS` along
  thermal states and with the coupling running (`thermal_dQ`, `gowdy_thermal_first_law'`); the thermal lattice uniform in the
  number of points and Cardy's formula (`thermal_uniform`, `hole_entropy`); one pair of Gibbs equations for the lattice, the
  anti-de Sitter hole and the rotating hole (`three_bodies`), with `E = 4TS = 4(M − ΩJ − G)` (`hole_ledger`). FIX to the
  briefs, found by the builders: the entropy of the flips is at least the two-outcome entropy of the flip probability
  (`binEntropy_le_ent`), not the reverse; the thermal heat is not extensive at a fixed length (`not_extensive`); the right
  entropy is not the heat (`heat_is_not_right_entropy`). Root II is not proved.
- PROVED, the join on the linear lattice (`Vendor/Whole/Dec25/RootIILimit/Heat*.lean`, 9 modules, 48 theorems; one independent
  checker, confirmed with caveats): the flip as Bogoliubov's number, the heat as frequency times it, the first law with
  temperature times entropy (`modes_first_law`), and `flips_not_heat` (flips and entropy uniform in the number of points, heat
  like `log n`); the late temperature `κ/2π` beside Hawking's (`hole_temp`). The table is open. Three more jobs are on Gibbs'
  inequality for the tree's own lattice, Cardy's formula, and the hole's action.
- PROVED, classical (`RootIILimit/ThermoTort*.lean`, 4 modules, 28 theorems; checked: confirmed): `κ₊` is the unique rate of the
  hole's path in any tortoise coordinate; the zeroth law; `M`, `J` as Komar integrals at the outer horizon. FIX to an earlier
  check: the interior derivative of the tortoise coordinate was already in the tree (`Horizon.hasDerivAt_rstar`).
- CONSTRAINED, Root II still open (`RootIILimit/Window*.lean`, 4 modules, 28 theorems; checked, confirmed with caveats):
  `core_window`. FIX to the builder's report, from the check: the bounded-slope window is not closed; its exclusion rests on
  `ExpGap` or `BoundedVelocity`, neither proved.
- COMPILED (`Vendor/Whole/Dec25/SymSqEntire/Shimura/Proved.lean`; 2026-12-25 night):
  **`symSqEntire : SymSqEntire` with nothing assumed**, standard axioms. The arithmetic piece that was open is proved in
  seven modules to a second interface (`GaussInterface.lean`), each confirmed by its own independent checker: `gaussTwist`,
  `gaussSign` (Gauss's sign of the quadratic Gauss sum at every odd prime, new to the tree and absent from Mathlib, from
  Hecke's functional equation for `ℚ(ζ_p)`), `oddLocal`, `twoPart`, `zeroSeries`, `coprimeSeries`, `gaussJoin`. Three
  checkers of the chain as a whole have confirmed it since.
- PROVED, the reading of the energy (`Vendor/Whole/Dec25/RootIILimit/Flip*.lean`, 6 modules, 33 theorems; one independent
  checker, confirmed with caveats): the first law of the Gowdy lattice (`gowdy_first_law`), the heat as the sum over the
  flips (`heat_hasSum`, `gap_flip_le_heat`, `heat_eq_zero_iff`), the lattice's `λ` obeying the classical law
  (`lattice_lambda_law`), and `heat_unbounded_of_field`: a field with the clauses needs heat that is not bounded in the number
  of points. Root II is not proved. Not done: the join of the tree's temperature and entropy to the lattice's heat.
- PROVED, classical (`Vendor/Whole/Dec25/RootIILimit/Thermo*.lean`, 5 modules, 38 theorems; one independent checker,
  confirmed with caveats): the rotating hole's `κ`, `Ω`, `A`, `J`, `M` and the energy `∫λ_τ = 4TS` as readings of its Gowdy
  fields at each horizon (`outer_reading_iff`), satisfying the first law (`hole_gowdy_first_law`). NEG: that energy is not
  the mass (`energy_is_not_the_mass`).
- PROVED, constraints on Root II's statement (`RootIILimit/{Seed*, SeedRun, Slice*, Billiard*}.lean`, 17 modules, 81
  theorems; three builders, three checkers, confirmed with caveats; `SeedRun` from a checker's file): `core_Z_zero`,
  `no_core_one`, `renormalised_no_field'`, `gowdy_all_but_signal`, `root_ceiling`. None of the fields of `CoreInputs'` is
  discharged for a renormalisation that can serve Root II, except `tests`. FIX to a builder's report, from the check:
  `WeakGap` was reported as not proved; it is `CircleBox.exists_uniform_gap`.
- PROVED, joins (`TorusJoins/{Orbit*, Brandt*}.lean`, 6 modules, 50 theorems; checked, confirmed with caveats): the number of
  turns of the hole's orbit at every prime (`hole_turns`: 1, 2 or 4, by a Pell equation over `ℚ(√p)`), its factor of the
  Selberg product; the cover's lattice as the kernel of the quaternion mod `ℓ` and the left ideals as annihilators of lines
  (`kernel_lattice`, `leftIdeal_eq_ann`). The sums over lines are still invariant under any permutation of the lines.
- PROVED (`NoEscape/Level*.lean`, 4 modules, 30 theorems; checked): the no-escape arithmetic for recursions that hold only
  at primes above `2⁵⁹`, and for every eigenform of Eichler's link at every spin with one constant (`link_mass_ratio`). The
  even waves waited for `EvenCoeffL2` (**overtaken 2026-12-30**: proved, `RH.WaveSystem.EvenCoeff.evenCoeffL2_eigen`, and no mass escapes, `even_cusp_le`).
- REDUCED, not proved (`LimitsAreArea/After*.lean`, 4 modules, 26 theorems; checked): `LimitsAreArea` is equivalent with
  nothing assumed to the vague form, to `QuantumUniqueErgodicity` and to the bare existence of the limits
  (`limitsAreArea_equivalents`). FIX to the builder's report, from the check: `SymSqLine` has no vacuity defect; the cusp
  bound does give a uniform lower bound for wide profiles.
- NOTED (`InputJoins/MazurRibet.lean`, 14 theorems; checked): `MazurRibet` is open, split into `MazurIrreducible` and
  `RibetLowering`; `IsEmpty FreyPackage` and Mathlib's `FermatLastTheorem` were already theorems with no hypothesis
  (`RH.BealBridge`, from OpenAI's Beal, 2026-12-14), so the Frey route's end does not wait for it.
- CHECKED (`Rank16Joins/`, two checkers, confirmed with caveats): `CountCL` at `p = 3` from the lattices, 4147200
  (`genusNbr_three`), kernel-checked and independent of `τ`. FIX: `τ(3) = 252` is not derived from the count; the two agree.
- STARTED (2026-12-25 evening, eight jobs, each one builder then one independent checker; **all have reported since**, their results are the entries around this one): `LimitsAreArea`
  after `NoEscape` (the equivalences with nothing assumed, the Eisenstein part, `RamanujanPetersson → LimitsAreArea`); Root II's
  `CoreInputs'`, field by field: the three inputs of the evolution clause, the uniform tests with the time slice and locality,
  the decoupling into billiards with the classical limit of the limits; the hole's orbit (half period at 3, which primes give
  a square, its factor of the Selberg product); the covers matched to the ideals of norm `ℓ` by their lattices; the no-escape
  arithmetic for Hecke recursions with a level and for the even waves; `MazurRibet`. Still running from the round before:
  `CountCL` at odd primes. Started after those reported: `UniformSpeed` for the Gowdy couplings; a speed bound without the
  cut by the energy current; the lattice's first law with the flip as the heat (`Flip*`); the horizon's first law as the
  energy balance of the hole's Gowdy metric (`Thermo*`); the seven pieces of Shimura's integral.

### 2026-12-26
- FIX (Tom: "I also think the state is stale"): this page, `dag/STATE.md`, `dag/YM_MAP.md` and the README read against each other and the Lean.
  The gap's range was then `β ≤ 2/5` for SU(2) and `β ≤ 1/14` for every SU(N) (**overtaken 2026-12-29**: SU(2) at `β ≤ 11/25`, SU(3) at `β ≤ 3/20` and every SU(N), `N ≥ 4`, at `β ≤ 1/6`); `SymSqEntire` is off the open lists; the walls are a
  clause (`RootI_quantised`); the classical limit rests on one open input. At rank 16 `RH.PlaneJoins.GenusSteps.lattice_absShtuka` takes
  `GlobalHolonomy` as a hypothesis, which the README and the big picture had dropped. `SymPowBorn` at every rung is Ramanujan's bound restated
  (`RH.ColeyProblems.rp_iff_symPowBorn`), not the symmetric-power lift.
- PROVED: `RH.WaveExplicit.waveZerosOnLine_iff_primeSum`: the zeros of the waves on their line and square-root cancellation in the waves' sums over
  primes are one statement, with no Ramanujan hypothesis. The input is restated, not lowered.
- DECISION: Root I's open inputs are the four fields of `RootIInputs` (`openInputs_iff`). **Overtaken 2026-12-30**: two of the four are proved, accepted Lean, one is published, and `ContinuumCore` is a theorem (§1).

### 2026-12-28

- **TEST** (negative) the curvature of the space of gauge fields with the frames divided out, as a route to the gap (Ricci of the links, plus the gain from the frames, plus the Hessian of the action, positive at every field). One plaquette: positive up to
  `β = 3√3` in place of `2`. On periodic lattices with every plaquette near `−1` it fails by `β ≈ 1.0` on `6²` and `0.44` on `4³`; the gain does not grow with `β`. It does not beat `RH.PatchGap.uniformGap_two_fifths` and cannot reach weak coupling. Joins §174.

### 2026-12-29

- **YM, the light layer** (Tom: "Light YM layer. Outside YM theorems as named statements; prove the gap target from the one open input, fast compiles"; `Vendor/Whole/Dec29/YMLight/`,
  standard axioms, 23 s). The outside theorems as named statements: Alpöge and Sussman's cube bound read along a family whose spacing follows their running (`PassageAlong`), Tom's door
  (`TomDoor₃`). Their bound puts one box of bounded physical size on each family (`physicalBox_of_passageAlong`: `boxDefect ≤ cubeDefect ≤ 16 K n⁴`), which is `ChainOpen₃`
  (`chainOpen₃_of_passage`), so `JointExistenceWithGapAt gauge₃` follows from one inequality on their constant, `K n⁴ < 1/1280` (`ym_mass_gap_su3`); for every SU(N) a gap in physical
  units (`physical_gap_of_passage`). Link 5 is that number. Alpöge and Sussman's own theorem (`continuum_limit`) has clustering without a rate, so no gap.
- **YM, the input restated** (Tom: "Read their constant", then "Fluctuation input"; join 253 and `Vendor/Whole/Dec29/YMLight/Fluctuation.lean`, standard axioms, 7 s). Their cube constant is
  `2B + (log 2 + 2E) + H(1 + log x)` per coarse block, `E ≥ 1`: only `2B/n⁵` (the trivial connection on two tori) decays; the rest bounds the last stage's fluctuation integral from
  both sides and is extensive, so `K n⁴ ≥ 43` and `K n⁴ < 1/1280` is out of reach. With `log Z = vac + fluct` at the passage and the vacuum decay kept, `cubeDefect(ℓn) ≤ 32B/n + 16 n⁴ ε(n)`
  (`cubeDefect_le_of_split`), so a fluctuation rate `ε` with `n⁴ ε(n) → 0` gives a box of fixed physical size (`physicalBox_of_split`), `ChainOpen₃`, and with Tom's door existence with a
  mass gap at SU(3) (`ym_mass_gap_su3_of_fluctuation`). The open input is that rate: the blocked theory's finite-size correction at the passage, its own gap.
- **YM, the descent chain** (Tom: "Descent chain. Reduce it to ≤ 4P+8 log P+36 Migdal–Kadanoff steps from P to the proved strong-coupling gap"; `Vendor/Whole/Dec29/YMLight/Descent.lean`,
  standard axioms, 10 s). For SU(2), from a plaquette weight with curvature bound `P` at the passage: `near_of_peak` (`Peak K ω → Near (Kπ²) ω`, from `peak_osc`), `descentSteps_le` (at most
  `4P + 8 log P + 118` steps to `K ≤ 2⁻²¹`; CurvatureBite's 36 reach the weight's own gap region `K ≤ 1/75`, SameTable's box test needs the flat end, 82 more), `descent_flat` (`defB ≤ 1/100`
  on the box `2`), `boxDefect_le_of_descent`, `physicalBox_of_descent` (box of side `ℓ·2^{n+1}`, bounded physical size), `physical_gap_of_descent`. Open: `PassageDescent`'s comparisons,
  the junction (their blocked theory against a plaquette weight with curvature `P`) and `Purer` at each step (ym_gap's `CompressionAt`; `D_sandwich_sharp` rules out two-sided bond moving).
- **YM, the junction** (Tom: "The junction. Compare their blocked theory at the passage with a plaquette weight of curvature P"; `Vendor/Whole/Dec29/YMLight/Junction.lean`,
  13 theorems, standard axioms, 11 s). `junction_identity`, `junction_iff`: the junction holds exactly when the free energy of the true theory over the weight is superadditive in the period,
  `1 − P_β(ℓs) = e^{F(2s) − 2F(s)}(1 − defB ω s)`. `junction_of_perSite`: a free energy per site cancels. `slack_of_sandwich`: a per-site sandwich leaves `16(c₊ − c₋)s⁴`, so their pointwise bounds
  cannot give it. With Wilson's own weight at `P` (`peak_wilson`) the junction is the compression `P_β(ℓs) ≤ P_P(s) + η` (`compression_of_slack`), and the hypothesis splits: `PassageCompression`
  along the family, and `WilsonDescent P`, at most `4P + 8 log P + 118` `Purer` steps at one coupling, which give the uniform gap at `P` (`box_at_passage`, `uniformGap_at_passage`). Together:
  `physicalBox_of_compression`, `physical_gap_of_compression` (SU(2), `η ≤ 1/500`). Open: `WilsonDescent P` and `PassageCompression`.
- **YM, the steps at the passage coupling: a negative and its repair** (Tom: "Steps at P. Attack WilsonDescent at one coupling through purer_iff"; `Vendor/Whole/Dec29/YMLight/Steps.lean`,
  11 theorems, standard axioms, 21 s). NEGATIVE: `WilsonDescent P`, `PassageDescent` and SameTable's `condenses_at_entry` ask `Purer` down to the flat end, where it fails. A weight with
  fundamental coefficient `a` has a true defect of about `6(2L₀)³a^{4L₀}` (tubes winding in time), and a Migdal–Kadanoff step sends `a` to `256a⁴`, so below `a = 1/16` the small table falls faster
  than the big one (`mk_outruns_iff`; `not_purer_strong`, `not_purityStep_of_rates` on the leading tubes as named rates). The flat end `K ≤ 2⁻²¹` has `a ≲ 2⁻²³`. Physics, from the strong-coupling
  expansion, with Lean for the rates form. Above the line Migdal–Kadanoff is the slower flow (`1/4` against `0.2575` per doubling) and the step has the right sign. REPAIR: stop at the crossover
  with any end box (`chain_to`, `WilsonStop`, `box_of_stop`, `uniformGap_of_stop`, `physical_gap_of_stop`). Open: `Purer` above the line, the stopped weight's box at influence up to `1/4` (the tree
  has `τ < 1/14`, `defW_le_of_infl`), the compression.
- **YM, the bridge, the entry and the collapse** (Tom: "try all 3"; `Vendor/Whole/Dec29/YMLight/{Bridge, Entry, Collapse}.lean`, 13 + 7 + 9 theorems, standard axioms).
  PROVED: `defB_eq_defW` (SameTable's box defect is PurityStep's for every weight; the time-slicing redone for weights); `defB_renorm`; `uniformGap_of_steps_to_entry` (the gap at `P` from the
  `Purer` steps to the tree's entry alone, at most `4P + 8 log P + 36`, box enlarged: the end of the descent is proved); `near_conv`, `near_mkStep`, `near_mkIter` (convolution squares the deviation
  from constant; a step sends `ε` to `2¹⁷ε⁴`); `not_purer_chain_of_mass`, `eventually_not_purer_chain`, `not_wilsonDescent_of_mass` (every long chain into the collapse is false for a theory with a
  finite mass, named). NOT REACHED: the box at influence up to `1/4`. The tree's box bound is Dobrushin's, `τ(12 + s + 1/s) < 1`; PatchGap's slab loss has a forgetting constant of the whole slice. The
  missing statement is a local slab-loss forgetting. Open: `Purer` above the crossover, that estimate, the compression.
- **YM, the slab-loss forgetting made local** (Tom: "Local slab-loss forgetting"; `Vendor/Whole/Dec29/YMLight/{PatchLocal, PatchEnds}.lean`, 24 theorems, standard axioms).
  PROVED: `slab_forget_one` (one link of the first slice moves the mean by at most `2c⁻² r⁻¹ ‖a‖ r^{n+1}`, volume-free), `slab_forget_poly` (any change, `3L³` times that), `trace_doubling_gen`,
  `defB_le_of_forget` (the box from any forgetting rate of the slab with the last slice held), `endForget_of_endLoss` (that rate from slab losses with both ends held, by `cov_decay`),
  `eventually_defB_small_of_endLoss` (losses with `2δt + 4δs < 1` make the box pure), `uniformGap_of_steps_endLoss` (the descent stops at the slab-loss criterion). Open: `EndLoss`, the
  losses with the last slice frozen, for the stopped weights between the entry and the crossover.
- **YM, Wilson's slab losses with both ends held; the one box up to `β = 2/5`** (Tom: "Wilson, ends held"; `Vendor/Whole/Dec29/YMLight/EndLossWilson.lean`, 11 theorems,
  standard axioms). PatchGap's `loss_space` and `loss_time` redone for any set of free links (`loss_spaceJ`, `loss_timeJ`), so `endLoss_wilson`: the losses `18/100` and `1395/10000` hold with both
  ends held, `β ≤ 2/5`. With `eventually_defB_small_of_endLoss`: `smallBox_two_fifths`, **`SmallBox 2 β` for `0 ≤ β ≤ 2/5`** (link 5 at strong coupling, from `1/8`). Open: the losses of the
  Migdal–Kadanoff weights near the crossover.
- **YM, the descent Wilson to Wilson** (Tom: "Wilson chain"; `Vendor/Whole/Dec29/YMLight/WilsonChain.lean`, 8 theorems, standard axioms). TwistedTorus's step at a falling
  coupling is needed only on the window `(2/5, P]` for a good box at the passage coupling (`good_at_passage`); with the passage compression, a gap in physical units (`physical_gap_of_run`).
  The compression needs only one small box at `P` (`physicalBox_of_passage_box`), so below the passage the open input is `SmallBox 2 P` at the single coupling `P`; the Migdal–Kadanoff steps,
  the window step and the ActionBound inequality (`smallBox_passage_of_bound`) are routes to it from the box at `2/5`. Open: the compression and `SmallBox 2 P`.
- **YM, the passage compression as a matched Wilson chain** (Tom: "The compression"; `Vendor/Whole/Dec29/YMLight/WilsonCompression.lean`, 12 theorems, standard axioms).
  A chain of doublings from `P` up to the bare coupling is the compression with block `2^k` and slack `3/800` (`compression_of_chain`, `compression_of_matchedAt`); with the window, one Wilson
  chain gives the gap (`physical_gap_of_matched`). NEGATIVE for fixed rates: under two-loop spacing `a ∝ β^{51/121} e^{−(3π²/11)β}` (`twoLoop_exponent_su2`), no chain at a fixed rate up to
  `11 log 2/(3π²)` stays matched (`not_matched_oneLoop`); faster rates compare boxes shrinking in correlation lengths (physics). The fall must run with the two-loop coupling. Open: `MatchedChain`.

- FIX (Tom: "i'm concerned we havne't been updateding the dag and state here properly"). The statement graph had stood still since 23 December: 3,993 modules with
  about 56,800 theorems were not on it, and it had no edge into the ports, so `RH.generalized_riemann_hypothesis` was drawn as resting on nothing. The full
  generator walked Mathlib once for every door, so nobody ran it. `scripts/graph_update.py` reads only what is new and takes reachability from the edges (the same answer as the full
  run on all 23,800 rows of that day). The summaries of this page and of `dag/STATE.md` were three days behind their own tables; fifteen folders had no row in STATE §5.

- **YM, the 4D Dirac spinor sheet, worked out** (Tom: "have we connected the dirac spinor to any of this", "the dirac 4d spinor", "Yes, work it out"; on paper, no Lean).
  NEGATIVE only for the two models built here (spinors glued on sites, and on links), not for the Dirac spinor line. Tom, the same day: "there is somethig there", "chase this its there"; the line continues through the two hands: the tree's `RH.FractalFabric.charge` is the lattice `F ∧ F`, `charge_le` the inequality between the two hands, and the cheapest clog (`clog_limit`, cost `→ π²` with charge an odd multiple of `2π²`) a field of topological charge one half that becomes one-handed in the limit. In the tree's chiral basis (`RH.DiracTwistor.dirac_iff`: the first two components one hand, the last two the other) the tensor bilinear
  `ψ†σ_μνψ` is `η^a_μν n_L^a + η̄^a_μν n_R^a` ('t Hooft's symbols): the six plaquette planes split 3 + 3, the self-dual ones carry the Hopf rotor of the left hand and the
  anti-self-dual ones that of the right, and both phases drop out, as in `RH.DiracTwistor.hopf`. *Glued on sites* through it, the model is two O(3) models on `ℤ⁴`. In 2D
  each has the gap at every coupling (`RH.RotorGap.rotorGap2D`, `spinor_sheet_gap`); in four dimensions an O(3) model orders at weak coupling with massless spin waves
  (Fröhlich, Simon and Spencer's infrared bound, 1976; not in the tree), so there is no gap. The 2D gap came from the dimension, where the sigma model's coupling has no
  dimension and runs. *Glued on links*, a Dirac spinor with unit hands is `(U_L, U_R) ∈ SU(2) × SU(2) = Spin(4)`, the bilinear is Wilson's plaquette in each hand, and the
  model is two SU(2) Wilson theories; the mass term `Re tr(U_L U_R†)` joins the hands and at large mass leaves one SU(2) theory at `2β`: the same open link. *As matter*
  (`RH.QuarkPair`, `Vendor/Whole/Dec27/DefectClimb/QuarkPair.lean`, Wilson's lattice Dirac operator on the tree's links) it screens, and in the chiral limit gives massless pions: it is the matter test of
  `dag/YM_MAP.md`, not a route. What carries over from 2D is the analogy itself: the 2D O(3) model is the counterpart of 4D Yang–Mills, not of a 4D spin model.

- **YM, the two hands and the clog** (Tom: "the dirac 4d spinor", "chase this its there", "Yes, one-handed"; `Vendor/Whole/Dec29/DiracHands/`,
  13 theorems, standard axioms). The Dirac spinor's line, continued: `charge_le` is the inequality between the two hands of `Spin(4)`, and its
  remainder is the defect of one hand (`RH.DiracHands.hands_le`, `face_of_hand`: no defect is lattice self-duality). The cheapest clog has one
  hand's defect below any `ε` on large blocks (`RH.ClogLimit.cheapest_one_hand`, with `cut_charge`). The long join of the thick clog to the walls
  was tried on paper and fails: the short sheet's frame turns only at full curvature, `π²/(2l²)` a place, so a longer join costs more; the string's
  price reaches `π²` only with a field one-handed everywhere between walls at rest. Open: that field, and the index theorem on the clog.
- **YM, the clog at rest and its walls** (Tom: "Prove price → π²", "its going to be gravities pull I bet"; `Vendor/Whole/Dec29/DiracHands/RestFar.lean`,
  27 theorems, standard axioms). Correction to join 385 and `RestClog.lean`: with the walls a fixed `5l` apart the cheapest clog at rest does not
  tend to `π²` but to a hair above it, because a one-handed field reaches rest only in the limit (a self-dual field at rest on a wall is flat) and
  the walls cut off its tail. Moving the walls out never raises the price, and it falls to the far price (`priceB_mono`, `recede_tendsto`); the tail
  is pulled back at the rate `π/l` of the twisted sheet's lowest mode (computed: the tail at `5l` is worth `3·10⁻⁵`, `1·10⁻⁵` at `l = 2, 3`). Open:
  `farPrice l → π²`, its lower half on the tile's shape, its upper half the one-handed field at rest.

### 2026-12-30

- FIX (Tom: "live proof is likely very very stale and poisioning the agents", "we need to look at what we have an update things"). §§1–4 had not followed the register: 13 of the 16 commits to this page on 2026-12-30 wrote here and
  left the tables as they were. Corrected against the Lean: the gap and the box (SU(2) at `β ≤ 11/25`, SU(3) at `β ≤ 3/20` and every SU(N), `N ≥ 4`, at `β ≤ 1/6`, where the page had `1/14` for every SU(N)); `RamanujanPetersson`,
  `WaveZerosOnLine`, `DeligneDelta`, `DeligneBound` and level 2 are proved in accepted Lean; `TowerLefschetz` and `NetworkDense` are theorems; strong BSD is proved; the even sector is stated and proved; Lehmer holds below `396156469247999`, not `5970239999`; the
  Komar integrals and `hawking_metric` are there. Entries here that a later theorem overtook carry a note in place. The same ranges and statuses corrected in `dag/STATE.md`, `dag/YM_MAP.md` and `docs/record/open.md`.
- **Thesis chapter 9 against the gap** (Tom: "review chapter 9", "prove it all in lean", "Test large-d hypothesis"; joins 474, 483, `Vendor/Whole/Dec30/ThesisCh9/`,
  37 theorems, standard axioms).
  - PROVED (`RH.ThesisCh9.tower_ratio_isLUB`, `prime_root_mass`, `root_q_tendsto_one`): in the strict-root reading of link 5 the supersingular tower's uniform
    ratio is exactly `2√q/(q + 1) = T_min/T_HP`, so a prime certifies at most a lattice mass `log cosh η_q` (`0.0589` at `q = 2`; the span form was ym_gap's
    `WickAngle.one_lt_heckeSpan`, 2026-11-23), and a continuum family's roots need `q → 1`, AdS dimension `2q/(q − 1) → ∞`.
  - NEG, TEST (numbers, not Lean): **the weak-coupling lattice is not the AdS black hole at large `d`.** With the tree's map (one SU(2) link at `β` has ratio
    `I₂(β)/I₁(β) = sech η`, `RH.PastExtremal.link_is_network`; `d = 2q/(q − 1)`, `RH.HorizonFreeEnergy` `coth_rapidity_degree`) large `d` is weak bare coupling:
    `d = 2.16` at `β = 2.5`, `3` at `β = 10.9` (`q = 3`), `4` at `β = 26.0` (`q = 2`), growing like `√(β/3)`. The window holds the lattice only up to the
    crossover: scalar glueball `a·m = 0.707` against the window's `0.679` at `β = 2.5` (inside), `0.344` against `0.620` at `β = 2.74` (outside; ym_gap's
    numbers); at `β = 26`, where the window asks `0.0589`, two-loop running gives `≈ 6·10⁻²⁸`. The window predicts `a·m ≈ 3/(2β)`, asymptotic freedom `e^{−2.69β}`.
    The `d` that would fit is `(d − 1)² = 1/(1 − e^{−2am}) ≈ ξ/(2a)`: `7.1` at `β = 4`, `83` at `β = 6`, `6·10⁴` at `β = 11`, i.e. `β ≈ 0.743 log(d − 1)`
    for SU(2). Chosen that way the window is the correlation length rewritten and carries no input; to supply the gap, something on the AdS side would
    have to force `1/g² ∝ log d`, and nothing in the tree does. Lesson, as for `MixCount` and `fixed_rate_unbounded`: the Hecke and horizon objects
    carry the bare coupling (exact in 2D, `hecke_edge_squeeze`), not the running one; no fixed-`q` object, graph or hole, reaches the open link.
  - FIX (Tom: "what are you missing"; `RH.ThesisCh9.blocked_root_two`, `exists_block_two`): the large-`d` reading came from one Hecke step per lattice
    step. With a step spanning `b` time steps, a gap `e^{−δ}` makes every block with `bδ > log(3/(2√2))` a strict root at `q = 2` (AdS₅, `d = 4`) in every
    large volume. The physical dimension and the prime agree; the continuum needs that block (`≈ 0.059 ξ/a`) to be a root in every volume, the growing box
    of link 5, not `q → 1`. The right test of the AdS reading is thermal at `d = 4` (Hawking–Page against deconfinement, at large `N`, where both are first
    order), not coupling against dimension, and not SU(2), whose deconfinement is second order.
  - TEST (numbers, not Lean; Tom: "Run thermal test"): **AdS₅ Hawking–Page at `d = 4`, `q = 2`, against large-`N` lattice deconfinement.** From the tree's
    closed forms (`RH.HorizonFreeEnergy`, `RH.HotHole`, `RH.HotHole` `SoundSpeed`: `T ∝ 4ρ + 2/ρ`, `p = ρ⁴ − ρ²`, `ε = 3(ρ⁴ + ρ²)`, `s = ρ³`) against
    Lucini–Teper–Wenger's continuum latent heat `L_h^{1/4}/(N^{1/2}T_c) = 0.766(40)` (hep-lat/0502003, eq. 38) and Panero's large-`N` trace anomaly
    (0907.3719, eq. 17, Table 4), everything in units of each side's own latent heat, so no normalisation enters.
    - Pass, structure: first order at large `N`; `p(T_c) = 0` and `Δ(T_c⁺) = L` (lattice `0.94`); a supercooled plasma with negative pressure (`p = −F < 0`
      below `T_HP`, as Cohen et al. 2006.14545 argue for large `N`); `Δ/T⁴ ∝ (T_c/T)²` above `T_c` (AdS: `ε − 3p = 6ρ²`, the S³ curvature; lattice: the
      fuzzy-bag term); approach to conformality: `ε/3p = 1.110` against `1.086` at `3T_c`, `c_s² = 0.316` against `0.320`.
    - Fail, near `T_c`: the `T²` coefficient over the latent heat is `9/4` in AdS₅ against `1.13 [0.92, 1.40]`; the trace-anomaly peak sits at
      `8/(3√6) = 1.089 T_c` against `1.01 T_c` at large `N` (`1.1 T_c` is SU(3)'s); `c_s²` at `1.02 T_c` is `0.13` against `0.19`. The peak height over `L`,
      `1.07` against `0.94`, is within the latent heat's error. Untested: the spinodal `T_min/T_c = 2√2/3 = 0.943` (no large-`N` number found).
    - Reading: the tree's AdS objects belong to the thermal deconfinement transition at `d = 4`, where they are right in structure and off by a factor
      near 2 in the `T²` term with no free parameter. They take the scale as input (`R ↔ 1/T_c`; ym_gap `PLAN.md`: "no dynamical scale"), so they do
      not touch link 5's zero-temperature gap.
    - PROVED, the AdS side (`Vendor/Whole/Dec30/ThesisCh9/AdsThermal.lean`, `RH.ThesisCh9.ads5_thermal`, 13 theorems on `RH.HotHole`'s definitions):
      trace anomaly `ε − (d − 1)p = 2(d − 1)ρ^{d−2}` (`anomaly_eq`); `p = 0` and anomaly `=` latent heat at Hawking–Page (`at_hawkingPage`); negative
      pressure supercooled (`supercooled_negative`); the `T⁻²` tail in every `d` (`anomaly_tail`) with coefficient `(2(d − 1)/d)^{d−2}` of the latent
      heat, `9/4` at `d = 4` (`tail_over_latent`); the peak `81/16384` exactly at `ρ² = 3/2` (`peak_ads5`), at `T/T_c = 8/(3√6)`
      (`peak_temperature_ads5`), height `2187/2048` of the latent heat (`peak_over_latent_ads5`).
  - TEST (numbers, not Lean; Tom: "run the running horizon test"): **a fitted confining horizon matches the lattice; it is not the Yang–Mills running (FIX below).** The
    Einstein–dilaton black holes of improved holographic Yang–Mills (Gürsoy, Kiritsis, Mazzanti, Nitti, 0903.2859: `V(λ) = 12{1 + V₀λ +
    V₁λ^{4/3}[log(1 + V₂λ^{4/3} + V₃λ²)]^{1/2}}`, `V₀ = 8β₀/9`, `V₂` from `β₁/β₀² = 51/121`, their fit `V₁ = 14`, `V₃ = 170`), solved here in their
    scalar variables `X = Φ′/3A′`, `Y = f′/4fA′` (eqs. A.11–A.12, rederived) from each horizon to `λ₀ = 0.01` (converged against `0.008`); `T`, `s` from
    `∫dΦ/3X`, `∫X dΦ`; `F = ∫ s dT` from the small holes. Boundary flat: the scale comes from the running, not from a sphere. Against the same
    large-`N` data, in units of each side's latent heat: `L/(N²T_c⁴) = 0.338` (lattice `0.344`); `T²` tail `1.21` (lattice `1.13 [0.92, 1.40]`, fixed-`q`
    AdS₅ `9/4`); peak at `1.03 T_c` (lattice `1.01`, AdS₅ `1.089`); peak height `1.02` (lattice `0.94`); `c_s² = 0.20, 0.29, 0.32` at `1.1, 1.5, 3 T_c`
    (lattice `0.22, 0.28, 0.32`); `ε/3p = 1.078` at `3T_c` (lattice `1.086`). Scan of the fitted pair, `V₁ ∈ {7, 14, 28}`, `V₃ ∈ {50, 170, 500}`: the tail
    stays in `[1.00, 1.38]` in all nine; the curves depend almost only on the latent heat (`(14, 170)` and `(28, 500)` agree to three digits), so given
    `L` the rest follows.
  - FIX (same day): **that coupling does not run like Yang–Mills.** `V₂ = 5.3·10⁻⁹`, so inside the logarithm `V₃λ²` beats `V₂λ^{4/3}` for every
    `λ ≳ 10⁻¹⁶`: the two-loop coefficient is reproduced only below that. Above `λ ≈ 2·10⁻³` the term `V₁√V₃ λ^{7/3}` exceeds the one-loop `V₀λ` (tenfold at
    `λ = 0.01`); below it the one-loop term leads, so the caveat first written here named the wrong loop. The model's β-function `3λX₀` is `23, 94, 249,
    116, 35, 11` times the two-loop one at `λ = 0.01, 0.03, 0.1, 0.3, 1, 3`. What matches the lattice is a confining dilaton potential whose two
    parameters GKMN fitted to lattice data, and once the latent heat is given the rest follows: the test checks the solver and the universality of such
    potentials, it tests no statement of ours, and no arithmetic enters it. The tree's own running is `YangMills.RicciFlow.hatBeta_coarse` (one block
    step toward the coarse lattice is the Ricci flow of the group for the time `11/(12π²)·log b`) and `RH.YmChainJoins.drop_lt_running`,
    `blocked_length_unbounded` (a Migdal–Kadanoff step of scale two drops `C/32`, below the running's `11C log 2/(24π²)`, ratio `0.971`, so the blocked
    length outgrows every physical length). `RH.ThesisCh9.blocked_root_two` asks a block `b > log(3/(2√2))/δ` with `δ` the gap in lattice units; that
    block is a bounded physical time `b·a` exactly when `δ/a` stays above a positive number, which is link 5 again. The running is the open input of the
    gap, not a correction to the thermal factor 2.
  - PROVED (Lean, Tom: "Join Blocked to the running"; join 507, `Vendor/Whole/Dec30/ThesisCh9/BlockedRunning.lean`, 9 theorems, standard
    axioms): **the root at `q = 2` in physical units.** A block of physical time `b a > log cosh(½ log 2)/m` is a strict root at `q = 2`
    (`RH.ThesisCh9.rootTwo_of_time`), and the root time is bounded exactly when the physical gap is (`rootTime_bounded_iff`). Under the exact
    running, the Ricci flow of `S³` (`flow_block`: the same clock as ym_gap's `hatBeta_coarse`), the block from any `β` to `11/25` has one
    physical size (`running_block_fixed`) and lands on the proved root (`ricci_root_two`); the Migdal–Kadanoff block, `3%` more doublings,
    outgrows every physical length (`mk_block_unbounded`, `running_fewer_doublings`). Link 5 has not moved: all three put the open input at the
    way back from `11/25` at the running's rate (`RH.WeakCoupling.OneStepAbove`).
- **The five proved results in the proofs** (Tom: "where not using hodge, beal, bsd, or naviar stokes, poincelari enough in the proof's", "they are all
  proved", "if we don't have the full port just name and cite from the proof and see if it solves"; join 469, `Vendor/Whole/Dec30/FiveProved/`,
  16 theorems, standard axioms).
  - COND (`RH.FiveProved.gap_ranges_with_szz`): Shen, Zhu and Zhu's Poincaré and log-Sobolev inequalities (Comm. Math. Phys. 400 (2023), Assumption 1.1:
    `β < N²/48` in the tree's normalisation), read on the slab and named (`ShenZhuZhu`), give the volume-uniform gap of SU(3) to `3/16` and of
    SU(N ≥ 4) to `N²/48`, past `3/20` and `1/6`; SU(2) unchanged (`1/12 < 11/25`). Weak coupling untouched.
  - FIX: Navier–Stokes is already in the proved range: `RH.PatchGap.patch_energy` and `sweep_contract` take Alpöge and Buckmaster's `stretch_mean_bound`
    (averaged, then absorbed) and feed `RH.PatchWide.uniformGap_wide`; its stretching gate is the 4D open link as `MagneticBound` and `MoveBound`
    (`RH.MagneticPath.ratio_of_path`, compact operators).
  - FIX: `TowerLefschetz` is a theorem (`RH.TowerShape.towerLefschetz`, 2026-12-29); §4's Weil entry listed it as left, and is corrected.
  - NEG: the Ricci flow of SU(2) = S³ is a homothety (`RH.FiveProved.coupling_ricciFlow_iff`); it carries the coupling into the gap in the last `11/100` of
    its flow time (`ricci_flow_reaches_gap`) and no more, Perelman's entropy being constant along it. `PerelmanPoincare` and `NavierStokesC` (named) have
    no consumer in the three proofs.
  - SOLVED (join 477): `RH.ColeyProblems.NavierStokesA` (Fefferman's (A)) is false on Alpöge and Buckmaster's unforced blow-up, named
    (`RH.FiveProved.not_navierStokesA`); the order clause of strong BSD needs no hypothesis (`strongBSD_order_clause`); the closing steps of the zeros, the
    rank, abc and Beal are one theorem on `LegModification` (`one_balance`).
  - TEST (by mechanism): Perelman's W for the block flow is `−log(1 − defB)` at each scale, monotone exactly when `Purer` holds (`purer_iff`); the fluid's
    fixed point leaves a fresh discrepancy per doubling, so `OneStepAbove` needs `Σ_j d(β_j) < ∞`; the pulse covariance gives each odd insertion heat
    `O(1)` with `n` and `ħZ` cancelling, short of `split_no_small_heat`; Beal's spectral inequality does not reach `NFProbes`.
  - COND (join 482, `RH.FiveProved.smallBox_ranges_with_szzEnds`): with Shen, Zhu and Zhu held at both slab ends (named, `ShenZhuZhuEnds`), the
    one-box inequality `SmallBox` itself holds for SU(3) to `3/16` and SU(N ≥ 4) to `N²/48`; the step from a forgetting rate to the box is proved for every
    `N` (`smallBox_of_forget`).
  - REFORM (join 489, `RH.FiveProved.purer_iff_mono`): SameTable's `Purer` is the monotonicity of the block flow's W-functional `−log(1 − defB)`; along the flow it carries the coarse end's purity to the fine start (`defB_chain_le`). The sign is open.
  - PROVED (join 499, `RH.MKSpectral.box_mkIter`, `twoWay_mkIter`, `purity_mkIter_mono`): every Migdal–Kadanoff iterate's box is a `Box`; at fixed spatial sides purity rises with the period. `Purer` still needs more than positivity (`known_not_enough`).
  - NEG (join 502, `RH.PurerInputs.known_not_enough_with_vacuum_centre`): one vacuum and the centre symmetry, with positivity, symmetry, extensivity and bond moving, do not give `Purer`; it needs the step to move heat onto the flux sector (`purer_phases_iff`). Untried input: 't Hooft's duality, which the counterexample fails (`not_spectral_twist`).
  - NEG (join 510, `RH.PurerDuality.known_not_enough_with_duality`): 't Hooft's duality, with every earlier input, does not give `Purer`; the defect sits in the sector every twist cancels. What is left is one inequality on the step: heat onto the flux sector at least as much per site as onto the vacuum (`purer_mphases_iff`).
  - PROVED (join 516, `RH.TwistBondMove.hooft_big_le_small`, `twRatio_step`): bond moving holds for the box with the 't Hooft twist, exactly; the heat inequality on the step is now `twLoss ≤ loss` (the twisted box loses no more free energy at the step than the plain box).
  - PROVED (join 519, `RH.TwistJoin.noFluxZ_big_le_small`, `fluxFrac_step_iff`): bond moving lowers the no-flux sector with no hypothesis; the heat inequality `twLoss ≤ loss` is exactly the tree's flux fraction not falling under blocking. Open.
  - PROVED (join 530): on the 2D SU(2) torus the twist raises the mean action at every area (`twistRatio_mono`); on the 4D Wilson box this is equivalent to the twisted ratio falling with β (`twRatio_anti_iff`). The 4D inequality needs a Ginibre inequality for SU(2), not known.
  - NEG (join 546, `RH.FibreGinibre.no_ferro_shift`): conditioning SU(2) on its Hopf base leaves a frustrated abelian plaquette; the frustrating sign is the centre `j² = −1`, so the Hopf route does not give the SU(2) Ginibre inequality; Ricci flow and base averages do not repair it.
  - NEG (join 554, `RH.CentreHeat.heat_fails_centre`): on the centre `ℤ/2`, with the same box, twist and step, ingredient (1) holds at every coupling (Ginibre, `twRatio_antitone`), yet `twLoss > loss` at weak coupling on every box with `4ta < 4^{bc}`. An abelian twist costs a sheet of area `bc`, and the step falls short of it by a factor 4 per coarse plaquette (`mkw_ratio`). So no argument valid for `ℤ/2` proves the inequality, and ingredient (1) does not carry it. For SU(2) the input has to use the twisted flat field (`RH.TwistedTorus.bg`, the anticommuting `i`, `j`); at weak coupling on a fixed box it is a comparison of two twisted determinants. Open.
  - PROVED / FIX (join 555, `RH.TwistCost.twist_cost_su2`, `twist_cost_centre`): the SU(2) twist on a fixed box costs at most `6N log β` (from `RH.TwistedTorus.box_limit`), the centre's at least `2β m₂m₃`, so the mechanism of join 554 cannot run for SU(2). FIX to join 554: at a fixed box the SU(2) comparison tends to `log A(box) − log A(2·box)`, a lattice artifact (on paper: the plain box carries the toron log of the four-dimensional SU(2) Yang–Mills integral), so `twLoss ≤ loss` is decided only where `β ≲ n²`, the chain's region; there, at one loop, it is the step's `¼` against the running's `0.2575` plus, at the first step, the two actions' one-loop constants. Open.
  - JOIN (join 562, `RH.CentreFabric.zb_zero_eq_gaugeSum`, `heat_fails_fabric`): the centre counterexample of join 554 is the tree's fabric `RH.FabricDuality.gaugeSum` on the cube, the twist is `RH.CubeGlue.wrap`, and its area bound is the face code's second distance (`twisted_flux_area`); the heat inequality fails for `gaugeSum` on every cube of side `≥ 2` at large `β`.
  - JOIN (join 563, `RH.CentreStitch.twisted_area`, `gaugeSum_eq_cubeSum`): ym_gap's `ℤ/2` chain of 2026-11-19 is in the build; the second distance holds in all six twist classes (`Z2Peierls.piece_card_ge`), and the relabelling of cubes as dual links (`Z2Count.sum_d2T_eq_sum_d1`) writes `gaugeSum` as a sum over cube fields.
- 2026-12-30, PROVED (join 584, `RH.GravityLaw.FreeString.continuumCore`, `circleExistence`; `Vendor/Whole/Dec30/FreeString/`): `ContinuumCore T` and `CircleExistence T` for every `T`, no hypothesis. CORRECTION to what this page
  said before: the refusals of 28 December are about slopes at most `C/g_n` and did not bear on the statement, which allows steeper insertions. NEG on the reading: the limit is one massless free field, there is no mass gap
  (`no_mass_gap`), and `Interacting` holds only because its zero mode is not compact; the clause list does not ask that the curvature or the walls of the table survive.
