# LIVE PROOF

> **Rewritten 2026-12-24** (Tom: "can we fix live_proof to be more current please and retire the older stuff", "get rid of
> the cruft"). §1 is where things stand. §2 is the register: the negatives, tests and corrections that no later theorem,
> receipt or notes file has replaced or refuted, by date. The detailed map is `dag/STATE.md`; the dag read as physics and as
> mathematics is `dag/plans/2026-12-23_physics_maths_diagnostic.md`; every receipt with its verdict is `compute/INDEX.md`.
>
> Taken out, about nine tenths of the file:
> - the map inherited from `new-physics/brandt_bridge` (2026-10-22) and the snapshots, slice and checklists of 2026-10-24 to
>   10-31 (old §0–§7), which are word for word in `intake/raw/brandt_bridge/LIVE_PROOF.md` (§0–§7.11) and
>   `intake/raw/thesis_rh/BRIDGE_RECORD_2026-10-21_to_25.md` (§7.12–7.14);
> - the register entries that a receipt's `RESULTS.md` or a folder's `NOTES.md` carries whole;
> - the routes, plans, gap queues and doors to RH that the proof of RH made moot, and statuses that later work changed;
> - a receipt (`2026-11-03_jitterbug_heegner/RESULTS.md`) pasted in whole.
>
> The file as it was is `git show 71320df8a:LIVE_PROOF.md`. Section and line references to LIVE_PROOF in older files
> (plans, receipts, Sage, notes) are to that version.

## 1. Where it stands (2026-12-24)

### 1.1 Proved in Lean (standard axioms)

- **RH and GRH.** `lake build FinalCheck` prints `[propext, Classical.choice, Quot.sound]` for both roots.
  - `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) is `RH.Stitch.riemannHypothesis_of_widen_core`. The step at
    `n = 2` comes from level 3 (`RH.LevelThree.KernelBlock.pfLevel_three_kernel`). The step at every `n ≥ 3` was closed on
    2026-12-13 from OpenAI's ERH as ported (`RH.OpenAIERH.riemannHypothesis`, `Ports/OpenaiErh`).
  - `RH.generalized_riemann_hypothesis`, GRH for Dirichlet `L` right of ½, closed 2026-12-14: grh-compact's `New.grh`
    (`Ports/GrhCompact`).
- **Alpöge's proofs on the tree's statements** (project-zeros, `Ports/AlpogeZeros`; his Lean proof was certified by the Lean
  FRO and Mathlib Initiative on 2026-11-21).
  - ERH, the statement equal by `rfl` (`RH.AlpogePortErh.erh`). Through it come OpenAI's `CriticalLine`, `noZeroRightOfOne`,
    the Hecke and Artin strips, `DirichletCriticalLine`, the GRH root's statement, `RiemannHypothesis` and the comparator's
    ERH for every number field.
  - Artin holomorphy and Dedekind's conjecture (`RH.AlpogePortTargets`: `artinHolomorphy`, `dedekindConjecture`;
    `zero_of_zero_base`, each zero of the base field's continuation is one of the extension's).
  - The two proofs on one shtuka (`RH.ProofStitch.shtuka_picture_proved`): `CriticalLine` from OpenAI, the GRH root from
    Alpöge.
- **The stitch review** (2026-12-24, waves 1–3 and two last units, about 1,600 theorems):
  - Weil positivity at every level for `ζ`, `ℚ(i)`, `ℚ(√−3)` and `ℚ(√5)`, and `GoldenRH` (`RH.FieldWeilLevels`, `pfLevelK`,
    `goldenRH_levels`);
  - every Jensen polynomial of `Ξ` is hyperbolic (`RH.JensenHyperbolic`);
  - the record's RH-equivalent open inputs are read off the roots (`RH.TieOutFill`: the Hodge, lattice-rung, line-count
    and Gross–Keating doors' hypotheses among them);
  - `windowRealisation_tower` is stated as its negation and proved (`RH.RealisationNoGo.windowRealisation_tower_false`);
  - what a uniform transfer gap gives (clustering, reflection positivity, torus clustering from one box;
    `RH.TransferCluster`).
- **Yang–Mills, the existence half.** OpenAI's submission of 2026-10-28 (`intake/raw/yangmills_ym/`). The tree's 4D lattice is
  OpenAI's Wilson law at `SU(n+1)`, and its transfer kernel is their slice heat kernel (`RH.OpenaiLawBridge`). Where the 4D
  mass gap stands: `dag/YM_MAP.md` §8.
- **BSD, the rank statement.** `weakBSD` is proved in OpenAI's Lean. Its port stopped at 6,049 of 14,688 modules, so in this
  tree it is a hypothesis of `RH.BsdRank`. Mordell–Weil is Stoll's (`RH.MordellWeil`).
- **The inversion path** (`RH.InversionPath`, joins J1–J6 and `ArithJoin`). One inversion `r ↦ a²/r` carries:
  - the code chain's hole to the Kerr module's;
  - Turok's turning points to a hole's horizons;
  - the sheet swap over `𝔽_{167²}` to one edge of `brandt167`;
  - the Golay twist to point counts within Hasse's bound.
  The Frey curve of `A + B = C` is the sheet-swap quotient at modulus `−B/A` (`frey_is_sheet_quotient`). abc (Alpöge's height
  is fixed by `x ↦ 1/x`), Beal and Schanuel (a Frey curve's Frobenius angles are independent with `π`, under OpenAI's
  logarithm statement) are on it.
- **Shtukas, Ogg, Deuring** (`RH.OggShtuka`).
  - The shtuka's operator at its own prime is the identity exactly when the flip is trivial. With the Čerednik–Drinfeld data,
    Frobenius is an involution of the supersingular places.
  - Deuring both ways from the Fermat tree's statements, at every prime: `deuringEnd_every_prime` and
    `deuringFrobenius_every_prime`, through Pizer's algebra.
  - Deuring's reduction criterion is an iff for `j = 8000, 287496, 54000` (`deuring_criterion_8000`, `…_287496`,
    `…_54000`). Supersingularity at the inert primes is proved for `j = 1728, 0, −3375, 16581375`.
  - `RH.ClosedPolynomial.hasse_8000` is proved.
  - 14 of the Fermat tree's 24 inputs to the quaternion–modular bridge are theorems (`RH.FltInputs`). Ramanujan at every prime
    level holds on its FLT inputs (`RH.FLTRamanujan.Levels.ramanujan_every_level`).
- **Hartnoll's arithmetic.**
  - BKL's four other CM epochs are points of Hartnoll–Yang's level-`p` model at their inert primes (`cmEpoch_end`,
    `cm28Epoch_end`).
  - The Schwarzschild epoch and the flux corner are the algebras `(−1, −p)` and `(−3, −p)`
    (`schwarzschild_quaternion_algClosed`, `flux_quaternion_algClosed`).
  - Notes: `intake/raw/plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md`.
- **Gravity.** Einstein's equations in coordinates in any dimension, on OpenAI's `OAI.SmoothLocal.Geometry`
  (`RH.GravityLaw`, `Vendor/Whole/Dec24/GravityLaw/Defs.lean`). The agents' modules on it (Kerr, Friedmann, Bianchi, Kasner,
  Bogoliubov, …) are committed as they stand and are checked when that run ends. What a theorem of quantum gravity needs, read
  off the Lean: `intake/raw/plans_2026-12-24/quantum_gravity_needs/NEEDS.md`.

### 1.2 Standing facts that bound the work

- **Three thesis axioms prove `False`:** `deligne_bound`, `gramPoint_exists_unique` and `lee_yang_circle_theorem`
  (`intake/raw/thesis_lean_framework/rh_proof/lean/RHProof/`, and the copy in `intake/raw/openai_bridge/lean/OAI/Thesis/`).
  Every theorem that uses them is vacuous.
- **Vacuous doors.** `RH.Euler.not_eulerProduct_converges` makes the doors that assume the Euler product converges on the
  strip vacuous (`zeta_ne_zero_of_eulerProduct_converges`, `goldenRH_of_eulerProduct_converges`,
  `zeta_ne_zero_of_goldenEulerProduct`). `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram` assumes its conclusion.
- **Stale walls.** `Ceiling`, `TeethFit`, `TeethContour` and `FieldWall` (`intake/raw/openai_bridge/lean/OAI/Bridge/`)
  still carry the long-row penalty that was retracted on 2026-10-21; their walls are under-estimates.
- **Caveats on Lean statements.**
  - `TowerProbe.visible_zero_le`'s `0 ≤ β` fails for the far-left zeros.
  - `Qlevel` is centred at `Re s = 1`.
  - `RH.CMStrip.norm_F_sub_L_le` decays at one eighth of the true exponent.
- **No limit of local objects reaches `ξ`.** The Hecke stage products (`RH.ConnectLeeYang.stages_not_tendsto_xi`) and
  coupled prime ferromagnets (`coupled_primon_stages_not_tendsto_xi`, 2026-11-10) never converge to it.
- **Brandt levels.**
  - Distinct prime levels are not a Hecke-compatible tower. With `T₂` alone, the joins are `17 → 113`, `19 → 37`, `23 → 67`,
    `23 → 199` and `31 → 211` (2026-11-07).
  - The tower that works is `167·N`, through degeneracy maps.
- **No Gram of level vectors reproduces the Weil form**, quadratic in the window (2026-10-24 recipe) or linear
  (2026-11-14).
- **The CM(−108) row, measured and not in Lean.**
  - Deuring's window: `S(n) = 6a_η(n)` for `n < p/|D|` (`CMWindow.LevelOf.cm_window` is an input field).
  - The Poisson dual is Fricke.
  - The η level's effective conductor is 108.
  - `D(n) = Σ w_f ε_f λ_f(n)`, with Gross–Waldspurger weights `w_f = (2π√108/p) L(f⊗ρ_η, 1)/L(Sym²f, 2)`.
  - The dual remainder at 5003 is indefinite because of the far-left zeros (`2026-10-25_dual_remainder`), and OpenAI's probe
    lifted to the Brandt rows gives `θ = 1` (`brandt_lp`).

### 1.3 Open

- **The split direction of Deuring for `D = −7`** (`j = −3375`, `16581375`): the other half of `RH.ClosedPolynomial.hasse_3375`
  (`sorry`), and so of `ssRootsTwo_eq_coins`. It needs a rational endomorphism `ω` with `ω² − ω + 2 = 0`, or `α₇ ∘ α₇ = [−7]`
  (`Vendor/Whole/Dec23/DeuringBridge/CMSplit.lean`; notes `intake/raw/plans_2026-12-23/deuring_bridge/NOTES.md`).
- **The ten open Fermat-tree inputs** (`intake/raw/plans_2026-12-23/flt_inputs/MISSING.md`):
  - Deuring and the Čerednik–Drinfeld matching;
  - the width balance (two);
  - Eichler–Shimura (reduced to `SpecialFibreData`);
  - the toric part;
  - Weil for `X_H` mod `ℓ`;
  - the reductions mod `ℓ` (three).
  With them, every statement that now says "under the family's Ramanujan bound" becomes unconditional.
- **Rank 16.** `DeligneDelta` (or the 5040 mend), `DeligneBound`, `LehmerTau`, `CountCL` and `WardBalanced16` are hypotheses
  where they are used (`Def_U64_Rank16Defs.lean`, `Rank16MassGap.lean`, `Def_U64_Rank16Count.lean`, `DeltaAngles.lean`).
  `ShellInertia` is proved (`RH.ShellInertia`). Still open:
  - an extension unramified at the shells 2, 3, 5, 7;
  - Gross–Koblitz in Lean (no `p`-adic `Γ` in Mathlib).
- **The rest of the diagnostic's push list** (`dag/plans/2026-12-23_physics_maths_diagnostic.md` §3):
  - Mayer's determinant `det(1 − L_s²) = Z(s)`, which needs Fredholm determinants;
  - `SymTrivial` at each `k` (`k = 2` needs Gelbart–Jacquet);
  - Kerr from its wave equation (the vacuum equations for `RH.QueensKerr.kerr`);
  - `SmallBox` and `ClassDefect` in 4D;
  - the rest of the `WeakBSD` port.
- **Other open nodes and joins.**
  - `Ogg` and `OggCurves`.
  - `XiIsLeeYangLimit`.
  - Connes–Consani N1 and N2 (`sonin_trace_identity`, `eps_form_bound`).
  - `OAI.Bridge.JacobiTower.jacobi_throat`.
  - The tower form `KappaOne` (it needs OpenAI's `regularizedL η₀`).
  - FLT's `ClassSetHeckeLaws` (definitions only on disk).
  - `L(η)` zero-free right of ½ from ERH through `ζ_H = ζ_K · L(η)²` (`H = ℚ(ω, ∛2)`): not stated in Lean, and the tie-out lists
    `RH.CMStrip.strip_zeroFree_iff` as "neither side known".
- **Quantum gravity.** No declaration in the repository states what a quantum theory of gravity is (`NEEDS.md`).

## 2. Register (by date)

The rule: a negative, a test or a correction goes in here the day it happens, with its receipt or Lean name; an entry comes
out when a later theorem, receipt or notes file overtakes it. Tags: **NEG** refuted or false as stated; **TEST** a numerical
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
  - `j = −3375`'s criterion is `sorry` for all primes. Its inert half is `RH.OggShtuka.hasse_f3375`; the split half is §1.3's
    first item.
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
