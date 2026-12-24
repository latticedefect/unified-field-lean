# BianchiNine: verification

All paths below are under `Vendor/Whole/Dec24/GravityLaw/`. Read in full: `BianchiNine.lean`, the 14 files of `BianchiNine/`, `Axioms/BianchiNine.lean`, `notes/BianchiNine.md`, `Defs.lean`.

## Compile, axioms, scan

- `check.sh Vendor.Whole.Dec24.GravityLaw.BianchiNine`: `Build completed successfully (10961 jobs).`, exit 0.
- `check.sh …/Axioms/BianchiNine.lean`: exit 0; 48 lines, all `[propext, Classical.choice, Quot.sound]`. Output of both: `scratch/BianchiNine/verify/check.out`.
- `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `partial def`: no hit in the module's files.

## Targets

| target | Lean | verdict |
|---|---|---|
| 1 metric and equations | `bianchiNine_gauge_isVacuum_iff` (`Vacuum.lean:242`) | ok |
| 2 table | `table_of_bianchiNine` (`BianchiNine.lean:48`) | ok |
| 3 approach of one solution | `approach` (`BianchiNine.lean:122`) | weakened |
| 3 the bounce is BianchiTwo's | `bounce_is_bianchiTwo` (`HalfPlane.lean:481`) | ok |
| 3 non-vacuity (the fill agent's 3c) | `every_start` (`BianchiNine.lean:142`) | ok as stated; it is about sequences of solutions |
| 3 one solution has a limit inside the cone (the fill agent's 3d) | none | missing |

**1.** The Ricci tensor is `RH.GravityLaw.ricci` of `bianchiNine`; the hypotheses are `I` open and `b` of class C². The chart is `sin θ ≠ 0` and is not empty (`mem_eulerSlab`).
The forms are tied to SU(2) by `euler_mem`, `euler_maurerCartan`, `euler_left`. The potential is the target's. `check.py`: `wallForce = −½ G⁻¹∇V` holds to the printed digits at a random point.
Solutions exist (`exists_vacuum`), so the equivalence is not between two false statements.

**2.** The joins are to `RH.Vesica.β₁ β₂ β₃` (`betaVec`), `wall3 0`, `W`, `tile`, `isFundamentalDomain_tile`. `check.py`: `β(wallRefl i z) = reflect3 (curvWall i) β(z)` to 1e-15 for i = 0, 1, 2.
The uniqueness is off the lines `βᵢ = βⱼ`; on them no statement is made (null set).

**3.** What `approach` gives for one solution: subsequential limits of rescaled solutions. Less than the target in these respects:

- The half-plane part (geodesics, reflections, convergence of the points) is under `dewitt (fun i => B i 0) < 0`, a condition on the limit (`BianchiNine.lean:128`). No theorem gives one solution and one sequence `T n → −∞` for which it holds.
- Without that condition the conclusion is `IsBilliard B` and `∑ B(0) = 1`. `IsBilliard` (`Limit.lean:34`) is weak on the cone and for paths at rest. Proved in `scratch/BianchiNine/verify/Probe.lean` (exit 0, standard axioms):
  - `corner_any`: `(0, 0, f)` is an `IsBilliard` for **every** Lipschitz `f ≥ 0`;
  - `still`: every constant path with all `Bᵢ > 0` is an `IsBilliard`.
- `check.py` integrates two solutions into the past to t = −6000 (output `check_py.out`):
  - two equal scale factors: rescaled point `(0.00006, 0.00006, 0.99988)`, `dewitt` −0.00024 and still going to 0. The limit is at the corner, where the half-plane part does not apply and `corner_any` shows the rest says nothing about the motion;
  - three different scale factors: `dewitt` between −0.58 and −0.08 at the seven times printed. That is consistent with the missing statement and does not prove it.
- The point that converges is that of `−b + ½ log ∑b'` (`rescale`, `Approach.lean:161`), not that of `−b`.
- `0 < ∑ b'(t₁)` at one time is assumed (`BianchiNine.lean:123`); the other case is not treated and not excluded.
- The limit is in the ideal triangle `bigTable`. No theorem folds it into `RH.BilliardBound.tile` as a billiard of the record's table.
- Ringström's theorem is not stated.

The fill agent's report and `notes/BianchiNine.md` disclose all of these except the two probes and the missing fold into the tile.

`every_start`: `b` depends on `n`, and only `T n < 0` is stated, not `T n → −∞`. It shows that `PlaneBilliard` is inhabited by limits of vacuum metrics; it does not show that the condition in `approach` is ever met.

## Docstrings that say more than the Lean

- `BianchiNine.lean:19`: "the start of such a limit" refers to limits of one solution along times to the singularity; `every_start` has another metric for each `n` and no `T n → −∞`.
- `BianchiNine.lean:21`: "the record's billiard … is the limit of Einstein's equations at a singularity": the limit is subsequential, conditional on `dewitt (B 0) < 0`, and in `bigTable`, not in the tile.
- `BianchiNine.lean:113`, `Approach.lean:16`: "follows the billiard": subsequential limits of rescaled solutions.
- `BianchiNine/Realise.lean:11`: "the billiards inside the cone … all occur as limits": the theorem gives one billiard for each start with all `B₀ᵢ > 0`; that the start determines the billiard is not proved.
- `BianchiNine/Existence.lean:410`: "Every initial datum is a vacuum spacetime": the text omits the hypotheses `dewitt v₀ + wallPot b₀ = 0` and `0 < ∑ v₀` (lines 412). `Existence.lean:14` "through every initial datum" likewise.
- `BianchiNine/Walls.lean:388`: "the record's table is the configuration space of Bianchi IX modulo relabelling": the statement is about points of `bigTable` off the symmetry lines; `b` and the metric do not occur in it.
