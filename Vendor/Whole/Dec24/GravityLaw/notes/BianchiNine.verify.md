# BianchiNine: verification (second pass)

Paths are under `Vendor/Whole/Dec24/GravityLaw/`. Read: `Defs.lean`, `BianchiNine.lean`, the 20 files of `BianchiNine/`, `Axioms/BianchiNine.lean`, `notes/BianchiNine.md`.

## Compile, axioms, scan

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.BianchiNine`: `Build completed successfully (10967 jobs).`, exit 0.
- `scripts/lean_queue.sh …/Axioms/BianchiNine.lean`: exit 0; 77 `#print axioms`, 77 lines `[propext, Classical.choice, Quot.sound]`, no other.
- `sorry, axiom, native_decide, unsafe, implemented_by, #eval, admit, extern, partial def`: no hit.

## Targets

| target | Lean | verdict |
|---|---|---|
| 1 | `bianchiNine_gauge_isVacuum_iff` (`BianchiNine/Vacuum.lean`) | ok |
| 2 | `table_of_bianchiNine` (`BianchiNine.lean:52`), `configuration_space` (`:69`) | ok |
| 3 | `approach` (`:188`), `approach_inside_iff` (`:243`), `approach_equal` (`:271`), `attractor` (`:284`), `bounce_is_bianchiTwo` | ok, with the gap below |

**1.** `ricci` is that of `Defs.lean`; hypotheses: `I` open, `b` of class C². The chart is not empty (`mem_eulerSlab`), solutions exist (`exists_vacuum`). Potential and constraint are the target's.

**2.** The joins to `RH.Vesica.β₁ β₂ β₃`, `wall3 0`, `W`, `tile`, `isFundamentalDomain_tile` are stated. `configuration_space` is a quotient by a common positive factor as well as by relabelling,
which is right for the half-plane.

**3.** Hypotheses of `approach`: C², vacuum, `0 < ∑ b'(t₁)`. The last is a range condition: `singular_iff_expanding` proves it equivalent to zero volume at `t → −∞`. It is not the open Prop
`Recollapse`, which only `singular_of_recollapse` uses. `exists_unequal` gives a solution that meets the hypotheses of `approach_inside_iff` and `attractor`. The two objections of the first pass to
`IsBilliard` (paths at rest, any motion at a corner) do not apply to `ConeBilliard` (`∑ X = l`, `slope`, `corner`).

The gap. The target has no fixed form ("the strongest form you can reach"), and Ringström's statement, which it names, is proved; so the verdict is ok. What the Lean does not say:
along a sequence `ℓ n` for which the direction of `−b` tends to a corner, the limit is `X = l eₖ` and neither `free` nor `bounce` of `ConeBilliard` applies. The walls met during such excursions are
covered by `attractor` only through `nᵢnⱼ → 0`; no theorem says that the velocity is reflected there. The ideal billiard makes such excursions of any depth (last lines of `follow.out`).

## Numerical test

`compute/sage/gravity_law/BianchiNine/verify/follow.py`, output `follow.out`: three solutions in volume time, against the `ConeBilliard` from the same point and velocity on `l ∈ [1, 4]`. The largest difference falls from up
to 0.41 at `L ≤ 256` to 0.0004–0.026 at `L = 1024, 2048`; `sup nᵢnⱼ` goes from 1e-6 to below 1e-200. The constraint is imposed after each step of 2 in the volume time; without that the integration broke down.
Ideal billiards, 20000 bounces each from four directions: least `−dewitt` at `∑ X = 1` between 6e-8 and 4e-6. Nothing contradicts the statements.

## Defects

See the list returned by the checker; with file and line:

- `BianchiNine.lean:188`: the cusp gap above.
- `BianchiNine/Cone.lean:43`: `bounce` allows `v i = 0` (a path along the wall), `bounce_is_bianchiTwo` needs `v i < 0`; the join to `BianchiTwo` is a separate theorem, not a clause of `approach`.
- `BianchiNine.lean:338`: `Recollapse` is not proved.
- `BianchiNine.lean:69`: item 4 says that relabelling keeps vacuum metrics vacuum, not that the relabelled metric is isometric to the first.

Docstrings that say more than the Lean:

- `BianchiNine.lean:21`: leaves out the hypothesis that the volume grows at one time.
- `BianchiNine.lean:175`: "approaches the billiard": limits of subsequences, as its own list then says.
- `BianchiNine.lean:283`: that the solutions of `nᵢnⱼ = 0` are types I and II is not in the statement.
- `BianchiNine/Equal.lean:12`: "the configuration space of vacuum Bianchi IX modulo relabelling": it is the directions `−b ≥ 0` inside the cone, up to a common factor.
- `BianchiNine/Approach.lean:11`: names `flow_rescaled`, `rescale_lower`; the theorems are `Flow.rescaled`, `Flow.rescale_lower`.
