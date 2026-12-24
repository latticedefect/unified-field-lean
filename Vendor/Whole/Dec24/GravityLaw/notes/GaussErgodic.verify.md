# GaussErgodic: verification

Read: the 16 Lean files, `Defs.lean`, `notes/GaussErgodic.md`, and the tree definitions they use (`gaussMap`, `gaussMeasure`,
`mayer`, `bkl`, `table`, `TwoDim.halfPlane`).

**Compile.** `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.GaussErgodic`: "Build completed successfully (10943 jobs)", the module's
files replayed from an up-to-date build; linter warnings only. `Axioms/GaussErgodic.lean`: 31 theorems, each
`[propext, Classical.choice, Quot.sound]`. No sorry, axiom, native_decide, unsafe, implemented_by, #eval or admit.

| target | Lean | verdict |
|---|---|---|
| 1 ergodic | `gauss_ergodic` Mixing.lean:399; mass one is `gaussMeasure_univ` of the tree | ok |
| 2 mixing | `gauss_mixing` Mixing.lean:319, all real L2; `gauss_decay` :257, rate 5/6 for Lipschitz f and integrable g | ok |
| 3 Levy | `birkhoff_ae` Birkhoff.lean, `levy_orbit` Levy.lean:34, `levy_denominators` :140 (Mathlib's `GenContFract.of`) | ok |
| 4 eras | `era_frequency` Eras.lean:159, `era_law_rate` :199; `epochs` is defined by iterating `bkl` | ok |
| 5a return map | `returnMap_conj` Return.lean:414, `returnMap_conjugate` :532, `bklTwo_past` BklTwo.lean:349 | ok, for the wall x = 0 |
| 5b flow | `billiardFlow_law` FlowErgodic.lean:327, `billiardFlow_unique` :336, `billiardFlow_ergodic` :517 | ok |

**Not empty.** `liouville_univ` gives mass pi^2/3. `goodSec` is in bijection with `goodEp` (`secC_bijOn`, Return.lean:437), which is
conull in `epDom` (`ae_goodEp`). `IsBilliardPath` (Billiard.lean:262) is stated from `geo` and the mirror law without the fold, and
`geo` is proved to solve `IsGeodesic`. No theorem of the table takes a named open Prop.

**Numerics** (`compute/sage/gravity_law/GaussErgodic/verify/check.py`, `check.out`; quick test). A billiard integrated from the geodesic ODE (RK4,
walls by bisection, Euclidean mirror law), 48 returns to x = 0: `secC` agrees with `bklTwo` to relative error 1.3e-11. In all 48
there is at least one bounce at x = 1/2 or |z| = 1 between returns, so one step of `bkl` is not one bounce at any wall: the
change of section is needed. A 4000-digit orbit gives 2.3702 (2.3731) and 1.1850 (1.1866) for Levy, and .409, .175, .099
(.415, .170, .093) for k = 1, 2, 3. Area times 2 pi is 3.28987 = pi^2/3.

## Defects (none changes a verdict)

- Return.lean:532: the conjugacy is of maps on sets. That `secC` is measurable and carries the measure Liouville induces on the wall
  to `da db/(b - a)^2` is not stated, so ergodicity of `returnMap` for that measure is not stated either; `bklTwo_ergodic` is
  about the pairs only.
- Return.lean:27: the section is the wall x = 0, not the three walls the target names. The notes say so, and that the all-walls map
  is not conjugate to `bkl` is prose, not Lean.
- NatExt.lean:18: the docstring says every history of the billiard crosses `eraDom` and `eraTwo` is the return to it. The Lean has
  only `exists_eraDom` (some `GL(2, Z)` image of a generic state lies there) and `eraTwo_eq_iterate`.
- Liouville.lean:15: the header lists `smul_mp` and `gfl_mp`, which are in FlowErgodic.lean.
- GaussErgodic.lean:67: the docstring of `billiard_ergodic` does not say that the conjugacy is on the generic states `goodSec`.
