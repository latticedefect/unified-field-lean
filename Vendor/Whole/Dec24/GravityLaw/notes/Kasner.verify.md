# Kasner: verification

Paths are under `Vendor/Whole/Dec24/GravityLaw/`. Statements were read against `Defs.lean`; docstrings and the fill report were not relied on.

## Compile, axioms, forbidden constructs
- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Kasner`: `Build completed successfully (10932 jobs).`, exit 0.
- `scripts/lean_queue.sh Axioms/Kasner.lean`: exit 0, 32 theorems, each `[propext, Classical.choice, Quot.sound]`.
- No sorry, axiom, native_decide, unsafe, implemented_by, #eval or admit in the module (the only matches are `#print axioms`).
- No theorem takes a named Prop as a hypothesis.

## Targets
| target | verdict | Lean |
|---|---|---|
| 1 metric, Lorentzian, Ricci | ok | `Kasner/Epochs.lean:35,59,85,94,111` |
| 2 `kasner_isVacuum_iff` | ok | `Kasner/Epochs.lean:122` |
| 3a `kasner u` is vacuum | ok | `Kasner/Epochs.lean:154` (all real `u`) |
| 3b converse | ok, corrected | `Kasner/Epochs.lean:263,282,297,305,312` |
| 4 Bianchi I | ok | `Kasner/Bianchi.lean:190,207,226,263` |
| 5 Einstein-Hilbert density | ok | `Kasner/Bianchi.lean:319,348` |
| 6a `dewitt (β₁, β₂, β₃) = -2 s²` | ok | `Kasner.lean:42` |
| 6b `pairD 3` is the inverse form | ok | `Kasner.lean:52` |

3b: the target as written is false. `(0,0,1)` is ordered, nonzero and vacuum, and `kasner u` has middle exponent `(1+u)/(1+u+u²)`, zero
only at `u = -1`, where the first exponent is 1. The Lean adds that one triple as an alternative, proves it is needed (`end_not_epoch`) and
gives existence and uniqueness of `u ≥ 1` otherwise. Nothing else is lost.

6b is over rational `a b`, because `pairD` is defined on `Fin d → ℚ`.

## Not empty, not by definition
- `ricci`, `scalarCurvature`, `IsVacuum`, `IsLorentzianAt` are those of `Defs.lean`; the closed formulas are theorems.
- `future` is nonempty. `compute/sage/gravity_law/Kasner/verify/Check.lean` (exit 0) restates target 2 with metric and domain written out, gives the
  non-static vacuum solution `b = t (2,2,-1)`, and shows `p = (1,1,1)` is not vacuum.
- Hypotheses are `C²`, `N ≠ 0` (or `N > 0`), `I` open (and preconnected for the straight lines), `y ≠ 0`.

## Numbers
`compute/sage/gravity_law/Kasner/verify/num.py` (output `num.out`, 0 mismatches) recomputes Ricci and scalar curvature from the index conventions of `Defs.lean`:
two Bianchi I data sets, one with `N < 0`, at two times each; Kasner with `p = (1/3, -2/5, 7/4)`; vacuum at `u = -3/2, 0, 1/3, 1, 7/2` and at
`(0,0,1)`; the gauge with null and non-null `v`; `dewitt(β)`; `pairD`. The sign and constant `+1` in target 5 agree.

## Docstrings that claim more than the Lean
- `Kasner/Epochs.lean:17-18`: "the range of the parameter on which its epoch map acts" is derived. The Lean derives the range `u ≥ 1` of
  ordered exponents. `bkl` does not keep it: `bkl 2 = 1`, `bkl 1 = 0` (`Check.lean`); `bkl_mem` (:305) needs `u > 1`.
- `Kasner/Epochs.lean:319`: "each epoch and the next". The Lean says both are ordered vacuum metrics; no solution passing from one to the
  other is stated.
- `Kasner/Bianchi.lean:18-19`: the DeWitt form "as its kinetic term" is derived "from the field equations". It comes from the density
  identity (:348); no variational statement links that density to the vacuum equations here.
