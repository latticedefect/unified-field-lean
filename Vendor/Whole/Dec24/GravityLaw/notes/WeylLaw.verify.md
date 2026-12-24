# WeylLaw: check of the statements

Verdict: pass. All files were read; paths are relative to `Vendor/Whole/Dec24/GravityLaw/`.

## Build

* `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.WeylLaw` and `….WeylLaw.OnTable`: exit 0, `Build completed successfully (10956 jobs)`; the module's files were replayed from the build cache, not recompiled.
* `scripts/lean_queue.sh Axioms/WeylLaw.lean`: exit 0; all 13 theorems print `[propext, Classical.choice, Quot.sound]`.
* `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`, `extern`, `partial def`: only the `#print axioms` lines of the axioms file.

## Targets

| Target | Lean | Verdict |
|---|---|---|
| 1. `N(T)` finite | `finite_waves` (`WeylLaw.lean:51`) | ok: every real `T`, any index type |
| 2. area `π/6` | `area_tile` (`WeylLaw/Area.lean:52`), `area_eq_lim_triArea` (`:87`) | ok: Mathlib's volume of `ℍ` on `RH.BilliardBound.tile` |
| 2. `N(T)/T² → 1/24` | `weyl_law` (`WeylLaw.lean:222`), `weyl_law_area` (`:231`) | ok |
| 3. two-sided bounds | `weyl_bounds` (`WeylLaw.lean:202`) | ok: `T²/48 ≤ N ≤ T²/16`, `T ≥ 1104³` |

* The hypotheses are a Hilbert basis `b` of `H`, `HeckeWave (ψ i) (s i) (lam i)`, and `b i = ψ i` almost everywhere on the tile. They can be met: `WaveBasis.exists_waveBasis` gives such a basis with no hypothesis, and `table_weyl_law` uses it.
* `waveCount` (`WeylLaw.lean:36`) is `Set.ncard`, which is 0 on an infinite set; `finite_waves` rules that case out.
* `Re s = ½` is not assumed; it is `HeckeWave.half`. The constant 1/24 comes out of the counts of modes, not out of a definition.

## Numbers (`compute/sage/gravity_law/WeylLaw/verify/check.py`, `check.out`; a quick test, not a receipt)

* Finite elements for `−y²Δ` with Dirichlet walls on the tile: `r = 9.5337, 12.173, 14.3586, 16.1382, 16.6443`, the known odd level-one values (typed in from memory) to about 1e-4.
* At `T = 1, 9, 10, 15, 20, 30, 40, 45`: `loCount ≤ N(T) ≤ upCount` for the best grid with `M ≤ 6`, both counts obey `le_loCount` and `upCount_le`, and the remainder bound holds. `N(45) = 57`, `T²/24 = 84.4`.
* The last block of the output cuts the sums at row `30M`, so its upper ratio falls below 1 at `T = 3e5`; that is the cut, not a counterexample.
* `23/1104 = 1/48`, so `T₀ = 1104³` is what the constant gives. The lower half of `weyl_remainder` is negative, so says nothing, until `T > 552³ ≈ 1.68·10⁸`.

## Docstrings that say more than, or other than, the Lean

* `WeylLaw.lean:20-23`: Einstein's equations, Wheeler–DeWitt waves and the phase-space volume over `(2π)²` are in no statement of the module.
* `WeylLaw/OnTable.lean:7-9`: the header gives `table_weyl_law` the claim "for every such basis, whatever its index set"; that theorem gives one basis indexed by `ℕ`, and `weyl_of_waveBasis` (`:23`) is the general one, for `ι : Type`.
* `WeylLaw/OnTable.lean:11`: "quantum states of Einstein's equations" is in no statement.
* `WeylLaw/Count.lean:8-9`: "within `5/M` and `2/M + M/(J + 1)`" is two-sided; `up_main` (`:250`) is only an upper bound and `lo_main` (`:299`) only a lower bound.
* `WeylLaw/Upper.lean:112`: `rho` is called the number of low modes; it is the threshold `Λ/(π²j²)` for `m² + n²`.

## Not in the module

* `Vendor.lean` imports none of the `WeylLaw` modules.
* `TwoDim/Area.lean` has the same area and the same limit for the metric's area (`metricArea_tile`, `triArea_tendsto_tile`); the notes do not name it and nothing joins the two.
