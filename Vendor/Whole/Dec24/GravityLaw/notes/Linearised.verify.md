# Linearised: check

Build: `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Linearised` completes (2929 jobs). `Axioms/Linearised.lean` prints 42 theorems,
each on `[propext, Classical.choice, Quot.sound]`. No forbidden construct in the module's files.

Scratch: `compute/sage/gravity_law/Linearised/verify/Check.lean` (compiles) and `check.py` with `check.out`. These are quick tests, not receipts.

| target | theorem | verdict |
|---|---|---|
| 1 first-order Ricci | `first_order_ricci` (Linearised.lean:30) | ok; derivative of `Defs.ricci`; agrees with exact rational jets of the `Defs` formulas |
| 2 gauge invariance | `linRicci_symGrad`, `hasDerivAt_ricci_symGrad` (Gauge.lean:77, 108) | ok; the C4 Minkowski form follows (Check.lean) |
| 3a null or gauge | `planeWave_null_or_gauge` (PlaneWave.lean:261) | ok; `A` symmetric; both sides read from the fields |
| 3b dimension 2 | `finrank_graviton` (Spin.lean:28) | ok for `k` null, nonzero; numerically 6 - 4 = 2 for both signs of `k_0`; spaces tied to the fields by `mem_polarisations_iff_ricci`, `mem_gaugeTensors_iff` |
| 4 helicity | `graviton_eigenvalues`, `spin_two` (Spin.lean:66, Linearised.lean:57) | ok; numerically arguments +-2 alpha; action tied to `pullback` by `pullback_planeWave` |
| 5a Poisson | `hasDerivAt_ricci_tt`, `einstein_dust_iff_poisson` (Newton.lean:175, 247) | ok; the `tt` equation alone is also equivalent to Poisson (Check.lean) |
| 5b slow geodesics | `newton_acceleration` (Newton.lean:372) | ok; hypotheses met by `exists_newton_family` (Check.lean); the derivative is in the curve parameter |
| 6a squares | `graviton_eq_photon_squared` (Spin.lean:165) | ok; iff on classes modulo gauge, `s = 1, -1` |
| 6b join to `RH.DoubleCopy` | `gravity_eq_trace`, `gravity_vacuum_eq_trace`, `doubled_rapidity_eq_trace` (Spin.lean:290, 303, 314) | ok; an identity of rotation traces, with `gravity` and `rapidity` from the tree |

## Docstrings and limits

- PlaneWave.lean:133: says the amplitude is `½ symbol k A`; the statement has `−½`.
- Gauge.lean:7 and :94: "first-order Riemann tensor"; no theorem says that the expression is the derivative of `riemann`.
- Polarisation.lean:149, PlaneWave.lean:260: "coordinate change"; the statement is `h = symGrad ξ`. It is tied to `lieMetric`
  (Gauge.lean:32), not to the derivative of `pullback` along a family of coordinate changes.
- Linearised.lean:54 and Polarisation.lean:16: "massless"; in `spin_two` null `k` is a hypothesis. The massless part is
  `planeWave_null_or_gauge`.
- Linearised.lean:17: "names the quantum"; nothing is quantised in the module.
- Spin.lean:152, 156: the label `s` is the physical helicity for `k_0 < 0`. For `k_0 > 0` the positive-frequency amplitude is
  the conjugate, so it is `−s`. The theorems cover both signs.
- Newton.lean:385: `newton_of_isGeodesic` assumes a family of full geodesics; its existence is not proved. Target 5b does not
  rest on it.
- `Vendor.lean` does not import the module.
