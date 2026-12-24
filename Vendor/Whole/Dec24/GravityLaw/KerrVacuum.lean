import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.KretschmannChart

/-!
# Kerr solves Einstein's vacuum equations

* `kerrAnsatz a h`: the rotating metric with a free radial function in the chart `(t, r, cos θ, φ)`; its inverse, determinant,
  Christoffel symbols, Riemann and Ricci tensors and scalar curvature, from the metric (`KerrVacuum/Curvature.lean`,
  `KerrVacuum/Vacuum.lean`).
* `kerrAnsatz_isVacuum_iff`: vacuum exactly when `h(r) = C r`.
* `kerr_isVacuum`, `kerr_exterior`; `kerrBL_isVacuum`, `kerrBL_exterior`: Kerr in both charts, Lorentzian in the exterior.
* `schwarzschild_isVacuum`: the case `a = 0`.
* `kretschmann_kerr`, `kretschmann_kerrBL`, `kretschmann_schwarzschild`: the invariant `R_{abcd} R^{abcd}`.

On the proof path: the record's hole `RH.QueensKerr.kerr` is a solution of Einstein's equations.
-/
