# Identities: verification

Files read in full: `Identities.lean`, `Identities/{Riemann, Bianchi, Wave, LowDim}.lean`, `Axioms/Identities.lean`,
`notes/Identities.md`, `Defs.lean`, `Covariance/Calculus.lean`; of `Covariance/{Curvature, Fields}.lean` and
`Calculus/Curvature.lean`, the definitions the module uses. Paths are relative to `Vendor/Whole/Dec24/GravityLaw/`.

- `scripts/lean_queue.sh` on the module: `Build completed successfully (2499 jobs)`. On `Axioms/Identities.lean`: exit 0, 32 theorems,
  each `[propext, Classical.choice, Quot.sound]`.
- Forbidden constructs: none (`sorry, axiom, native_decide, unsafe, implemented_by, #eval, admit, extern, partial, opaque`).

| Target | Lean | Verdict |
|---|---|---|
| 1 symmetries, first Bianchi, Ricci symmetric | `symmetries_near` Identities.lean:32; Riemann.lean:46, 130, 146, 164, 189 | ok |
| 2 divergence form | `waveOp_divergence` Wave.lean:155 (`f` is `C²` at the point) | ok |
| 3 second Bianchi | `riemann_bianchi_second` Bianchi.lean:107 | ok |
| 3 divergence of the Einstein tensor | `covDiv_einstein` Bianchi.lean:373 | ok |
| 3 source conserved | `source_conserved` Bianchi.lean:393 (`κ ≠ 0`; without it the claim is false) | ok |
| 4 `∇g = 0` | `covDeriv_metric` Riemann.lean:71 | ok |
| 4 Levi-Civita | `levi_civita` Riemann.lean:81, an equivalence | ok |
| 5 dimension 3 | `riemann_three` LowDim.lean:85, `riemann_three_determined` LowDim.lean:100 | ok |
| 5 dimension 2 | `riemann_two_dim` LowDim.lean:123 | ok |
| 5 Schur | `schur` LowDim.lean:166 (metric `C³`) | ok |
| 5 zero source | `einsteinEquation_zero_iff` LowDim.lean:195, an equivalence | ok |

Hypotheses: `IsMetricOn` (Covariance/Curvature.lean:27) is `C²`, symmetric, nonzero determinant; with the `C³` condition it is
inhabited in Lean by `minkowski_isMetricOn` (LowDim.lean:223), and numerically by the curved metrics below. No named Prop,
no hypothesis that restates a conclusion. The curvature is that of `Defs.lean` throughout.

Exact test (`compute/sage/gravity_law/Identities/verify/check.sage`, `check.out`): random polynomial metrics over ℚ at a point, dimensions 2, 3
(Riemannian and Lorentzian, two seeds each) and 4 (Lorentzian, one). The symmetries, both Bianchi identities, `div G = 0`,
`∂R = 2 div Ric`, `∇g = 0`, the wave form and the dimension 2 and 3 formulas hold; `div Ric ≠ 0` in each sample, so the
divergence test is not trivial. The unit sphere in dimensions 3 and 4 has `Ric = (n − 1) g`, the sign of the `c = 2Λ/(n − 2)` formula.
Schur and the zero-source equivalence were checked by reading, not by a test of their own.

Docstrings that say more than the Lean:

- Wave.lean:13: the wave operator "is symmetric for the measure `√|det g| dx`, which is how the billiard's Laplacian and the
  waves on a hole are paired"; no theorem of the module states it (notes/Identities.md says it is not written).
- Identities.lean:17: the identities "hold for every metric of this folder, the holes, the Kasner epochs and the billiard's
  table among them"; the module instantiates Minkowski space only.
