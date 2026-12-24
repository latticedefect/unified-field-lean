# Covariance: check of the statements

Read in full: `Defs.lean`, `Covariance.lean`, `Covariance/{Calculus,Curvature,Fields}.lean`, `Axioms/Covariance.lean`, `notes/Covariance.md`.

## Compile, axioms, forbidden constructs
- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Covariance`: `Build completed successfully (2241 jobs).`
- `scripts/lean_queue.sh …/Axioms/Covariance.lean`: exit 0; all 22 theorems print `[propext, Classical.choice, Quot.sound]`.
- sorry, axiom, native_decide, unsafe, implemented_by, #eval, admit: none.

## Hypotheses
`IsMetricOn` (Covariance/Curvature.lean:27: C², symmetric, det ≠ 0) and `IsLocalChange` (:33: open sets, C³, det J ≠ 0) are regularity
and range conditions; no field is a transformation law. `CoordChange` (Covariance.lean:28) is the target's C³ map with C³ inverse and
implies `IsLocalChange` (:66). They hold together on a nonempty domain: `shear_coordChange` (:301) with `isMetricOn_const` (:288).
The Lean examples are flat; the Sage test below uses a metric with nonzero Ricci tensor.

## Targets
| target | Lean | verdict |
|---|---|---|
| 1 Christoffel law | Covariance/Fields.lean:103, Covariance.lean:80 | ok |
| 2 Riemann, Ricci, scalar, Einstein | Covariance.lean:94, 114, 123, 141 | ok; index placement of ricci is the target's |
| 3 the equations | Covariance.lean:152, 162, 175; bundled on V :266 | ok |
| 4a waveOp, waveOpC | Covariance.lean:191, 197 | ok; f C² at φ p |
| 4b geodesics | Covariance.lean:203 | ok; γ C², values in U |
| 4c Killing | Covariance.lean:243 (iff), 221 | ok; ξ differentiable on U; push-forward is J(ψ q) ξ(ψ q) |
| 4d signature | Covariance.lean:258 | ok; iff |
| 4e quad | Covariance/Fields.lean:67 | ok; no hypothesis |

## Numerical test (quick test, not a receipt)
`compute/sage/gravity_law/Covariance/verify/check.sage`, output `check.out`. n = 3, one rational point, exact rationals, a nonlinear φ and a metric with
nonzero Ricci tensor; `Defs.lean`'s formulas transcribed. Both sides agree exactly for the Christoffel (all c,i,j), Riemann (all c,k,i,j),
Ricci, scalar, Einstein, real wave operator, geodesic residual and Lie derivative laws. Not tested numerically: waveOpC, signature, quad.

## Docstrings that say more than their statement
- Covariance.lean:300: "not linear"; `shear_coordChange` does not state it, and at s = 0 the shear is the identity.
- Covariance.lean:329-330: "its components are not constant for s ≠ 0"; not in `shear_minkowski_isVacuum` (it follows from `shear_minkowski_00`, :312).
- Covariance.lean:13-14 and Covariance/Fields.lean:11-12: speak of carrying a hole's result between charts; no hole's metric occurs in the
  module, and no Lean file under `Vendor/` outside it names `GravityLaw.Covariance`.

`Vendor.lean` has no import of the module (it has `Defs` and `OpenaiTwo`, lines 10966-10967).
