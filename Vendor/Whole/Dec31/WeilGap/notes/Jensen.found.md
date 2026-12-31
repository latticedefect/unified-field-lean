# Jensen.lean — found table (written before the Lean)

path:line | name | statement | how used
---|---|---|---
Mathlib/Analysis/Complex/JensenFormula.lean:391 | `AnalyticOnNhd.sum_divisor_le` | `0<|r|`, `|r|<|R|`, `1≤M`, analytic on `closedBall c |R|`, `f c ≠ 0`, `‖f‖≤M` on `sphere c |R|` ⊢ `↑(∑ᶠ divisor f (closedBall c |r|)) ≤ log(M/‖f c‖)/log(R/r)` | the zero count, with `R = 2r`
Mathlib/Analysis/Meromorphic/Divisor.lean:77 | `AnalyticOnNhd.divisor_apply` | divisor = `((analyticOrderAt f z).map ↑).untop₀` on `U` | divisor ≥ 1 at a zero of finite order
Mathlib/Analysis/Meromorphic/Divisor.lean:183 | `AnalyticOnNhd.divisor_nonneg` | `0 ≤ divisor f U` | sum over zeros ≤ finsum
Mathlib (Function.locallyFinsuppWithin) | `finiteSupport` + `isCompact_closedBall` | divisor on a compact set has finite support | finiteness of the ordinates in the ball
Mathlib/Analysis/Analytic/Order.lean:639 | `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` | finite order at one point of a preconnected set ⇒ finite everywhere | order at each ordinate ≠ ⊤ (from `F τ₀ ≠ 0`, U = univ)
Mathlib/Analysis/Analytic/Order.lean:129,133 | `analyticOrderAt_ne_zero`, `AnalyticAt.analyticOrderAt_eq_zero` | order ≠ 0 ↔ analytic ∧ f z = 0 | order ≥ 1 at ordinates; order 0 at τ₀
Mathlib/Analysis/Complex/CauchyIntegral.lean:649 | `Differentiable.analyticAt` | entire ⇒ analytic at every point | `AnalyticOnNhd ℂ F univ`
Mathlib/Analysis/Calculus/ParametricIntegral.lean:288 | `hasDerivAt_integral_of_dominated_loc_of_deriv_le` | dominated derivative under ∫ | `F` differentiable
Mathlib/Analysis/Complex/Exponential.lean:481 | `Complex.norm_exp_le_exp_norm` | `‖exp x‖ ≤ Real.exp ‖x‖` | `‖cos z‖ ≤ exp ‖z‖` via `Complex.two_cos` (Trigonometric.lean:284)
Mathlib | `Complex.cos_sub_pi_div_two` | `cos (x - π/2) = sin x` | bound on `sin` for the derivative
Mathlib | `norm_integral_le_of_norm_le`, `integral_mul_const`, `integral_ofReal` | — | the growth bound; `F τ = cosTransform θ τ`
Vendor/Nov01/Xi.lean:758 | `xi_zeroCount_of_growth_vendored` | Jensen zero count for ξ only (centre 0) | not used: specific to ξ; Mathlib's `sum_divisor_le` is general

Searched, nothing found (so written here):
- entire cosine transform of a compactly supported integrable function: grep `cosTransform` + `Differentiable`/`AnalyticOn` in Vendor, Definitions; loogle `‖Complex.cos _‖ ≤ _` (empty) → lemmas `norm_ccos_le`, `cosEntire_differentiable`, `cosEntire_bound`.
- `sum_divisor_le` in the tree: grep Vendor/Theorems/Solutions/Ports/Definitions → only this folder.
- ncard of zeros ≤ finsum of divisor: grep `ncard` + `divisor` in Mathlib → none; written as `ncard_le_finsum_divisor`.
