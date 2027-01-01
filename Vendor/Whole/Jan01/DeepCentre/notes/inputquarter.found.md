# InputQuarter: found-table (2027-01-01)

What the two sorries of `Vendor/Whole/Jan01/DeepCentre/InputQuarter.lean` are joined to, by name.

| need | tree name | file |
|---|---|---|
| Hasse at prime powers, `‖α^k + β^k‖ ≤ 2√(p^k)` | `RH.CurveExplicit.norm_powerSum_le` | Dec26/CurveExplicit/Coefficients.lean |
| `Λ_E(p^k) = powerSum · log p`, `Λ_E = 0` off prime powers | `curveVM_prime_pow`, `curveVM_of_not` | same |
| `Λ(p^k) = log p` | Mathlib `ArithmeticFunction.vonMangoldt_apply_pow`, `vonMangoldt_apply_prime` | Mathlib |
| Perron, sharp, for `‖a‖ ≤ Λ` | `RH.DeepLine.perron_sharp` (applied to `a/2`) | Dec31/DeepLine/Perron.lean |
| rectangle `[¼, c] × [−T, T]`, residues at zeros, `e = 0` | `RH.DeepLine.QE.q_rect` | Dec31/DeepLine/QuarterEdges.lean |
| right edge = Perron integral | `QE.q_right_edge` | same |
| horizontal edges | `QE.q_horizontal` | same |
| left edge at `Re = ¼` | `QE.q_left_edge`, `QE.arsinh_le_log` | same |
| zeros between `T` and `T'` | `QE.box_diff` | same |
| zero density `countNear g t ≤ C log(|t|+2)` | `ExplicitInput.zero_density` | Dec26/CurveExplicit/InputZeros.lean |
| good heights on `−⅛ ≤ σ ≤ 2` | `ExplicitInput.good_height` | same |
| `g′/g` on `Re = ¼` | from `ExplicitInput.disc_data` exactly as `logDeriv_left_line` does at `−⅛` (distance `7/4 ≤ 2.133`, zeros on `Re = ½` at distance `≥ ¼`; `norm_sum_div_le`) | same |
| template of the whole proof | `RH.DeepLine.quarter_main`, `quarter_small`, `explicitFormulaQuarter` | Dec31/DeepLine/Quarter.lean |
| `LSeries a = −g′/g` on `Re > 1` | identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `{1 < Re}` (pattern of Dec25/WaveEdge/RealPoint.lean), `LSeries_analyticOnNhd`; summability from `ArithmeticFunction.LSeriesSummable_vonMangoldt` | Mathlib |
| the curve instance | `RH.CurveExplicit.explicitInput_curve` | Dec26/CurveExplicit/CurvePrimeSum.lean |

Differences from Quarter.lean: one `g`, `e = 0`, logs of `x` (not `quT`), small case `x < e` bounded by the fixed finite box at height 3.
