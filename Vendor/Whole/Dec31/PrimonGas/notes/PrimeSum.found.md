# PrimeSum: tree hits before the Lean (2026-12-31)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Dec24/PrimeErrors/PNTError.lean:28 | `RH.PrimeErrors.theta_sharp` | `∃ C > 0, ∀ x ≥ 2, |θ x − x| ≤ C √x (log x)²` | the error `R = θ − t` directly for `θ` (no `ψ − θ` step needed) |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:26 | `RH.BlowupReader.Line.wt` | `wt s u = u^{−s}/log u` | the Abel weight |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:29 | `…Line.wtD` | derivative of `wt` | Abel integrand |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:52 | `…Line.hasDerivAt_wt` | `HasDerivAt (wt s) (wtD s u) u`, `u > 1` | integration by parts of the main term |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:68 | `…Line.wtD_cont` | `ContinuousAt (wtD s) u`, `u > 1` | integrability |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:48 | `…Line.cpow_cont` | `ContinuousAt (fun y:ℝ => (y:ℂ)^c) u`, `u > 0` | continuity of `t^{−s}` |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:40 | `…Line.norm_cpow_neg` | `‖u^{−s}‖ = u^{−Re s}` | sizes |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:36 | `…Line.one_le_log` | `3 ≤ u → 1 ≤ log u` | sizes |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:277 | `…Line.prime_sum_abel` | `Σ_{P<p≤Q} p^{−s} = wt Q θ Q − wt P θ P − ∫_P^Q wtD θ`, `3 ≤ P ≤ Q` | the partial summation itself |
| Vendor/Whole/Nov16/BlowupReader/WardLine.lean:118 | `…Line.main_identity` | integration by parts at `Re s ≥ 1` | pattern (re-done for `∫ wt`) |
| Vendor/Whole/Oct30/ZetaPoleDoor.lean:96 | `ZetaPoleDoor.corr` | `∫_{Ioc 1 N} t^{−s} kern t` — definitionally `RH.DeepRH.EN N` | — |
| Vendor/Whole/Oct30/ZetaPoleDoor.lean:199 | `ZetaPoleDoor.corr_differentiable` | `Differentiable ℂ (corr N)` | gives `EN_continuousOn` at once |
| Vendor/Whole/Oct30/ZetaPoleDoor.lean:11,18,23 | `kern_nonneg`, `kern_le_one`, `kern_measurable` | `0 ≤ kern t ≤ 1` on `t > 1`; measurable | integrability of `EN`'s integrand |
| Vendor/Whole/Dec24/RankCircuitsRH/VonKochConverse.lean:131 | `RH.RankCircuitsRH.psiBound` | von Koch for `ψ` | not needed: `theta_sharp` is the `θ` form |
| Vendor/Whole/Dec28/DensityFabric/MertensSecond.lean | Mertens' second theorem by Abel summation | real weights | pattern only |

Failed patterns: `logIntegral` (no hits in Vendor), `li ` (none relevant), a ready `Σ p^{−s} − ∫ t^{−s}/log t` convergence right of ½ (none; WardLine does `Re s = 1` only).
