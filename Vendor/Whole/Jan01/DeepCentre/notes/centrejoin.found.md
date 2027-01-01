# CentreJoin: found-table (2027-01-01)

What the sorries of `Vendor/Whole/Jan01/DeepCentre/CentreJoin.lean` are joined to, by name. Searched: `search_tree.sh find`
'Rankin', 'Sato', 'symmetric square'; grep of Vendor/ and Ports/ for Sato–Tate / Rankin–Selberg statements about a
`WeierstrassCurve`; the DeepLine folder read whole (DeepEquiv, EulerLog, IntegralConv, ZeroAtLine, ZeroDist, PsiOne, CharJoin,
Moments); CurveExplicit (Coefficients, InputZeros, InputRiesz, CurvePrimeSum); NFExplicit defs; DensityFabric DeepCentre.

| need | tree name | file |
|---|---|---|
| `‖c(n)‖ ≤ 2 log n` | `RH.CurveExplicit.norm_curveC_le` | Dec26/CurveExplicit/Coefficients.lean |
| `Λ_E(p) = a_p log p`, `Λ_E(p^k) = powerSum·log p` | `curveVM_prime`, `curveVM_prime_pow`, `curveVM_of_not` | same |
| Hasse / bad primes `|t_p| ≤ 1`, `d_p ∈ {p, 0}` | `pairN_cases`; atlas `Atlas.often` (good cofinite) via `XL.Reef.Pier.exists_atlas`, `pair_eq_atlas` | same; Ports/OpenaiErh/.../XL/Classic/Atlas.lean |
| `powerSum t d 2 = t² − 2d` | `RH.CurveZeta.powerSum` (recursion) | Dec25/CurveZeta/PointCounts.lean |
| the curve's explicit formula at `¼` | `RH.DeepCentre.explicitFormula_curve` (used as stated) | Jan01/DeepCentre/InputQuarter.lean |
| zeros on `Re = ½` | `ExplicitInput.onLine` of `explicitInput_curve` | Dec26/CurveExplicit |
| `Σ_{|γ|≤T} 1/|ρ|²` bounded | `RH.PrimesInAP.recip_sq_bound` with `ExplicitInput.zero_density` | Dec26/PrimesInAP/LeastPrimeSharp.lean |
| the box, `zsumR`, finiteness | `RH.NFExplicit.zerosBox`, `zerosBox_finite_of`, `zsumR_eq_of` | Dec26/NFExplicit/NFExplicitDefs.lean |
| order at the centre = rank | `RH.DensityFunctional.order_curveL_eq_finrank` (`curveF E u = curveL E (u + ½)`) | Dec24/DensityFunctional/WeakBSDProof.lean |
| weight `u^{−s}/log u`, its derivative `−k`, norms | `RH.DeepLine.EulerLog.Gw`, `hasDerivAt_Gw`, `norm_Gw`, `continuousOn_Gw`; `IntegralConv.kw`, `norm_kw_le`, `kw_continuousOn_uIcc`, `log_sq_le_eighth` (at `t = 0`) | Dec31/DeepLine |
| Abel summation | Mathlib `sum_mul_eq_sub_integral_mul₁` (as in `EulerLog.eulerLog_eq`) | Mathlib |
| one oscillating integral `≤ (4|s|+4)/(|α| log A)` | `RH.DeepLine.ZeroDist.dirichlet_integral_bound` | Dec31/DeepLine/ZeroDist.lean |
| far zeros `1/(|ρ||γ|) ≤ 3/(|ρ||ρ+1|)` | `ZeroDist.recip_dist_le_far` (t = 0) | same |
| the zero at the point gives `m log log` | pattern of `ZeroAtLine.zInt_at_zero` | Dec31/DeepLine/ZeroAtLine.lean |
| windows glued, Cauchy | pattern of `IntegralConv.window_step`, `windows_glue`, `Jint_tendsto`, `err_pointwise` | Dec31/DeepLine/IntegralConv.lean |
| front average of the boundary → 0 | pattern of `EulerLog.avg_boundary_tendsto`, `PsiOne.psiOne_bound`, `avg_tendsto_of_tendsto` (generic, reused) | Dec31/DeepLine |
| boundary converges ⇒ → 0 | pattern of `DeepEquiv.sharpEuler_iff_psiLittleO` | Dec31/DeepLine/DeepEquiv.lean |
| `Σ_{√x<p≤x} 1/p` converges | `RH.DeepLine.CharJoin.primeSum_diff_tendsto 0` (`sTwo 0 = 1`) | Dec31/DeepLine/CharJoin.lean |
| cubes on summable | pattern of `CharJoin.summable_gE`; `Nat.Primes.summable_rpow`; `RH.DRHDoors.rpow_neg_le_three_quarters` | same |
| splitting primes / squares / rest | pattern of `CharJoin.eulerNat_eq`, `sum_tail`, `IsPSq` (reused) | same |
| moments ⇒ Conrad | `RH.DeepLine.Moments.growth` (generic, reused); pattern of `moment_lower`, `psiLittleO_of_subGaussian` | Dec31/DeepLine/Moments.lean |

**Not in the tree**: the prime number theorem for `L(Sym² E, s)` (Rankin–Selberg), i.e. `Σ_{√x<p≤x} (c_p² − 1)/p → 0`.
`GLnSatoTate` (`Dec31`) is a named statement about a given `ρ`, not wired to a curve's `a_p`; Dec24/PrimeLayer's `SatoTateLaw` is
for Hecke waves. It is stated here as the named hypothesis `SymSquarePNT E` and used only where the tail's *limit* is needed (the
iff); the exponent (Goldfeld) needs only that the tail is bounded, which `|c_p| ≤ 2` and `primeSum_diff_tendsto` give.

## Added after the coordinator's message (2027-01-01)

| hit | what it is | used? |
|---|---|---|
| `OAI.NumberTheory.BSD.RADCOM.C09.Energy.RampLaw tr a` (Ports/OpenaiErh/.../RADCOM/C09/Energy/Ramps.lean), proved from `HasOrder W a` via `provideAnalyticInput` | Mestre's triangular weight: `ramps S (pairTrace tr) x + a x²/2` is `Coarse` (`|f x − f y| ≤ C(1 + |x − y|)`); `ramps` sums, at each prime, the `j = 1` term `c_p` and the `j = 2` term `c_p² − 2` with the same ramp | **not used.** `deepRHCentre_exponent` is proved instead from the same explicit formula the iff uses (`explicitFormula_curve`), with no Conrad condition: a wrong exponent leaves `(m₀ − r) log log x` in the boundary term, whose front averages tend to 0. RampLaw would make the exponent independent of `explicitFormula_curve` (still `sorry` in InputQuarter at the time of writing), at the cost of wiring OpenAI's `Curve`/`W.tr`/`HasOrder` to `curveC`/`curveF` (OpenAITable.lean does the table) and an Abelian step; left as the next join. |
| `…/BSD/P6/TwistMoment/Setup/Heat.lean`, `structure Radiance` | an asymptotic-to-continuation interface for a twist-moment `Setup` (`lamp r t − main r · e^t` bounded); a hypothesis structure, not a Rankin–Selberg theorem for a curve | no |
| `OAI.NumberTheory.RankCircuits.Analytic.PNT` | `W x = Σ_{log p ≤ x} log p`, `Basic : W x − e^x = o(e^x)`: the ordinary PNT | no (not the symmetric square) |
| RampLaw's `j = 2` part | enters only together with the `j = 1` part at the same prime, with an `O(1 + |x − y|)` error; differencing two scales cannot separate `Σ (c_p² − 2) log p/p` from `Σ c_p log p/√p` | no |

So `SymSquarePNT E` stays a named hypothesis; it is used only by `deepRHCentre_iff` and `deepRHCentre_of_subGaussian`.
