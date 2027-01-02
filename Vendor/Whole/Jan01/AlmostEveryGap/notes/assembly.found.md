# A5 `Assembly.lean`: found-table (2027-01-01)

Searched the whole disk (`lean_tree_search` over every folder, `lean_local_search`, Mathlib source) for: the weight of the prime
powers `p^k`, `k ≥ 2` (`ψ − θ`), measurability of a union of arcs, Bessel/Parseval on `(0, 1]`, integrability of an indicator of a
continuous function, `L²` of a bounded function on a finite measure, `log x ≤ x^ε/ε`, a Chebyshev count over a finite set, and an
existing assembly of a mean-square pair count (none: this file is the first).

| needed | found | where | use here |
|---|---|---|---|
| the `h`-th harmonic of `|S|²` is the pair count | `harmonic_eq`, `Fringes.harmonic_eq_nat` | `AlmostEveryGap/Fringes.lean` | `pairCount x h = B(h) + F(h)` |
| Bessel on `(0, 1]` for `f ∈ L²` | `bessel` | `AlmostEveryGap/Fringes.lean` | `Σ_h |F(h)|² ≤ ∫₀¹ |1_faint |S|²|²` |
| the energy `∫₀¹ |S|² = Σ Λ²` | `energy_eq` | `AlmostEveryGap/Fringes.lean` | `∫ 1_faint |S|⁴ ≤ (sup_faint |S|)² Σ Λ²` |
| `|S| ≤ C x^{7/8} log⁴ x` off the fringes | `faint_background` | `AlmostEveryGap/BrightFringes.lean` | the faint part |
| `Σ_{n ≤ m} Λ ≤ m log x`, `log x ≥ 2` | `BrightFringes.sum_vonMangoldt_le`, `BrightFringes.log_ge_two`, `BrightFringes.norm_ee` | `AlmostEveryGap/BrightFringes.lean` | `Σ Λ² ≤ x log² x`; `|S| ≤ Σ Λ` |
| the bright fringes' share of each gap, mean square | `bright_integral` (A4) | `AlmostEveryGap/MajorArcs.lean` (pending; a `sorry`'d copy `Assembly.bright_integral_pending` until its olean lands) | term (2) |
| the fringes past `Q`, mean square | `singSeries_tail` | `AlmostEveryGap/SingularSeries.lean` | term (3) with `Q = arcQ x ≥ x^{1/4}/2` |
| `𝔖(h) = 2C₂ ∏_{p ∣ h, p>2} (p−1)/(p−2)`, `C₂ > 1/2` | `singSeries_even`, `half_lt_twinConst` | `AlmostEveryGap/SingularSeries.lean` | `𝔖(h) ≥ 2C₂ > 1` at even `h` |
| `Σ_{n ≤ x, n not prime} Λ(n) ≤ 2 √x log x` | `RH.PrimesInAP.sumW_not_prime_le` (from Mathlib's `Chebyshev.psi_sub_theta_le`, `psi_sub_theta_eq_sum_not_prime`); also used in `Vendor/Whole/Jan01/GasCharge/NumberField.lean:195`, `Dec31/PrimonGas/ChiSum.lean:119` | `Vendor/Whole/Dec26/PrimesInAP/LeastPrime.lean:37` (built); Mathlib `NumberTheory/Chebyshev.lean:473,494` | the prime powers `p^k`, `k ≥ 2`, carry `≤ 4 √x log² x` of a pair count |
| `log x ≤ x^ε/ε` | `Real.log_le_rpow_div` | Mathlib `Analysis/SpecialFunctions/Pow/Real.lean:883` | `16 log² x < √x` for `x ≥ 2⁴¹` (`ε = 1/8`) |
| measurability of the fringes | none as such (only `arc_meas` for BSD bins, `Ports/OpenaiErh/.../Move.lean:35`); `MeasurableSet.iUnion`, `measurableSet_le` | Mathlib | `{α | IsBright x α}` is a countable union of closed arcs: new here |
| indicator of an integrable function, `L²` of a bounded function | `IntegrableOn.indicator`, `IntervalIntegrable.mul_continuousOn`, `MemLp.of_bound`, instance `isFiniteMeasure_restrict_Ioc` | Mathlib `Integral/IntegrableOn.lean:360`, `IntervalIntegral/Basic.lean:350`, `LpSeminorm/Basic.lean:549`, `Lebesgue/Basic.lean:218` | `B`, `F` are integrals of integrable functions; `1_faint |S|² ∈ L²` |
| monotonicity of the interval integral | `intervalIntegral.integral_mono_on` | Mathlib `IntervalIntegral/Basic.lean:1432` | `∫ |f|² ≤ M² ∫ |S|²` |
| Chebyshev's count | none as a lemma (`Finset.sum_le_card_nsmul` is the other direction); `Finset.sum_const`, `Finset.sum_le_sum_of_subset_of_nonneg` | Mathlib | `#{|D| > εx} · ε² x² ≤ Σ D²` |

Plan.
1. `pairCount x h = B(h) + F(h)` in `ℂ`, `B` the integral of `1_bright |S|² e(−hα)`, `F` of `1_faint |S|² e(−hα)` (`harmonic_eq_nat`,
   `integral_add`).
2. `Σ_h |F(h)|² ≤ ∫ |1_faint |S|²|² ≤ (C x^{7/8} log⁴ x)² Σ Λ² ≤ C² x^{11/4} log¹⁰ x` (`bessel` over `H = Icc 1 x ⊂ ℤ`,
   `faint_background`, `energy_eq`).
3. `Σ_h |B(h) − 𝔖_Q(h)(x − h)|² ≤ C x^{11/4} log¹⁶ x` (`bright_integral`).
4. `Σ_h (x − h)² (𝔖 − 𝔖_Q)² ≤ x² · C x log⁸(x + Q + 2)/Q ≤ 512 C x^{11/4} log⁸ x` (`singSeries_tail`; `Q ≥ x^{1/4}/2`,
   `x + Q + 2 ≤ x²`).
5. `|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)`: `almost_every_gap`. Chebyshev: `few_exceptional_gaps`.
6. Even `h ≤ x/2`: `𝔖(h)(x − h) ≥ x/2`; off the exceptional set at `ε = 1/4`, `pairCount ≥ x/4`; with no prime pair every term
   has `n` or `n + h` a prime power `p^k`, `k ≥ 2`, so `pairCount ≤ 2 log x · 2 √x log x < x/4` for `x ≥ 2⁴¹`:
   `prime_pairs_almost_every_gap` with `C' = 16 C`.

## Outcome (2027-01-01)

`Assembly.lean` imports `MajorArcs` (A4's `bright_integral`, built, standard axioms); the pending copy is deleted. Queue build:
`Build completed successfully` (30046 jobs, Assembly 24 s; largest Lean process 11.8 GB, lowest available 28.5 GB).
`almost_every_gap`, `few_exceptional_gaps`, `prime_pairs_almost_every_gap` as fixed, each `[propext, Classical.choice, Quot.sound]`.
Constants: `C = 3(C_B + M² + 512 C_T)` (`C_B` from `bright_integral`, `M` from `faint_background`, `C_T` from `singSeries_tail`);
`few_exceptional_gaps` with the same `C`; `prime_pairs_almost_every_gap` with `16 C` and `x₀ = 2⁴¹`. The faint part comes out at
`M² x^{11/4} log¹⁰ x` and the tail at `512 C_T x^{11/4} log⁸ x`; the `log¹⁶` is A4's.
Helpers in `RH.AlmostEveryGap.Assembly`: `brightPart`, `faintPart`, `partialSeries`, `measurableSet_bright`, `ii_bright`, `ii_faint`,
`continuous_primeWave`, `continuous_ee_neg`, `continuous_intensity`, `pair_split` (`pairCount = B + F`), `sum_vonMangoldt_sq_le`,
`rpow_faint`, `faint_sum`, `arcQ_facts`, `tail_sum`, `norm_add3_sq_le`, `pointwise`, `pairCount_le_of_no_pair`, `sixteen_log_sq_lt`,
`pairCount_lt_of_no_pair`, `one_le_singSeries`.
