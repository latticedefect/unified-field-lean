# A3 `SingularSeries.lean`: found-table (2027-01-01)

Searched the whole disk (`lean_tree_search` over every folder, `lean_local_search`, Mathlib source) for: Ramanujan's sum and its
multiplicativity, an integer singular series or twin constant `C₂`, Euler products of multiplicative functions, sums of
squarefree-supported multiplicative functions bounded by `∏ (1 + f(p))`, Rankin's trick, counts of multiples in `[1, x]`, and
`∏ (1 − 1/m²)` telescoping.

| needed | found | where | use here |
|---|---|---|---|
| Ramanujan's sum `c_q(n) = Σ_{d ∣ (q,n)} μ(q/d) d` | `DesertTargetAudit.V251.ramSum` (same formula; identities T1–T6, no multiplicativity); `ramanujanSum` | `intake/raw/lattice_collab/src/research/candidates/v251-mixed-cell-identities/MixedCellIdentities.lean:37`; `Defs.lean:46` | the definition is `Defs`'; multiplicativity is new here: `c_·(h) = μ * g_h` with `g_h(d) = d·[d ∣ h]` |
| Dirichlet convolution of multiplicative functions is multiplicative | `ArithmeticFunction.IsMultiplicative.mul`, `isMultiplicative_moebius`, `mul_apply`, `Nat.sum_divisorsAntidiagonal'` | Mathlib `NumberTheory/ArithmeticFunction` | `ramanujanSum_mul` |
| singular series as an Euler product | `RH.TwinEveryDegree.multipliable_singFactor`, `tendsto_prod_singFactor`, `singSeries_eq_tsum` (over `𝔽_q[t]`, factors `1 + 1/(|P|−1)` at `P ∣ h`, `1 − 1/(|P|−1)²` else; multipliable by `Real.multipliable_one_add_of_summable`) | `Vendor/Whole/Jan01/TwinEveryDegree/SingSeries.lean`, `SingLimit.lean` | same factors over `ℤ`; same multipliability route (`Real.multipliable_one_add_of_summable`) for `twinConst`; its `Fq`-specific lemmas do not transfer (polynomial norms) |
| Euler product `Σ f(n) = ∏_p Σ_e f(p^e)` | `EulerProduct.eulerProduct_hasProd` (`f 1 = 1`, coprime-multiplicative, `‖f‖` summable, `f 0 = 0`) | Mathlib `NumberTheory/EulerProduct/Basic.lean:175`; used in the tree at `Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean:1476`, `Vendor/Whole/Dec18/TurokCmHartnollMp/DeltaEuler.lean` | `singSeries h = ∏'_p (1 + fringeTerm p h)` |
| a zero factor kills the product | `hasProd_zero_of_exists_eq_zero` | Mathlib `InfiniteSum/Basic.lean:777` | `singSeries_odd` (factor at `2` is `1 + c_2(h) = 0`) |
| `∏ (1 + f i) = Σ_{t ⊆ s} ∏_{i ∈ t} f i` | `Finset.prod_one_add` | Mathlib `BigOperators/Ring/Finset.lean:196`; tree `Vendor/Whole/Dec23/RotorGap/SignCone.lean:223` | squarefree sums ≤ `∏_{p<N}(1 + f p)`; the gap sum `Σ_{h ≤ x} ∏_{p∣h}(1+b_p) ≤ x ∏_p (1 + b_p/p)` |
| `∏ (1 + f i) ≤ exp Σ f i` | `Real.prod_one_add_le_exp_sum` | Mathlib `Analysis/Complex/Exponential.lean:684`; tree `Vendor/FLT/P2M/Sol/S_ModularCurve_SiegelUnit_…siegelFun.lean:350` | bounded partial Euler products |
| squarefree `n = ∏_{p ∣ n} p` | `Nat.prod_primeFactors_of_squarefree` | Mathlib `Data/Nat/Squarefree.lean:365` | multiplicative `f(n) = ∏_{p∣n} f(p)` on squarefree `n` |
| `#{h ∈ (0, x] : d ∣ h} = x / d` | `Nat.Ioc_filter_dvd_card_eq_div` | Mathlib `Data/Nat/Factorization/Basic.lean:534`; tree `Vendor/Whole/Dec12/VonKoch/FFVonKoch.lean:47` | the gap sum |
| `∏_{p∈t} p ∣ n` from `p ∣ n` | `Finset.prod_primes_dvd` | Mathlib `BigOperators/Associated.lean:144` | the gap sum |
| summable from bounded partial sums | `summable_of_sum_range_le`, `Real.tsum_le_of_sum_range_le` | Mathlib `InfiniteSum/Real.lean:89,99`; tree `Ports/OpenaiErh/…/Volume/Quota.lean:88` | `fringeTerm_summable`, the Rankin sum |
| `Σ_{i<k} f i + Σ' f(i + k) = Σ' f` | `Summable.sum_add_tsum_nat_add` | Mathlib `InfiniteSum/NatInt.lean:233` (additive form) | the tail `Σ_{q > Q}` |
| `Σ n^{-3/2}` converges | `Real.summable_nat_rpow_inv` | Mathlib `Analysis/PSeries.lean:280` | prime sums `Σ_p √p/(p−1)²`, `Σ_p b_p/p` |
| subset monotonicity of products in `ℝ` | `Finset.prod_le_prod_of_subset_of_one_le`, `prod_le_prod_of_subset_of_le_one` | Mathlib `Order/BigOperators/GroupWithZero/Finset.lean:98,109` | `∏_{p∣h}`, `half_lt_twinConst` |
| the twin constant, `9/16 < C₂`, or an integer singular series in Lean | none (numerics only: `C2 = 0.6601618…` in `intake/raw/plans_2026-11-22/hecke_touch/scratch/even_barrier.py:16`; prediction in `Vendor/Whole/Dec30/TwinPrime/TwinPrime.lean:21`) | — | proved here |

Plan.
1. `c_·(h)` is `μ * g_h`, so multiplicative; `fringeTerm · h` is multiplicative, vanishes off squarefree `q`, and at a prime is
   `1/(p−1)` (`p ∣ h`) or `−1/(p−1)²`.
2. Generic: a nonnegative multiplicative `f` vanishing off squarefree numbers has `Σ_{n<N} f(n) ≤ ∏_{p<N}(1 + f(p))` (subsets of primes).
3. Rankin with weight `√q`: `u_h(q) = |fringeTerm q h| √q` is such an `f` with `u_h(p) ≤ γ(p) + [p∣h] a(p)`,
   `γ(p) = √p/(p−1)²`, `a(p) = √p/(p−1)`; so `Σ u_h ≤ e^{S₁} A(h)`, `A(h) = ∏_{p∣h}(1 + a(p))`. This gives `fringeTerm_summable`
   (`|fringeTerm| ≤ u_h`) and `|Σ_{q>Q} fringeTerm q h| ≤ e^{S₁} A(h)/√Q`.
4. `A(h)² = ∏_{p∣h}(1 + b(p))`, `b = 2a + a²`; `Σ_{h≤x} A(h)² ≤ x ∏_p (1 + b(p)/p) ≤ x e^{S₂}` (`b(p)/p ≤ 8 p^{−3/2}`). Hence
   `Σ_{h ≤ x} tail² ≤ e^{2S₁+S₂} x / Q`, and `log(x + Q + 2) ≥ log 3 > 1` gives the stated form.
5. Euler product (`eulerProduct_hasProd`): `singSeries h = ∏'_p (1 + fringeTerm p h)`; at `p = 2` the factor is `0` (odd `h`) or `2`;
   for even `h` each factor is `T_p · R_p` with `T` the factors of `twinConst` and `R_p = (p−1)/(p−2)` at odd `p ∣ h`.
6. `half_lt_twinConst`: each partial product `≥ ∏_{m ∈ [2,M], m ≠ 3}(1 − 1/m²) = (9/8)(M+1)/(2M) ≥ 9/16` (`m = p − 1`).

## Outcome (2027-01-01)

`SingularSeries.lean` built in the queue (`Build completed successfully`, 8707 jobs; largest Lean process 5.6 GB). `fringeTerm_summable`,
`singSeries_odd`, `singSeries_even`, `half_lt_twinConst`, `singSeries_tail` as fixed, each `[propext, Classical.choice, Quot.sound]`.
The constant in `singSeries_tail` is `C = e^{3S}`, `S = Σ_n 8 n^{−3/2}`; the proof gives the stronger `Σ_{h ≤ x} tail² ≤ e^{3S} x / Q`
(no log), and the stated `log⁸` form follows from `log(x + Q + 2) ≥ 1`. `half_lt_twinConst` is proved as `9/16 ≤ C₂`.
Helpers in `RH.AlmostEveryGap.SingularSeries`: `gh`, `ramanujanSum_eq` (`c_·(h) = μ * g_h`), `ramanujanSum_mul`, `ramanujanSum_prime`,
`fringeTerm_zero/one/mul/prime/of_not_squarefree`, `IsMultFn`, `IsMultFn.eq_prod`, `sum_range_le_prod` (squarefree sum ≤ Euler
product), `summable_of_prod_le`, `wt`, `Ssum`, `ap`, `gp`, `bp`, `uh`, `Afac`, `rankin`, `tail_le`, `sum_Afac_sq_le`, `euler_factor`,
`hasProd_singSeries` (`𝔖(h) = ∏'_p (1 + fringeTerm p h)`), `tfac`, `multipliable_tfac`, `kfac`, `prod_kfac_Icc`, `prod_tfac_ge`, `rnat`,
`factor_eq`.
