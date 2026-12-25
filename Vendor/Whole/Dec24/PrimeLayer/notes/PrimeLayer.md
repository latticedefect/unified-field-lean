# PrimeLayer: notes

Files: `PrimeLayer.lean`, `TwoClocks.lean`, `DecayCone.lean`, `WaveClocks.lean`, `DeepLayers.lean`, `LayerLadder.lean`, `WaveSeam.lean`,
`SeamSign.lean`, `SeamAsymp.lean`, `SatoTate.lean`, `Axioms/{PrimeLayer, TwoClocks, DecayCone, WaveClocks, DeepLayers, LayerLadder, WaveSeam,
SeamSign, SeamAsymp, SatoTate}.lean`. Namespace `RH.PrimeLayer`. 268 theorems, every one on `[propext, Classical.choice, Quot.sound]`, no `sorry`, written by hand on 2026-12-24.

Tom, 2026-12-24: "if tis a phi box and the layers are kumanto drilling then yes", "my shit is primes blackhokles, geometric tesnors and
codes", "Prove the two log p clocks are one, building on CoverClock without editing it", "mayb ethe decay", "or the light cone stuff",
"with a zero's boost (Re ρ − ½) log x", "go for it all fo it shoot for the star", "don't we have hartnofl balckholes end of time or
turok", "keep chasing the zeros at sigma below 1", "its going to depend on the dimension the frobius is it breathing", "and the layers
create holomophoric", "and you go up and glue up the ladder", "now do the wave's mirror and its seam", "now prove the matching lower bound at the seam", "now do the other moments, the Sato–Tate law", "just make sure you serach what esle in
ther and wired up".

## In plain words

Every prime `p` has a black hole: mass `(p + 1)/4`, spin `√p/2`, horizons at `½` and `p/2`. One number of that hole carries everything below:
the square root of the inner horizon over the outer, `1/√p` (`shrink`).

1. **It is a φ box.** Cut the prime's tree at an edge and weigh each step by the horizon ratio. The reflected form, less its copy one layer
   deeper, is "physical minus internal", and the internal map shrinks by exactly `1/√p`. That is inside the golden box `φ⁻¹` for every prime
   except 2, and 2 gets in after two layers. The exact golden box sits at `p = φ² ≈ 2.618`, between 2 and 3.
2. **The codes are in the box from two holes on.** One hole (`D = 2`) is extremal and outside; `D₄` (24 shortest vectors) and `E₈` (240) and
   every later code of the tensor chain are inside.
3. **The layers are Kuramoto's.** Read the prime's kernel (Poisson's, radius `1/√p`) as a crowd of phases. Its synchrony, the order parameter,
   is exactly `1/√p`. As the rung runs down, `D(t) = 2 + (D₀ − 2) e^{−Kt}`, the kernels solve Kuramoto's equation for identical oscillators,
   and every rung above 2, every prime and every code, is on that one orbit. It ends at the extremal hole, all phases together.
4. **Two clocks, one boost, and the lag is ζ.** The covers of a universe tick in area time, `log n` for degree `n`. The Kuramoto orbit ticks
   in its own time. In the time `log p` both divide by `p`, and so does the boost between the hole's two horizons: one boost. They are not the
   same clock: Kuramoto's is centred on the extremal hole and always runs behind. The lag at area time `s log p` is `−log(1 − p^{−s})`, the
   Bose potential OpenAI's ERH proof computes with, and over all the primes the lags add up to `log ζ(s)`, for `s > 1`. The ratio of the
   two clock speeds is the hole's surface gravity over that of the hole of the same mass with no spin.
5. **Inside the light cone everything decays at the rate ½.** The Big Bang waves decay as `e^{−τ/2}` in area time. Sum a universe over its
   covers of degree `pᵏ`: that sum grows at the rate `½` exactly when the prime's `λ` is inside the light cone, `λ² ≤ 4p`, so the universe's
   own decay exactly holds its covers. Inside the cone the local zeros are on `Re s = ½` and the hole has no two real horizons; outside, the
   rates split into `σ > ½` and `1 − σ`.
6. **A zero's boost.** `boost ρ x = (Re ρ − ½) log x`. A zero's term has size `√x · e^{boost}`: the boost is how far it outruns the decay.
   RH is that every zero is unboosted, and with the tree's RH every nontrivial zero of `ζ` has term exactly `√x`. Outside the cone the covers
   outrun the decay by `e^{k b}`, `b = (σ − ½) log p`: the same boost, at `x = p`.
7. **The open input of the gravity folder becomes a statement about decay.** `RH.GravityLaw.WaveRamanujan.RamanujanPetersson` (Ramanujan
   for every Big Bang wave) is equivalent to: for every wave and every prime, summing a universe over its covers never outgrows the
   universe's own decay `e^{−τ/2}` by an exponential. This restates it; it does not prove it.

8. **The Big Bang waves have one clock per horizon.** A prime's hole has two horizons; each runs one Kuramoto clock, and the lag of the hole
   is the sum of the two, `−log(1 − αx) − log(1 − βx)` with `α, β` the doubled horizons. Its exponential is the hole's Euler factor, it is a
   sum over the prime's closed orbits `Σ (αⁿ + βⁿ) xⁿ/n`, and for a Big Bang wave it is the sum of the wave over all the covers of `p`-power
   degree of a universe.
   * **Light is boosted:** the photon's horizons `½` and `p/2` give two real clocks, the `ζ` lag at `w` and at `w − 1`, and over all primes
     the lags add up to `log (ζ(w) ζ(w − 1))`.
   * **Mass is rotated:** inside the light cone the horizons are `√p e^{±iθ}`, and a prime's lag is real and at most twice the vacuum's. It is
     the log of the prime's Kuramoto density read at its own Satake angle, plus the vacuum's lag at twice the time. It is minus the log of
     Hartnoll and Yang's one-prime Witten index, and averaged over the angles it is their formula (91).
   * **The wave's L-function:** for a wave inside the light cone at every prime (Ramanujan for that wave), the lags of all the primes add
     up to `log L(ψ, σ)`, and `L(ψ, σ) = ζ(2σ) · ∏_p P_{p^{−σ}}(θ_p)`: `ζ(2σ)` times the product of each prime's Kuramoto density at its
     Satake angle.
   * **The rotating orbit:** the turned kernel `P_{r(t)}(θ − ωt)` solves Kuramoto's equation with natural frequency `ω`; a matter prime's
     orbit turns by its angle in each time `log p`, the photon's does not turn.

9. **Below `σ = 1`, layer by layer.** A prime's lag is a sum over its layers, `Σ_k p^{−ks}/k`: layer `k` is the `k`-fold cover. Layer `k` of
   all the primes converges exactly for `kσ > 1`. So the first layer stops at `σ = 1`, where the Euler product stops, and the second layer
   stops at `σ = ½`, where it is `Σ 1/p`. All the layers from the second on, together, are an analytic function on `Re s > ½`, and for real
   `σ` they stop exactly at `½`: the critical line is where the deep layers end. `ζ` is the first layer times the deep layers, and the deep
   part is never zero, so between `½` and `1` a zero of `ζ` is a zero of the first layer alone. With the tree's RH there are none.
10. **On a rung the Frobenius breathes with the dimension.** A rung of rank `n` is `n` circles; on the circle of dimension `e` the Frobenius
   of `p` multiplies by `p^e`, so layer `k` there is `p^{ke} p^{−kσ}` and it converges exactly for `σ > e + 1/k`. Each circle has its own
   lines `e + 1, e + ½, e + ⅓, …`, coming down onto `e`.
   * **The ladder is glued:** the first layer of the circle `e` converges exactly where some layer of the circle `e + 1` does. The top line
     of each circle is the floor of the next.
   * **The layers count photons:** layer `k` of the rung's lag is the trace of the `k`-th power of the Frobenius, and on the photon's rung
     that is the number of photons (isotropic lines) over the field with `pᵏ` elements.
   * **One live circle per strip:** in the strip `j < Re s < j + 1` every circle below `j` has all its layers converging, every circle above
     `j` has all the layers of its mirror converging, and neither vanishes there. The rung vanishes exactly where `ζ(s − j)` does. No RH is
     used for this.
   * **The seam:** right of `j + ½` the live circle's deep layers are analytic and the zeros are its first layer's; left of `j + ½` the
     mirror's deep layers are analytic and the zeros are the mirror's first layer's. `j + ½` is the one point of the strip where neither set
     of deep layers converges. With the tree's RH the zeros are on that seam.
   * **Going up:** `L_{n+2}(s) = ζ(s) · L_n(s − 1) · ζ(s − n)`. The rung two ranks up is this rung breathed once, with a new circle at the
     bottom and a new circle at the top. `E₈` is `D₄` breathed twice with the circles `0, 1` below and `5, 6` above; rank `8 + 2k` is `E₈`
     breathed `k` times, so ranks 16, 24 and 32 are `E₈` breathed 4, 8 and 12 times. Gluing two rungs multiplies their `L`-functions and adds
     their lags.
   * **The centre:** for even `n` the circles are symmetric under `j ↦ n − 2 − j`, and reflecting the rung through `s ↦ n − 1 − s` reflects
     every circle through its own seam. The centre `(n − 1)/2` is the seam of the doubled middle circle `n/2 − 1`.
   * **Any rank, any weight:** roots of modulus `p^{w/2}` have deep layers converging on `Re s > w/2 + ½`. A circle of dimension `e` is
     weight `2e`; a wave of weight `k` has line `k/2`.

11. **The wave's mirror and its seam.** A Big Bang wave's completed `L`-function `Λ(w)` is in the tree, with its mirror `Λ(w) = −Λ(2 − w)`. Its
   centre is `w = 1` (the wave's `L` at `½`) and its strip is `½ ≤ Re w ≤ 3/2`. For a wave inside the light cone at every prime:
   * **Its deep layers are analytic past the Euler product, down to the seam** `Re w = 1`. The wave is its first layer times its deep layers,
     so its first layer continues analytically to the whole right half of the strip, and it vanishes exactly where `Λ` does.
   * **Right of the seam the wave's zeros are its continued first layer's; left of it they are the mirror's first layer's.**
   * **The wave has a zero on its seam, at the centre:** `Λ(1) = 0`. The mirror has a minus sign, so the centre is forced. `ζ` has no zero
     at `½`.
   * **The door is the first layer alone.** The tree's door puts every zero of the wave on the seam if the sum of its von Mangoldt
     coefficients over all prime powers up to `x` is `O(x^{½+ε})`. Inside the cone the higher powers are at most `4√x log x`, so the bound on
     the primes alone, `Σ_{p ≤ x} (λ_p/√p) log p = O(x^{½+ε})`, is enough.
12. **The sign at the seam.** The second layer of a prime is `(α_p² + β_p²) p^{−2u}/2`. For the vacuum it is `p^{−2u}/2`, positive. For a wave
   it is `cos 2θ_p · p^{−2u}` at the Satake angle, of either sign.
   * **The vacuum's deep layers go to `+∞` at the seam** (from `Σ 1/p = ∞`).
   * **The wave's deep layers go to `−∞` at the seam**, and their factor `|exp(deep)|` goes to `0`. The reason is a count of poles: the
     Rankin–Selberg series of the wave has a simple pole at `1` (in the tree), so `Σ c_p² p^{−σ}` grows like one `log 1/(σ − 1)`, while
     `2 Σ p^{−σ}` grows like two.

13. **Both sides at the seam.** The upper bound of 12 has its matching lower bound, so the sizes are known up to a constant.
   * **The wave's second layer is `log(σ − 1)` plus a bounded amount** as `σ → 1⁺`. Each Rankin–Selberg Euler factor is between
     `exp(c² x − 2x²)` and `exp(c² x + 26x²)`, and the wave's coefficients are real, so the series is the product itself.
   * **The mean of `cos 2θ_p` over the primes is `−½`**, weighted by `p^{−σ}` as `σ → 1⁺`: `Σ_p (c_p² − 2) p^{−σ} / Σ_p p^{−σ} → −1`, and
     `c_p² − 2 = 2 cos 2θ_p`. That is the value the Sato–Tate measure gives this one moment. The mean of `c_p² = λ_p²/p` is `1`.
   * **The wave's deep layers are `½ log(2u − 1)` plus a bounded amount** as `u → ½⁺`, so their factor vanishes at the seam like a square
     root: it is between two multiples of `√(2u − 1)`.
   * **The vacuum's deep layers are `−½ log(2σ − 1)` plus a bounded amount**: their factor blows up like the inverse square root.
   * **The two cancel:** the wave's deep layers plus the vacuum's stay bounded at the seam.

14. **The Sato–Tate law.** Each prime has an angle `θ_p` in `[0, π]` with `λ_p/√p = 2 cos θ_p`. The law says the angles are spread over
   `[0, π]` like `(2/π) sin²θ`: every continuous observable `g` has mean `∫ g(θ) (2/π) sin²θ dθ` over the primes, weighted by `p^{−σ}` as
   `σ → 1⁺`.
   * **The characters are the wave's own coefficients.** `χ_k(θ_p)`, the trace of the `k`-th symmetric power, is the wave's coefficient at
     `p^k`: Hecke's recursion is the characters' recursion.
   * **The law is its moments.** It is the same statement as: for every `k ≥ 1` the mean of `χ_k(θ_p)` is `0`. One way is Weyl's
     orthogonality (in the tree); the other is Weierstrass, since polynomials in `cos θ` are combinations of the `χ_k`.
   * **Moments 0 and 2 are proved**, so the law holds for every observable of the form `a + b cos 2θ`.
   * **The first moment is the edge.** The wave's first layer `Σ_p (λ_p/√p) p^{−u}` stays bounded as `u → 1⁺` exactly when the wave does not
     vanish at the real point `w = 3/2` of the edge of its strip; if it vanishes there the first layer runs off to `−∞`. So if
     `Λ(3/2) ≠ 0` the mean of `cos θ_p` is `0`.
   * **Under the law the second layer is the only one with a mean:** the mean of `2 cos kθ_p`, the trace of layer `k`, is `−1` for `k = 2`
     and `0` for every other `k`.

## The theorems

| File | What it proves |
|---|---|
| `PrimeLayer` | `shrink_prime` (`1/√p`), `one_hole`; φ box: `prime_fold`, `box_iff`, `box_eq_iff`, `prime_box_iff`, `two_layers`, `shrink_layers`; codes: `chain_box_iff`, `codes_in_box`; Kuramoto: `prime_kernel`, `order_parameter`, `poissonK_kuramoto` (Ott–Antonsen's form for identical oscillators), `orbit_kuramoto`, `one_orbit`, `orbit_extremal`, `orbit_golden`, `layer_time`; capstone `prime_layer` |
| `TwoClocks` | `shrink_area`, `weight_is_synchrony`, `translate`, `one_boost`, `kuramotoClock`, `clock_reads_orbit`, `lag_eq`, `lag_pos`, `lag_tendsto`, `clock_rate`, `rate_is_gravity`, `lag_prime`, `lag_is_potential`, `lag_sum`, `lag_product`; capstone `two_clocks` |
| `WaveClocks` | `rootLag`, `exp_rootLag`, `rootLag_series`, `lag_is_covers`; photon: `lag_le`, `summable_lag`, `photon_lag`, `photon_lag_sum`; matter: `matterLag`, `den_bounds`, `abs_matterLag_le`, `matterLag_poisson`, `matterLag_witten`, `average_lag`, `tempered_euler`; waves: `wave_euler`, `wave_lag_sum`, `poisson_of`, `wave_poisson`; rotation: `KuramotoFreq`, `drift_shift`, `rotating_kuramoto`, `matter_orbit`; capstone `wave_clocks` |
| `DecayCone` | `norm_roots`, `outside_roots`, `layerSum_ge`, `Rate`, `cone_iff_rate`, `outside_rate`, `cone_iff_balanced`, `cone_iff_local_rh`, `cone_iff_no_horizon`; boost: `zero_term`, `boost_eq_zero_iff`, `balanced_iff_boost`, `rh_iff_boosts`, `zeros_unboosted`, `cone_iff_local_boost`, `outside_boost`; waves: `wave_decay`, `wave_cover_rate`, `rp_iff_balanced`; capstone `decay_cone` |
| `DeepLayers` | `layer_summable_iff`, `first_layer_iff`, `critical_line_is_second_layer`, `deep_layer_summable`; `deep`, `norm_deep_le`, `deep_summable`, `deepSum`, `deepSum_differentiable`; `deepR`, `deepR_bounds`, `deep_real_iff`; `zeta_layers`, `firstZeta`, `firstZeta_eq`, `firstZeta_differentiable`, `firstZeta_zero_iff`, `firstZeta_ne_zero`; waves: `norm_wave_deep_le`, `wave_deep_summable`, `wave_roots`; capstone `deep_layers` |
| `LayerLadder` | `circleLayer`, `circle_layer_iff`, `ladder_glue`; `rungLag`, `exp_rungLag`, `exp_rungLag_eulerPoly`, `rungLag_series`, `photon_trace`, `photon_layers`, `photon_cover_count`; `cycL_glue`, `rungLag_glue`, `cycL_breathe`, `prod_photonExps`, `photon_step`, `photon_climb`, `e8_from_d4`, `rank_from_e8`, `photon_mirror`, `photon_centre`; `cycL_layers`, `rungDeep_differentiable`, `cycL_zero_iff_first`; `strip_below`, `strip_above`, `strip_other_ne_zero`, `cycL_strip_zero_iff`, `zeta_mirror`, `live_right`, `live_left`, `seam`, `mirrorDeep_differentiable`; `norm_root_deep_le`, `rank_deep_summable`, `wave_deep_summable_weight`; capstone `layer_ladder` |
| `WaveSeam` | `ConeRoots`, `cone_roots`; `waveDeep`, `differentiableAt_waveTerm`, `waveDeep_differentiable`, `waveFirst_summable`, `wave_L_layers`, `wave_layers`; `firstWave`, `firstWave_zero_iff`, `firstWave_eq`, `firstWave_differentiable`; `wave_live_right`, `wave_live_left`, `waveMirrorDeep_differentiable`, `wave_centre`; door: `tpow_roots`, `norm_satakeVM_cone`, `satakeVM_sum_split`, `WaveFirstLayerSum`, `wavePrimeSum_of_firstLayer`, `wave_zeros_on_seam_of_firstLayer`; capstone `wave_seam` |
| `SeamSign` | `exp_le_inv_one_sub`, `rankinFactor`, `rankin_den_pos`, `exp_le_rankin_factor`, `one_le_rankin_factor`, `inv_one_sub_le_exp`, `prod_le_of_hasProd_real`, `hasProd_le_real`; `cpow_prime_real`, `rpow_prime_le_half`, `sq_rpow_prime_le`, `primeSq`, `primeCube`; `vacuum_deep_tendsto_atTop`; `rankin_first_layer_le`, `log_zeta_le`, `tendsto_sub_mul_norm_zeta`; `coneCoeff`, `coneCoeff_sq_le`, `wave_second_layer_tendsto`; `roots_sq`, `norm_log_cubic`, `norm_wave_term_sub`, `norm_waveDeep_sub_le`, `waveDeep_re_le`, `waveDeep_tendsto_atBot`, `norm_exp_waveDeep_tendsto`; capstone `seam_sign` |
| `SeamAsymp` | `inv_one_sub_le_exp_four`, `rankin_factor_le_exp`; `zeta_hasProd_real`, `sum_le_log_zeta`, `rankin_hasProd_real`; `log_rankin_le`, `wave_second_layer_two_sided`; `tendsto_div_of_sub_bounded`, `tendsto_log_sub_one`, `tendsto_two_mul_half`; `wave_second_layer_bounded`, `wave_second_layer_ratio`, `prime_first_layer_bounded`, `prime_first_layer_ratio`, `mean_cos_two_theta`, `mean_coeff_sq`; `waveDeep_re_ge`, `waveDeep_bounded`, `waveDeep_ratio`, `norm_exp_waveDeep_sqrt`, `deepR_sub_le`, `vacuum_deep_bounded`, `seam_cancel`; capstone `seam_asymp` |
| `SatoTate` | `satakeAngle`, `coneCoeff_eq_two_cos`, `hecke_pow_eq_su2Char`, `wave_coeff_pow`, `su2Char_two_angle`; `angleMean`, `abs_angleMean_le`, `angleMean_add`, `angleMean_sub`, `angleMean_const_mul`; `SatoTateLaw`, `SatoTateMoments`, `STGood`, `stGood_zero`, `stGood_su2Char`, `stSpan`, `cos_mul_mem`, `cos_pow_mem`, `poly_cos_mem`, `stGood_of_mem`, `stGood_of_approx`, `satoTate_of_moments`, `satoTate_iff_moments`; `stMoment_two`, `stGood_two`, `satoTate_zero_two`, `satoTate_layers`; `cone_sum_eq`, `wave_first_re`, `norm_lambda_eq`, `first_layer_bounded_iff`, `first_layer_tendsto_atBot`, `primeSum_tendsto_atTop`, `stMoment_one_of_edge`; capstone `sato_tate` |

Built on, used by name: `RH.OpenAIERH.Tensor.{rung_horizons, code_eq_tpow}`, `YangMills.GoldenTree.tree_fold`, `RH.Bootstrap.Kerr.kerr_poisson`,
`RH.CodeDescent.{units_tower, latDet_eq_one_iff}`, `RH.HeckeAngleLaw.integral_inv_letter`, `RH.InversionPath.{kerrRp_eq_rp, kerrRm_eq_rm}`,
`RH.GravityLaw.CoverClock.{horizonBoost, horizonBoost_multiplier}`, `RH.TensorPhysics.potential_primon`,
`RH.GravityLaw.HoleLattice.{wave_coverSum_horizons, cover_euler}`, `RH.BilliardBound.HeckeWave.euler_one`,
`RH.PrimonAverage.{witten, primonAverage_inside}` (Hartnoll and Yang's primon formula), `RH.HeckeAngleLaw.plancherel`, `RH.GravityLaw.DeWittWave.wdw_time`, `RH.SpectralShtuka.{local_rh_iff_sq,
exists_satake_complex}`, `RH.BilliardBound.norm_satake_of_sq_le`, `RH.HeckeHoles.hole_two_horizons_iff`, `RH.riemann_hypothesis`, Mathlib's
Euler product `riemannZeta_eulerProduct_hasProd`, `Complex.hasSum_taylorSeries_neg_log`, `HasSum.cexp`, `HasProd.inv₀`.
For the layers: `RH.zeta_ne_zero_of_half_lt_re`, `RH.ShtukaRH.{cycL, cycEulerPoly, eval_cycEulerPoly, cycL_eq_zero_iff, cycL_zero_strip, cycL_d4,
cycL_e8, photonExps_le}`, `RH.ShtukaFamily.{photonExps, photonCount, sum_pow_photonExps, isotropic_count, W}`, `RH.HurwitzShtuka.photonExps_eight`,
`RH.FoldDoor.zeta_ne_zero_of_re_nonpos`, `RH.Bridge.DeBruijn.zeta_one_sub_eq_zero`, Mathlib's `Nat.Primes.summable_rpow`,
`Nat.Primes.not_summable_one_div`, `riemannZeta_eulerProduct_exp_log`, `Complex.differentiableOn_tsum_of_summable_norm`,
`Complex.norm_log_one_add_sub_self_le`.
For the wave's mirror and seam: `RH.BilliardBound.HeckeWave.{fe, lambda_one, euler_one, rankin_pole, lam_real}`, `RH.BilliardBound.gx`,
`besselMellin`, `RH.GravityLaw.WaveRamanujan.{zero_iff_reflect, zeros_in_strip, wave_L_inputs}`,
`RH.WavePrimeDoor.{tpow, satakeVM, WavePrimeSum, zeros_on_line_of_primeSum}`, `RH.BilliardBound.HeckeRec.sq_hasProd_of_summable`,
Mathlib's `Chebyshev.psi_sub_theta_le`, `Chebyshev.psi_sub_theta_eq_sum_not_prime`, `riemannZeta_residue_one`,
`Complex.norm_log_sub_logTaylor_le`, `HasProd.norm`, `HasSum.rexp`. For the lower bound: `RH.BilliardBound.HeckeRec.im_eq_zero` (the
coefficients are real), Mathlib's `Real.abs_log_sub_add_sum_range_le`. For the Sato–Tate law: `RH.BoostRotation.{su2Char, su2Char_zero,
su2Char_one, su2Char_succ_succ}`, `RH.HeckeAngleLaw.{haar, integral_su2Char_haar, su2Char_add_two_sub}`,
`RH.BilliardBound.HeckeRec.pow_two_step`, `RH.WavePrimeDoor.factor_diff_ne`, `RH.GravityLaw.WaveRamanujan.wave_L_inputs`, Mathlib's
`exists_polynomial_near_of_continuousOn`.

## Searched first

Kuramoto: in `docs/DERIVATION_CHAIN_CLEAN.md` (the polaron "drilling") and `intake/raw/plans_2026-11-16/modular_bootstrap/NOTES.md` §7 ("a
quarter turn into the φ field, drilling into a layer"), in no Lean. The φ box: `YangMills.GoldenTree.golden_fold` and the door
`RH.Window.zeta_ne_zero_of_golden_fold`. The light cone: `RH.LightCone`, `RH.ModeClock` (the size `e^{(σ−½)t}` of a mode at a prime, the same
boost), the function-field light cone `|α| = √q` of `RH.FFVonKoch`. Decay: `RH.BoostRotation`, `RH.DoubleCopy`, `wdw_time`. Hartnoll–Yang and Turok: the waves `HeckeWave`, their primon
formula `RH.PrimonAverage`, the charged primon gas below the small hole `RH.HeckeHoles.gas_below_small_hole`, matter as rotation
`RH.GravityLaw.CoverClock.matter_rotation`; Turok's sheet swap and Friedmann polynomial `RH.SheetSwap`, `RH.FriedmannBilliard`.

The layers: the deep RH doors `RH.DeepRH.zeta_ne_zero_of_primeSum` and `DRHDoors` (the first layer converging past `1` gives no zeros;
that direction, not proved); the gas `RH.BCPartition.primes_gas_summable_iff`; the rungs' `L`-functions `RH.ShtukaRH.cycL` with their strip
theorem; the photon's circles `photonExps` and the count `isotropic_count` over any finite field; the reflection lemmas of `FoldDoor` and
`DeBruijnLadder`. No statement of a rung recursion, of gluing, or of the layers was in the tree.

The wave's mirror: its completed `L`-function, functional equation and central zero (`WaveLambda.lean`), its zero-free half planes
(`WaveRamanujan/ZeroFree.lean`), its zeros (`WaveRamanujan/Zeros.lean`), the prime-sum door of another session (`WavePrimeDoor/`), the
Rankin–Selberg Euler product (`WaveSymSq.lean`) and pole (`RankinPole.lean`). None of them speaks of layers; that is what `WaveSeam` and
`SeamSign` add.

The Sato–Tate law: the measure was in the tree as Haar's class density `RH.HeckeAngleLaw.haar`, with Weyl's orthogonality and the law of
one prime at finite `p` (`law`, `plancherel`; Serre's theorem for it is cited there, the other direction: many forms at one prime). The
characters `su2Char` and the symmetric-power traces `symTrace`, `towerC_rotation` (`SymPowerDoor`, `UnterbergerTower`) are the same `χ_k`.
The tree has the wave's `Sym²` only (`SymSqCompleted`, `symSq_extend`, with `SymSqEntire` open). `RH.GravityLaw.Root.WaveEdge`, no zero of
`Λ` on `Re w = 3/2`, is an open input there. Deligne's mechanism for `τ` (`RankinPower`, `TowerCancellation`, `LefschetzTau`) uses the same
traces along the tower over one prime. No statement of the law for one wave over all primes was in the tree.

## What is a reading and what is open

* A reading, not a theorem: that the phases of a prime's kernel are physical oscillators, and that the Kuramoto time and the area time of the
  covers are clocks of one physical system. The theorems are about these kernels, this equation and these times.
* Credit: Kuramoto's equation, and Ott and Antonsen's observation that Poisson's kernel stays Poisson's under it; Euler's product; Hartnoll
  and Yang's waves; the golden box is the tree's.
* The wave theorems take the light cone at every prime as a hypothesis (`RamanujanPetersson` for that wave); they do not prove it.
* The layers place the seam; they do not prove the zeros are on it. That the live circle's first layer has no zero off the seam is the
  Riemann hypothesis, used from the tree (`RH.zeta_ne_zero_of_half_lt_re`, `RH.ShtukaRH.cycL_zero_strip`), not derived from the layers.
* The mean of `cos 2θ_p` is proved in the weighted sense (`p^{−σ}` as `σ → 1⁺`, the Dirichlet density), not as the natural density of
  primes up to `x`; and it is the one moment `cos 2θ`, not the Sato–Tate law. `SeamSign` now has 26 theorems: `norm_waveDeep_sub_le` was
  split out of `waveDeep_re_le` so that both sides use it.
* The Sato–Tate law is not proved. Proved: it is equivalent to its moments; the moments `0` and `2`; the first moment if `Λ(3/2) ≠ 0`.
  Not proved: `Λ(3/2) ≠ 0` (the real point of the tree's open `WaveEdge`); the moments `k ≥ 3`, which are statements about `Sym^k` of the
  wave at `1`.
* Open: `RamanujanPetersson` itself; that the first layer converges past `σ = 1` (the deep RH); for a Big Bang wave, the bound
  `WaveFirstLayerSum` on its first layer's prime sum, which is the Riemann hypothesis for that wave; the flow on the quantum lattice theory
  of `RH.GravityLaw.CoverPlanck`.
