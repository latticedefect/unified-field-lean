# PrimeLayer: notes

Files: `PrimeLayer.lean`, `TwoClocks.lean`, `DecayCone.lean`, `Axioms/{PrimeLayer, TwoClocks, DecayCone}.lean`. Namespace `RH.PrimeLayer`.
69 theorems, every one on `[propext, Classical.choice, Quot.sound]`, no `sorry`, written by hand on 2026-12-24.

Tom, 2026-12-24: "if tis a phi box and the layers are kumanto drilling then yes", "my shit is primes blackhokles, geometric tesnors and
codes", "Prove the two log p clocks are one, building on CoverClock without editing it", "mayb ethe decay", "or the light cone stuff",
"with a zero's boost (Re ρ − ½) log x".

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

## The theorems

| File | What it proves |
|---|---|
| `PrimeLayer` | `shrink_prime` (`1/√p`), `one_hole`; φ box: `prime_fold`, `box_iff`, `box_eq_iff`, `prime_box_iff`, `two_layers`, `shrink_layers`; codes: `chain_box_iff`, `codes_in_box`; Kuramoto: `prime_kernel`, `order_parameter`, `poissonK_kuramoto` (Ott–Antonsen's form for identical oscillators), `orbit_kuramoto`, `one_orbit`, `orbit_extremal`, `orbit_golden`, `layer_time`; capstone `prime_layer` |
| `TwoClocks` | `shrink_area`, `weight_is_synchrony`, `translate`, `one_boost`, `kuramotoClock`, `clock_reads_orbit`, `lag_eq`, `lag_pos`, `lag_tendsto`, `clock_rate`, `rate_is_gravity`, `lag_prime`, `lag_is_potential`, `lag_sum`, `lag_product`; capstone `two_clocks` |
| `DecayCone` | `norm_roots`, `outside_roots`, `layerSum_ge`, `Rate`, `cone_iff_rate`, `outside_rate`, `cone_iff_balanced`, `cone_iff_local_rh`, `cone_iff_no_horizon`; boost: `zero_term`, `boost_eq_zero_iff`, `balanced_iff_boost`, `rh_iff_boosts`, `zeros_unboosted`, `cone_iff_local_boost`, `outside_boost`; waves: `wave_decay`, `wave_cover_rate`, `rp_iff_balanced`; capstone `decay_cone` |

Built on, used by name: `RH.OpenAIERH.Tensor.{rung_horizons, code_eq_tpow}`, `YangMills.GoldenTree.tree_fold`, `RH.Bootstrap.Kerr.kerr_poisson`,
`RH.CodeDescent.{units_tower, latDet_eq_one_iff}`, `RH.HeckeAngleLaw.integral_inv_letter`, `RH.InversionPath.{kerrRp_eq_rp, kerrRm_eq_rm}`,
`RH.GravityLaw.CoverClock.{horizonBoost, horizonBoost_multiplier}`, `RH.TensorPhysics.potential_primon`,
`RH.GravityLaw.HoleLattice.wave_coverSum_horizons`, `RH.GravityLaw.DeWittWave.wdw_time`, `RH.SpectralShtuka.{local_rh_iff_sq,
exists_satake_complex}`, `RH.BilliardBound.norm_satake_of_sq_le`, `RH.HeckeHoles.hole_two_horizons_iff`, `RH.riemann_hypothesis`, Mathlib's
Euler product `riemannZeta_eulerProduct_hasProd`.

## Searched first

Kuramoto: in `docs/DERIVATION_CHAIN_CLEAN.md` (the polaron "drilling") and `intake/raw/plans_2026-11-16/modular_bootstrap/NOTES.md` §7 ("a
quarter turn into the φ field, drilling into a layer"), in no Lean. The φ box: `YangMills.GoldenTree.golden_fold` and the door
`RH.Window.zeta_ne_zero_of_golden_fold`. The light cone: `RH.LightCone`, `RH.ModeClock` (the size `e^{(σ−½)t}` of a mode at a prime, the same
boost), the function-field light cone `|α| = √q` of `RH.FFVonKoch`. Decay: `RH.BoostRotation`, `RH.DoubleCopy`, `wdw_time`.

## What is a reading and what is open

* A reading, not a theorem: that the phases of a prime's kernel are physical oscillators, and that the Kuramoto time and the area time of the
  covers are clocks of one physical system. The theorems are about these kernels, this equation and these times.
* Credit: Kuramoto's equation, and Ott and Antonsen's observation that Poisson's kernel stays Poisson's under it; Euler's product; Hartnoll
  and Yang's waves; the golden box is the tree's.
* Open: `RamanujanPetersson` itself; `Re s ≤ 1` for the lags, where the product does not converge, so nothing here is said of the zeros
  from the clocks; the flow on the quantum lattice theory of `RH.GravityLaw.CoverPlanck`; the Big Bang version of the lag, where each prime
  carries an angle and the lags should add up to the wave's own `L`-function.
