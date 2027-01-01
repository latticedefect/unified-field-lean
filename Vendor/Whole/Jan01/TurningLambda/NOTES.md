# The turning hole with a cosmological constant (lead 42), 2027-01-01

Namespace `RH.TurningLambda`. Open end of join 808: "no spin".

## Found before any Lean

Searched, whole tree with notes and intake: Kerr with `Λ` under Kerr–de Sitter, Kerr–AdS, Carter, Plebanski, type D, Kerr–Schild, Killing–Yano; then the plain words anti-de Sitter, de Sitter, cosmological constant, turning, spinning, rotating, twist, third horizon, hidden symmetry, lambda, free functions; thesis chapters 8 and 12.

| idea | what we have | missing |
|---|---|---|
| a turning hole with `Λ` | in three dimensions: `isEinstein_btz`, with its two horizons and law (`btz_law`), `Dec24/GravityLaw/AdsHole/Btz*.lean` | in four dimensions |
| a hole with `Λ`, no spin | `RH.DeSitterHole.isEinstein_hole`, `two_horizons`, `radii`; `RH.GravityLaw.AdsHole.isEinstein_hole` | spin |
| a turning hole, no `Λ` | `kerr_isVacuum`, on the metric `kerrAnsatz a h` with one free function of `r` | the angular function is fixed there (`1 − c²`), and with `Λ` it has to change, so no `h` gives `Λ` |
| the turning hole with a twist, mass and spin in imaginary time | `twoHands M N α`, `hands_curvature` (`Dec26/DiracTwistor/TwoHands*.lean`) | its polynomials are fixed: `D = r² − 2Mr + N² − α²`, `v = 1 − x²`. `Λ` is not among its parameters |
| **curvature of a metric from any moving frame** | `FrameAt`, `riemM_frame`, `ricci_of_frame` (`Dec26/DiracTwistor/FrameCurvature.lean`), used for `twoHands` | nothing: it is the engine used here |
| Kerr–Schild metrics | `ricci_ks_eq_zero`, `mpMetric_isVacuum`, over flat space | over de Sitter space |
| first law and entropies with `Λ` | `RH.OneConstant.first_law`, `entropy_forced`, `two_entropies`, `hole_costs` | spin |
| first law with spin | `RH.GravityLaw.Horizon.first_law`, `first_law_of_metric`, `RH.LeadJoins.entropy_forced` | `Λ` |
| temperature from the metric | `radialKappaSq`, `tendsto_surfaceGravity_root` | `Λ` |
| `Ψ₂ = −M/(r − i a cos θ)³` read off the curvature | `RH.HoleComplexTime.weyl`, `RH.ClosedSums.reads_weyl` | `Λ` |
| Carter's constant, hidden symmetry | `YanoCarter`, `YanoConstant`, `WalkerPenrose`, `Dec31/CarterHecke` | with `Λ`: not done here either |

## His files, read whole

None of them has a hole that turns.

| file | what it proves | verdict |
|---|---|---|
| `Limits` | the slow and weak limits of a static metric with `Λ`; Hamilton's equations; the mass read from the curvature of the static hole | we have the mass reading (`sphere_reads_mass`); nothing on spin |
| `Gravity` | the static hole with `Λ` and with charge from its field equation; linear waves; first law and area law at fixed `H` | ours: `lapse_forced`, `first_law`, `entropy_forced` |
| `GravityFlow` | a transition probability of his field algebra used as the scale of an expanding cylinder | his own algebra; nothing for a hole |
| `HorizonFlow` | the period of the thermal clock and of the flow; `P/Q² = A/4` | arithmetic of `2πr`; nothing |
| `HorizonModes` | the thermal entropy of his modes is bounded, so it is not the area | honest and negative; nothing to join |
| `Horizons` | the mass is in the part of curvature Ricci does not see; `dM = T d(A/4) − V dρ` along a curve, Smarr | ours: `same_hole_curvature`, `first_law`; the spin is the step taken here |
| `RelativeFlow` | two-time transport of an eight by eight matrix | nothing |
| `CurvatureTransport`, `CurvatureJet`, `CurvatureDynamics` | the algebra of the derivative of a vacuum curvature; its symbol lives on the light cone with two polarisations | no metric; nothing here |
| `TidalSample` | twenty numbers fix a curvature, ten of them Ricci | `RH.CascadeBoxes.vacuum_ten` |
| `TraceReading`, `TraceResponse` | recovering a trace from his readings | nothing |
| `MassReading` | constant curvature plus `M/r³` times a fixed tide, for the static hole | **the sentence to carry over to spin: done here, `reads_both`** |
| `ObserverData`, `ObserverInverse`, `ObserverMetric`, `ObserverResponse` | boosted observers and nine directions give Ricci up to a multiple of the metric | nothing for spin |
| `MetricTime`, `FrameMeeting` | his expanding cylinder read at one time; which scale passes his test | nothing |
| `Precession` | two amplitudes turning with a common phase | not a precession in gravity; nothing |

## What is proved now

The metric, with `k = Λ/3`, `c = cos θ`, `S = r² + a²c²`, `Q = (r² + a²)(1 − kr²) − 2Mr`, `P = (1 − c²)(1 + ka²c²)`:
`−(Q/S)(dt − a(1 − c²)dφ)² + (S/Q)dr² + (S/P)dc² + (P/S)(a dt − (r² + a²)dφ)²`.

| file | statements |
|---|---|
| `Table`, `Curvature`, `Jets` | the frame, its connection, and its curvature in six planes for any `Q(r)`, `P(c)`: four numbers, `curvF` |
| `Metric` | `curvature_turn`, `ricci_turn`, `einstein_at_iff`, `isLorentzianAt_turn`, `det_turn`, `turn_kerrAnsatz` |
| `Hole` | **`isEinstein_turning`**, `einstein_equation`, `holeDomain_nonempty`, `turning_lorentzian`, `turning_kerr`, `turning_still` |
| `AtRest` | `still_is_hole` (the pullback of `RH.DeSitterHole.holeC`), `still_is_ads` |
| `Forced` | `forced`, `forced_closed`: within the family nothing else solves the equation |
| `Horizons` | `three_horizons_iff`, `spin_ceiling`, `factor`, `no_fourth`, `pos_between`, `ads_at_most_two`, `sum_entropies`, `product_entropies`, `sum_any`, `product_any`, `empty_is_most`, `two_entropies_again` |
| `Warmth` | `omega_unique`, `surface_gravity`, `no_tip`, `area_eq` |
| `Law` | `first_law`, `smarr`, `entropy_forced`, `law_at_rest`, `cold_sum` |
| `Reads` | `four_numbers`, `reads_both`, `same_hole_lambda` |

The tables `w0 … w3`, their derivatives and `Jets.lean` were written by a script from the frame; every entry is checked by Lean. No certificate, no `decide` over a table.

## Left open

- That `E = M/(1 + ka²)²` and `J = aM/(1 + ka²)²` are the charges of the metric (a limit at infinity for `Λ < 0`).
- The metric through a horizon in one regular chart, as `kerrIn` does for Kerr. The surface gravity here is the limit from both sides.
- Carter's constant with `Λ`. The frame is the one in which it should hold.
- The case where two horizons meet; for `Λ < 0` the exact condition for two horizons.
- Uniqueness outside the family `turn a Q P`; more than four dimensions.
- The twist (`n` in `forced`) and charge: the frame and its curvature are ready for both.
