import Vendor.Whole.Dec24.GravityLaw.Root.Path
import Vendor.Whole.Dec25.HalphenFlow.UniverseLife
import Vendor.Whole.Dec25.PictureJoins.EpochCurve

/-!
# Root I with the Ricci flow of its closed universe and the rank of its epochs

Tom, 2026-12-30: "all of them" (to adding `one_force_two_laws`, `universe_life` and `epoch_order_eq_rank` as clauses on Root I's
billiard), after "where not using hodge, beal, bsd, or naviar stokes, poincelari enough in the proof's".

**Found first.** The three theorems are on Root I's own objects and no module of Root I imported them:
* `RH.HalphenFlow.one_force_two_laws` (`Vendor/Whole/Dec25/HalphenFlow/ClosedUniverse.lean`) is stated on Root I's
  `mixmasterMetric`, `bianchiNine` and `wallForce` (`Vendor/Whole/Dec24/GravityLaw/BianchiNine/`) and calls Root I's
  `bianchiNine_gauge_isVacuum_iff`: the force that accelerates the sides in Einstein's vacuum equations is their velocity in the
  Ricci flow of space.
* `RH.HalphenFlow.universe_life`, `aniso_antitone`: under the Ricci flow the closed universe never becomes less round, and if its
  scalar curvature starts positive it lasts less than `3/(2R(0))`. The space of the Bianchi IX universe is `SU(2) = S³`, so this is
  Hamilton's finite extinction, the first step of Perelman's proof of the Poincaré conjecture (`RH.FiveProved.PerelmanPoincare`),
  on the universe of Root I.
* `RH.PictureJoins.epoch_order_eq_rank` (`Vendor/Whole/Dec25/PictureJoins/EpochCurve.lean`): every rational epoch `u ≠ 0, −1` of the
  BKL map has the Legendre curve `y² = x(x − 1)(x + u)` (`RH.BilliardBound.kasner_cubic`), whose `L`-function has order at `1`
  equal to its rank, from the rank statement of BSD (`RH.DensityFunctional.order_curveL_eq_finrank`); the Schwarzschild epoch
  `u = 1` is `y² = x³ − x`, of rank `0` (`schwarzschild_epoch_rank_zero`).

* **`rootI_flow`**: the 45 clauses of `RH.GravityLaw.Root.RootI`, and these five.

**Does it solve an open input? No.** None of Root I's four open inputs (`RH.GravityLaw.Root.RootIInputs`: Ramanujan's bound and the
zeros for the waves, Lindenstrauss, `ContinuumCore`) is a statement about the Ricci flow or about the rank of a curve. The theorem
says that Root I's billiard carries both: read in imaginary time its wall force is a Ricci flow that ends, and each of its rational
epochs is a curve whose rank is an order of vanishing. Where BSD comes nearest to an open input of Root I is elsewhere: it gives the
Riemann hypothesis for `L(E, s)` and the curve's prime-sum bound (`RH.DensityFunctional.curveL_zero_re_eq_one`,
`RH.CurveExplicit.curve_trace_sum_bound`) through the same generic explicit formula as the waves' zeros input
(`RH.WaveExplicit.waveZerosOnLine_iff_primeSum`); what is left is the step from a curve to a Maass wave of the table.
-/

set_option autoImplicit false

namespace RH.FiveProved

/-- **Root I, with the Ricci flow of its closed universe and the rank of its epochs.** The clauses of `RH.GravityLaw.Root.RootI`;
the wall force of Einstein's vacuum equations is the velocity of the Ricci flow; along that flow the universe never becomes less
round; with positive curvature it lasts less than `3/(2R(0))`; the Schwarzschild epoch's curve has rank `0`; and every rational
epoch's curve has `L`-order at `1` equal to its rank. -/
theorem rootI_flow :
    type_of% RH.GravityLaw.Root.RootI ∧ type_of% (@RH.HalphenFlow.one_force_two_laws) ∧
      type_of% (@RH.HalphenFlow.aniso_antitone) ∧ type_of% (@RH.HalphenFlow.universe_life) ∧
      type_of% RH.PictureJoins.schwarzschild_epoch_rank_zero ∧ type_of% (@RH.PictureJoins.epoch_order_eq_rank) :=
  ⟨RH.GravityLaw.Root.RootI, @RH.HalphenFlow.one_force_two_laws, @RH.HalphenFlow.aniso_antitone,
    @RH.HalphenFlow.universe_life, RH.PictureJoins.schwarzschild_epoch_rank_zero, @RH.PictureJoins.epoch_order_eq_rank⟩

end RH.FiveProved
