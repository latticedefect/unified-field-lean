import Vendor.Whole.Dec24.GravityLaw.Kasner
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo
import Vendor.Whole.Dec24.GravityLaw.BianchiNine
import Vendor.Whole.Dec24.GravityLaw.TwoDim
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic
import Vendor.Whole.Dec24.GravityLaw.DeWittWave
import Vendor.Whole.Dec24.GravityLaw.Evolution.Metric
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.OnTable
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit
import Vendor.Whole.Dec24.GravityLaw.ManyPoints
import Vendor.Whole.Dec24.GravityLaw.Gowdy
import Vendor.Whole.Dec24.GravityLaw.Root.Complete
import Vendor.Whole.Dec24.GravityLaw.Root.Waves
import Vendor.Whole.Dec24.GravityLaw.Root.Recollapse
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow

/-!
# The path of the homogeneous universe: from Einstein's equations to a unitary quantum theory

`RootI` states the path as one conjunction of theorems of the modules, none with an open input.

On the proof path: the classical part (the billiard) is derived from the vacuum equations; the quantum part takes the wave operator of
the DeWitt metric, with the walls as a boundary condition, as the quantisation of the constraint, and derives from it the waves on
`Re s = ½` and their evolution; and the first step to many points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open RH.GravityLaw RH.BilliardBound

/-- **The homogeneous vacuum universe and the quantisation of its constraint by the DeWitt wave operator.** In order:

* **Free motion.** The Kasner metric is vacuum exactly under the Kasner conditions, and its ordered exponents are those of the record's
  `kasner u`; vacuum Bianchi I metrics, in the gauge `N = e^(∑ b)`, are the null geodesics of the DeWitt metric, whose form is the kinetic
  term of the Einstein–Hilbert density; the record's scale factors lie on its hyperboloid, and the pairing of the walls is its
  inverse.
* **The bounce.** The vacuum Bianchi II equations are a motion against one exponential wall; every solution leaves with the velocity
  reflected in the DeWitt form, and the record's epoch map `bkl` is the Kasner exponents of the Taub solution, in and out.
* **The table.** The vacuum Bianchi IX equations are the motion in the wall potential; its walls and relabellings generate the reflection
  group of the record's table and its configurations, up to scale and relabelling, are the closed table; every solution on `t < t₀` has a
  volume that grows at some time (`recollapse`: read toward `t → −∞` it does not expand without end) and tends to `0` as `t → −∞`; every
  sequence of rescalings toward the singularity has a subsequence with a limit, and every limit is a billiard;
  one of them is inside the light cone of the DeWitt form (`dewitt < 0`) at the time `1` exactly when no two scale factors are equal,
  and then the products of its walls tend to `0`;
  such solutions exist.
* **The classical billiard.** The table lies in one Einstein metric with area `π/6`; the billiard flow is ergodic and its return map is
  the two-sided extension of `bkl`.
* **The operator.** The wave operator of the DeWitt metric is `−½ s⁻² (∂_s s² ∂_s + hypLap)`; a product `R(s) ψ(z)` solves the
  Wheeler–DeWitt equation exactly when `ψ` is an eigenfunction of the hyperbolic Laplacian and `R` solves the radial equation.
* **The solutions.** There are solutions that vanish on the walls, `s^(−s_j) ψ_j` with `ψ_j` a Hecke wave of the table; conversely an
  eigenfunction of the Laplacian with `IsTableFn` (smooth on the whole half-plane, odd under the walls, and with it, its gradient and its
  Laplacian square-integrable on the table), and so the angular part of every separated solution whose angular part is `IsTableFn`, is a finite combination of the Hecke waves of its eigenvalue; every Hecke wave has `Re s = ½`; the Hecke waves are a Hilbert basis of `L²` of the table in which the Laplacian and every Hecke operator are diagonal;
  their number up to height `T` follows Weyl's law; the trace formula ties them to the closed orbits.
* **The `L`-functions.** The completed `L`-function of a wave is entire, satisfies `Λ(w) = −Λ(2 − w)` and has an Euler product of degree two;
  its zeros lie in the closed strip; the Hecke eigenvalues fix `s` up to `1 − s`.
* **The evolution.** The equation in `s` is that wave equation; one family of waves, complete in `L²` of the table, evolves in the
  time `log s` by a strongly continuous unitary group with a self-adjoint generator whose spectrum starts at or above `√(4π² − ¼)`, its
  evolutions solve the Wheeler–DeWitt equation, and the Klein–Gordon product is conserved and positive on positive frequencies.
* **Many points.** `N` coupled points have a self-adjoint Hamiltonian with discrete spectrum that decouples as the coupling `e^(−2τ)` tends
  to `0`, and a unique vacuum; with the couplings of the Gowdy metric, which depend on the time, they have a unitary evolution, and every
  such evolution becomes that of independent billiards as `τ → ∞`; the classical vacuum metrics with one direction of dependence, the Gowdy space-times, are wave maps
  into the half-plane whose points decouple in the same limit.

Each conjunct is the statement of the theorem of the same name. -/
theorem RootI :
    -- free motion
    type_of% (@Kasner.kasner_isVacuum_iff) ∧ type_of% (@Kasner.ordered_vacuum) ∧
    type_of% (@Kasner.bianchiOne_gauge_geodesic_iff) ∧ type_of% (@Kasner.einsteinHilbert_kinetic) ∧
    type_of% (@Kasner.dewitt_beta) ∧ type_of% (@Kasner.pairD_eq_inverse) ∧
    -- the bounce
    type_of% (@BianchiTwo.bianchiTwo_gauge_isVacuum_iff) ∧ type_of% (@BianchiTwo.bounce_law) ∧
    type_of% (@BianchiTwo.bkl_is_taub_transition) ∧
    -- the table
    type_of% (@BianchiNine.bianchiNine_gauge_isVacuum_iff) ∧ type_of% (BianchiNine.table_of_bianchiNine) ∧
    type_of% (BianchiNine.configuration_space) ∧ type_of% (@BianchiNine.singular_iff_expanding) ∧
    type_of% (@recollapse) ∧ type_of% (@every_vacuum_approaches) ∧
    type_of% (@BianchiNine.approach) ∧ type_of% (@BianchiNine.approach_inside_iff) ∧ type_of% (@BianchiNine.attractor) ∧
    type_of% (BianchiNine.exists_unequal) ∧
    -- the classical billiard
    type_of% (TwoDim.billiard_space) ∧ type_of% (GaussErgodic.billiard_ergodic) ∧
    -- the operator
    type_of% (@DeWittWave.polar_form_hypLap) ∧ type_of% (@DeWittWave.separation) ∧
    -- the solutions
    type_of% (DeWittWave.exists_wdw_solutions) ∧ type_of% (@eigen_waves) ∧ type_of% (@wdw_waves) ∧
    type_of% (@HeckeWave.half) ∧ type_of% (WaveBasis.waves_span) ∧
    type_of% (WaveBasis.exists_waveBasis) ∧ type_of% (@WaveBasis.wave_spectral_theorem) ∧ type_of% (WeylLaw.table_weyl_law) ∧
    type_of% (@ClassicalLimit.odd_trace_formula) ∧
    -- the L-functions
    type_of% (@WaveRamanujan.wave_L_inputs) ∧ type_of% (@WaveRamanujan.zeros_in_strip) ∧
    type_of% (WaveRamanujan.multiplicityOne) ∧
    -- the evolution
    type_of% (@Evolution.waveOpC_eq) ∧ type_of% (@Evolution.WaveFamily.field_solves) ∧ type_of% (evolution_complete) ∧
    -- many points
    type_of% (ManyPoints.many_points) ∧ type_of% (@ManyPoints.many_points_vacuum.{0}) ∧
    type_of% (@exists_gowdyFlow.{0}) ∧ type_of% (@freeFlow_waves.{0}) ∧ type_of% (@flow_decouples.{0}) ∧ type_of% (@Gowdy.gowdy_isVacuum_iff) ∧
    type_of% (@Gowdy.points_decouple) :=
  ⟨@Kasner.kasner_isVacuum_iff, @Kasner.ordered_vacuum, @Kasner.bianchiOne_gauge_geodesic_iff, @Kasner.einsteinHilbert_kinetic,
    @Kasner.dewitt_beta, @Kasner.pairD_eq_inverse, @BianchiTwo.bianchiTwo_gauge_isVacuum_iff, @BianchiTwo.bounce_law,
    @BianchiTwo.bkl_is_taub_transition, @BianchiNine.bianchiNine_gauge_isVacuum_iff, BianchiNine.table_of_bianchiNine,
    BianchiNine.configuration_space, @BianchiNine.singular_iff_expanding, @recollapse,
    @every_vacuum_approaches, @BianchiNine.approach, @BianchiNine.approach_inside_iff,
    @BianchiNine.attractor, BianchiNine.exists_unequal, TwoDim.billiard_space, GaussErgodic.billiard_ergodic,
    @DeWittWave.polar_form_hypLap, @DeWittWave.separation, DeWittWave.exists_wdw_solutions, @eigen_waves, @wdw_waves, @HeckeWave.half, WaveBasis.waves_span,
    WaveBasis.exists_waveBasis, @WaveBasis.wave_spectral_theorem, WeylLaw.table_weyl_law, @ClassicalLimit.odd_trace_formula,
    @WaveRamanujan.wave_L_inputs, @WaveRamanujan.zeros_in_strip, WaveRamanujan.multiplicityOne, @Evolution.waveOpC_eq,
    @Evolution.WaveFamily.field_solves, evolution_complete, ManyPoints.many_points, @ManyPoints.many_points_vacuum.{0},
    @exists_gowdyFlow.{0}, @freeFlow_waves.{0}, @flow_decouples.{0},
    @Gowdy.gowdy_isVacuum_iff, @Gowdy.points_decouple⟩

end RH.GravityLaw.Root
