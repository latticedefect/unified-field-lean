import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Jan01.SchrodingerJoin.Washes
import Vendor.Whole.Jan01.SphereField.Observer
import Vendor.Whole.Jan01.TwoWorlds.Gravity
import Vendor.Whole.Jan01.TwoWorlds.Quanta
import Vendor.Whole.Jan01.SchrodingerJoin.Slow
import Vendor.Whole.Jan01.ClosedSums.Axioms
import Vendor.Whole.Jan01.CompressionJoin.Fold
import Vendor.Whole.Jan01.FromSymmetry.Axioms
import Vendor.Whole.Jan01.TurningLambda.Hole
import Vendor.Whole.Jan01.LightVortex.ChargeNorm
import Vendor.Whole.Jan01.UnfoldedMomentum.JointVac
import Vendor.Whole.Jan01.OnTheWall.AllWalls
import Vendor.Whole.Dec24.GravityLaw.Root.Path
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov
import Vendor.Whole.Dec31.CurvatureGap.Gap
import Vendor.Whole.Dec31.CurvatureGap.Loop
import Vendor.Whole.Jan01.TorsionForms.Axioms
import Vendor.Whole.Jan01.Pauli.Axioms
import Vendor.Whole.Jan01.OneLagrangian.Axioms
import Vendor.Whole.Dec31.CascadeBoxes.ThirdLaw
import Vendor.Whole.Jan01.ShrinkingPair.Einstein
import Vendor.Whole.Dec24.GravityLaw.Friedmann
import Vendor.Whole.Jan01.FourColours.Frame
import Vendor.Whole.Dec30.ThesisCh8.Generations
import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Jan01.CrystalStep.PhaseGap
import Vendor.Whole.Jan01.FoldedLight.Fold
import Vendor.Whole.Jan01.HorizonFluid.HorizonFluid
import Vendor.Whole.Jan01.StringStitch.RingLight
import Vendor.Whole.Jan01.StringStitch.StringRipples
import Vendor.Whole.Jan01.OneThread.Action
import Vendor.Whole.Jan01.MatterFalls.FreeFall
import Vendor.Whole.Jan02.PulseRow.RowWeight
import Vendor.Whole.Jan02.AlphaEmission.Emission
import Vendor.Whole.Dec31.RipplesLight.RootIILight
import Vendor.Whole.Jan01.WeakMasses.Masses

/-!
# Physics, on one page

Every line of `Physics` is proved, with no hypothesis, by a theorem of this repository; the theorem is named in the last section. What is not proved is in `Open`, each as a statement with a name, and nothing above uses it.

**What comes from experiment, and not from here.** That nature has the Lorentz signs; that the law of gravity reads the curvature; the gauge groups, the number of families, the masses and the couplings; the values of `G`, `c`, `ħ` and `Λ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FrontPage

open Filter Matrix RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities RH.GravityLaw.ManyPoints RH.CascadeBoxes RH.FromSymmetry
open RH.KerrComplexTime (rp)
open scoped Topology ContDiff

/-- **What is proved.** -/
structure Physics : Prop where
  -- Every world
  /-- In every quantum world with a list of energies: the clock fixes the warm state, everything comes back, what settles never moved, and the description does not matter. -/
  every_world : ∀ W : World.{0, 0}, Laws W
  /-- In each of them a state moves by Schrödinger's equation: `i` times the rate of an amplitude is its energy times the amplitude. -/
  motion : ∀ (W : World.{0, 0}) (x : W.Space) (i : W.Level) (t : ℝ), HasDerivAt (fun t : ℝ => inner ℂ (W.level i) (W.clock (-t) x)) (-Complex.I * (W.energy i * inner ℂ (W.level i) (W.clock (-t) x))) t
  /-- A particle that hops on the face-centred lattice follows Schrödinger's equation in space, in any potential, within `C t/n²`. -/
  hopping : type_of% @SchrodingerJoin.lattice_follows
  /-- It takes every path at once: its amplitude at a place is the sum over all paths of what each step carries. -/
  paths : type_of% @SchrodingerJoin.all_paths
  /-- Two ways to one place show fringes, as strong as the records of the two ways are alike. -/
  fringes : ∀ {n : Type} [Fintype n] [DecidableEq n] (r : Fin 2 → n → ℂ), (∀ i, OneConstant.overlap r i i = 1) → ∀ a : Fin 2 → ℂ,
    ∑ k, ‖∑ i, a i * r i k‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + 2 * (OneConstant.overlap r 0 1 * (a 0 * star (a 1))).re
  /-- And a long look loses them, in every world: the mean over time keeps the weight of each level and no link between different energies. -/
  readout : ∀ (W : World.{0, 0}) (φ : W.State) (i j : W.Level),
    Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, φ.mean (W.later t (ThermalFlow.jump W.level i j))) atTop (𝓝 (if W.energy i - W.energy j = 0 then φ.mean (ThermalFlow.jump W.level i j) else 0))
  /-- A slow electron of Dirac's equation obeys Schrödinger's equation too, within `C (1 + |t|)/c`. -/
  slow_electron : type_of% @SchrodingerJoin.dirac_to_schrodinger
  /-- Identical particles are of two kinds: exchange changes nothing, or it changes the sign. -/
  two_kinds : ∀ {X : Type} {n : ℕ} {Ψ : (Fin n → X) → ℂ}, Ψ ≠ 0 → (∀ σ : Equiv.Perm (Fin n), ∃ c : ℂ, ∀ x, Ψ (x ∘ σ) = c * Ψ x) → Pauli.Same Ψ ∨ Pauli.Anti Ψ
  /-- Of the second kind, no two are ever in one state. -/
  exclusion : ∀ {X : Type} [Fintype X] {n : ℕ} {Ψ : (Fin n → X) → ℂ}, Pauli.Anti Ψ → ∀ {i j : Fin n}, i ≠ j → ∀ (φ : X → ℂ) (x : Fin n → X),
    ∑ a, ∑ b, star (φ a) * star (φ b) * Ψ (Function.update (Function.update x i a) j b) = 0
  /-- Dirac's electron is of the second kind: of the first its energy would have no floor, and of the second the floor is the filled sea. -/
  electron_excludes : type_of% @Pauli.electron_is_anti
  /-- Where quanta exclude each other, a warm world fills a place of the energy `ε` to `1/(e^{βε} + 1)`: Fermi's law. -/
  fermi : type_of% @Pauli.shy_filled
  /-- The primes are such a world. It can be warm only below the temperature `1`, and its sum is `ζ`. -/
  primes : ∀ β : ℝ, (primes.Bounded β ↔ 1 < β) ∧ (1 < β → ((ThermalFlow.part primes.energy β : ℝ) : ℂ) = riemannZeta β)
  /-- It is the gas of free quanta with the energies `log p`, one for each prime: unique factorisation. -/
  primes_gas : Nonempty (Same (TwoWorlds.gas fun p : Nat.Primes => Real.log (p : ℕ)) FrontPage.primes)
  /-- The quantum lattice of gravity is such a world. It can be warm at every temperature. -/
  lattice : ∀ (T : WaveSystem ℕ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ}, 0 < β → (gravity T n hε).Bounded β
  /-- Its points are independent of each other only without the coupling, at every temperature. -/
  tied : ∀ (T : WaveSystem ℕ) {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ} (hβ : 0 < β),
    TwoWorlds.Apart (N := n + 1) ((gravity T n hε).warm β (gravity_warm T n hε hβ)).mean ↔ ε = 0
  /-- On a space with no edge a source has a field exactly if it sums to zero on each piece. -/
  closed_space : ∀ {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) (c : E → ℝ), (∀ e, 0 ≤ c e) → ∀ s : V → ℝ,
    (∃ f, ClosedSums.fieldOp src tgt c f = s) ↔ ClosedSums.Balanced src tgt {e | 0 < c e} s
  /-- What is known of a state is what a map keeps and what it loses. -/
  information : ∀ {ι α : Type} [Fintype ι] (f : ι → α) {p : ι → ℝ}, (∀ i, 0 ≤ p i) → ShannonGravity.shannon p = CompressionJoin.kept f p + CompressionJoin.lost f p
  /-- Absolute zero is not reached: after any finite number of contacts with warm bodies no level is empty, and its weight is at least a fixed part of what it was. -/
  third_law : type_of% @CascadeBoxes.third_law.{0}
  -- Light and charge
  /-- The electron and light have one action, on the lattice whose sites have 24 ways out. It rests against every change of the electron's field exactly if Dirac's equation holds. -/
  one_action : type_of% @OneLagrangian.dirac_of_action.{0}
  /-- It rests against every change of light's angles exactly if Maxwell's equation holds on every way, with what the electron sends over it as the source. The strength of the charge is put in. -/
  light_on_ways : type_of% @OneLagrangian.maxwell_of_action.{0}
  /-- As the spacing goes to zero that is `∂_ν F_μν = j_μ` up to the strength, with Dirac's current `j`, for every potential with two continuous derivatives. Time is here one of four alike directions. -/
  maxwell : type_of% @OneLagrangian.maxwell
  /-- So charge is kept: where light obeys its equation, as much goes out of a site as comes in. -/
  charge_kept : type_of% @OneLagrangian.charge_kept.{0}
  /-- A charge with the same potential in its action moves by the Lorentz force. -/
  lorentz_force : type_of% @OneLagrangian.lorentz
  /-- And light pays for it: its stress loses what the charge gains. -/
  light_pays : type_of% @OneLagrangian.light_pays
  /-- On a closed lattice light is a sum of standing waves, each turned by the triangles into a multiple of itself. -/
  standing_waves : type_of% @OneLagrangian.standing_waves.{0}
  /-- What light and a current cost together at the least is one term for each of them; so the force between two currents is in the waves that both touch. -/
  force_in_waves : type_of% @OneLagrangian.source_least.{0}
  /-- A charge at rest pushes another by `α q q'/r²`: Coulomb's law, from the action of the charge. -/
  coulomb : type_of% @OneLagrangian.coulomb
  /-- `1/α` is the cost of light: every standing wave costs that times what it has in it, whatever its length, so each holds `α` of it on the mean (`OneLagrangian.holds_eq`). -/
  wave_costs : type_of% @OneLagrangian.wave_costs.{0}
  /-- A cell has twelve contacts, and light that comes in at one and goes out at another makes 144 patterns. The light of the action can carry 137 of them: seven are dark to it, whatever the rule, as long as it treats the contacts alike. -/
  light_carries_137 : type_of% (OneLagrangian.light_137 ℝ)
  /-- If a cell loses no light, what of it goes out, for light that comes in over the twelve contacts alike, adds up to one; so there are 137 ways whose chances add up to one. -/
  no_light_lost : type_of% @OneLagrangian.chances_add_to_one
  /-- The equation for `α` is this: a photon in a cell goes out by one of the 137 ways, each with the chance `α`, or it walks inside on the network at 167 and is back where it was, with `α` for that and for each step; together that is one. That light in a cell does so is a reading, and not proved. -/
  out_or_inside : type_of% @OneLagrangian.out_or_inside
  /-- Among the ways the state with the most room, as a wave has it, gives each the same. -/
  ways_share : type_of% @OneLagrangian.ways_share
  /-- So there is one strength, `1/α = 137.0359991494…`, and with it the action gives Maxwell's equation with `4πα`. The equation is `1/α = 137 + (the steps on the network at 167) + δ`, and `δ` is a hop among the 240 roots of `E₈` times one step of matter's filled sea. What is put in about light and matter stands in the statement of `OneLagrangian.alpha_chain`. The number is between the measured values of 2018 and 2022; which is right is for the measurements. -/
  light_between : type_of% @OneLagrangian.light_between
  /-- And that strength is the chance of giving off light: an electron that is kicked to the rapidity `η` gives off photons by Poisson's law, in the mean `(2α/π)(η coth η − 1)` for each e-fold of frequency, when every wave of light in a box is pushed as Maxwell's equation with `4πα` has it, and the box grows. Put in: that each wave is quantised as an oscillator, that the charge is let go of slowly, and that the light is soft, so that the electron does not recoil. -/
  kicked_light : type_of% @AlphaEmission.alpha_emission
  /-- With `δ` by the eight digits that the thesis solves from its table of corners the same equation gives `137.035999083999997850…`, on the value of 2018. The two part at the third digit of `δ`. -/
  alpha_of_waves : type_of% @OneLagrangian.alpha_of_waves
  /-- On the lattice `E₈` a charge that is whole for all that has no colour comes in thirds, by the colour. -/
  charge_in_thirds : type_of% @FourColours.charge_forced
  /-- And the charges of one family of sixteen on its roots cancel, in the sums that a gauge theory needs, with `3/8` for the weak mixing where the couplings are one. That nature has these sixteen is from experiment. -/
  charges_cancel : type_of% @ThesisCh8.charges_cancel
  /-- Light has no mass exactly if what fills empty space has no charge: for any number of Higgs pairs, the mixture of the weak fields and hypercharge that is light costs nothing if and only if each pair is neutral. That empty space is filled, and with what, is put in. -/
  light_free : type_of% @WeakMasses.light_free_iff.{0}
  -- Gravity
  /-- In four dimensions a law that is a form, turns with the frame and reads the curvature is Einstein's: it is zero exactly if `Ric = c g`. -/
  law_of_gravity : ∀ (i₀ : Fin 4) {Φ : Flux}, IsForm Φ → (∀ M ∈ Lorentz i₀, TurnsForm Φ M) →
    (∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) →
    ∃ c : ℝ, ∀ (g : MetricField 4) (V : Set (Coord 4)) (hV : IsOpen V) (hg : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) →
      ((∀ p, ∀ hp : p ∈ V, ∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) →
        ∀ a (r : Fin 3 → Fin 4), Φ a (fun i => ax (r i)) (cu (lz i₀) (pull P (curv hV hg hp)).1 r) = 0) ↔ IsEinstein g c V)
  /-- For slow bodies in weak fields it is Newton's: each body falls, to first order, as the inverse squares of the others pull it. -/
  newton : type_of% @ShrinkingPair.einstein_gives_the_pull
  /-- And so two bodies go round each other for ever at the distance `r` exactly if `Ω² r³ = m₀ + m₁`: Kepler's third law. -/
  kepler : type_of% @ShrinkingPair.kepler_third
  /-- Matter falls freely because Einstein's equation holds: in a stream without pressure that is its source, each grain's path is a geodesic, exactly and in any dimension. The law of motion is not put in beside the law of gravity. For a smooth stream, and not for a single body. -/
  matter_falls : type_of% @MatterFalls.grain_geodesic
  /-- Gravity's own waves weigh as light does: a plane wave of any strength is empty space exactly if its ground, the wave taken away, solves Einstein's equations with a stream of light of the wave's energy. At every instant, with no mean and no small number. -/
  wave_weighs : type_of% @PairWaves.wave_weighs
  /-- And waves become light: pulses of gravity, crossed one after the other and closer and closer, are empty space between the pulses at every step, and in the limit a space with a stream of light in it, of twice the square of their shear at every place. -/
  waves_become_light : type_of% @PulseRow.pulses_become_light
  /-- A smooth ripple becomes the same light as the pulses. Both are plane waves; that every fast wave does so is not proved here. -/
  same_light : type_of% @PulseRow.same_light
  /-- A universe that is the same everywhere, with radiation in it and a size that never stands still for a while, solves Einstein's equations exactly if its size obeys one equation of the first order: Friedmann's. -/
  universe_grows : type_of% @Friedmann.einstein_iff_turning
  /-- Only in four dimensions can empty space carry a wave while every law that is a form, turns with the frame and reads the curvature has one empty space among those of constant curvature. -/
  four : type_of% @TorsionForms.only_four_lorentz
  /-- Space-time has no torsion where there is no spin: two such laws, one for the directions and one for the planes of the frame, both vanish exactly for Christoffel's connection with `Ric = c g`. -/
  no_torsion : type_of% @TorsionForms.cartan_empty
  /-- And spin turns a universe round: for dust with a spin there is one connection with that torsion, its curvature has a ceiling, and the universe never reaches zero size. -/
  spin_turns : type_of% @TorsionForms.spin_turns
  /-- Dirac's electron has that spin, `½` in every state, so electrons at rest that do not feel each other turn the universe round, with a curvature of at most `48 m²`. -/
  electron_turns : type_of% @TorsionForms.electron_turns
  /-- But one wave of them does not: Dirac's field, the same at every place and held by its own torsion, never stops a universe. -/
  one_wave : type_of% @TorsionForms.field_no_turn
  /-- And packed electrons, each momentum taken once, have a smallest volume too; it is set by Planck's momentum and not by the electron's mass. -/
  packed_turns : type_of% @Pauli.packed_turns
  /-- The turning hole of Kerr is empty space. -/
  hole : ∀ M a : ℝ, IsVacuum (KerrVacuum.kerrCos M a) (KerrVacuum.ansatzDomain a (KerrVacuum.kerrH M))
  /-- At every prime `p`, for every elliptic curve over `𝔽_p`, Frobenius is the horizon of such a hole: in the time `log p/κ` it moves the four dimensions by the spin matrix of an eigenvalue of Frobenius. -/
  hole_of_prime : type_of% @LightVortex.curve_kerr
  /-- Space-time of four dimensions lies in the ten of the lattice `E₈ ⊕ U`, with its own metric, so that nothing is lost: what one ray of light in the four meets fixes every continuous function of the ten, different lattice points have different shadows, and what is light in the ten has a mass in the four. That nature is this shadow is not proved. -/
  shadow : type_of% @LightVortex.the_shadow
  /-- It is forced by what is asked of the charges: whole and even, self-dual, one time, some light, and ten dimensions, the least that is allowed past two (`LightVortex.ten_or_more`). Every such lattice has this shadow. Whether the charges of nature are such a lattice is not proved. -/
  shadow_forced : type_of% @LightVortex.forced_shadow
  /-- On it mass costs energy: for what is light in the ten, the cube of the squared mass of the shadow times the fourth power of its energy is at least a fixed number, so below any energy there is a least mass. -/
  mass_costs_energy : type_of% @LightVortex.least_mass
  /-- A mass as the length of a shadow: on the plane that the step of `E₈` turns, its 240 roots have eight lengths, and the second is `φ` times the first. They are the masses of Zamolodchikov's theory of a magnet, where the ratio was measured; not the masses of the elementary particles. -/
  eight_masses : type_of% @LightVortex.e8_masses ∧ type_of% @LightVortex.golden_mass
  /-- And with a cosmological constant `3k` of either sign the hole of Kerr is still an exact solution. -/
  hole_with_lambda : ∀ M a k : ℝ, IsEinstein (TurningLambda.turning M a k) (3 * k) (TurningLambda.holeDomain M a k)
  /-- Without `Λ` it radiates as a body at the temperature `κ/2π`, `κ` its surface gravity. -/
  hole_is_warm : ∀ {M a : ℝ}, 0 ≤ a → a < M → ∀ {Ω κ : ℝ} {p : Coord 4}, p 1 = rp M a → Real.sin (p 2) ≠ 0 → Horizon.IsHorizonData M a Ω κ p →
    ∀ {om m : ℝ}, 0 < om - m * Ω → ∀ {φ : ℝ → ℂ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ ≠ 0 →
    Tendsto (fun δ => Bogoliubov.occupation (Bogoliubov.toU κ (Bogoliubov.packet φ (om - m * Ω) δ))) (𝓝[>] 0) (𝓝 ((1 / (Real.exp ((om - m * Ω) / (κ / (2 * Real.pi))) - 1) : ℝ) : ℂ))
  /-- It radiates massless quanta of spin one half too, at the same temperature and by Fermi's law, for every frequency. -/
  hole_spin_half : type_of% @Pauli.hole_spin_half
  /-- For the electron its mass drops out there: every wave of Dirac's equation with a mass and a charge becomes, at the horizon, a free wave of a frequency that has the energy, the turning and the charge in it, and not the mass. -/
  electron_at_horizon : type_of% @Pauli.electron_at_horizon
  /-- Empty space that expands at the rate `H` is warm at `H/2π`: what one observer sees of a free field is in heat balance there and at no other temperature, for every mass and dimension. -/
  space_is_warm : type_of% @SphereField.observer_warm
  /-- One number runs through the law of gravity. A law that is a form, turns with the frame and reads the curvature is, with any source, Einstein's equation with one number `Λ`; an observer in its empty space is warm at `T` exactly if `Λ = 12π²T²`; and an `SU(2)` field at rest holds up a universe at rest, by the same law, exactly if `e² = 64π³ G T²` at such a `T`. The field is classical, and `G` and `e` are put in. -/
  one_number : type_of% @OneThread.one_thread
  /-- The source of that law is in the action of the electron, light and the lengths on the 24 ways. For weak fields and long waves, with time as one of four alike directions, the action with the cost of volume `Λ` is at rest against the lengths exactly if the law reads the stress of light with the strength `3κ/2a`; with that strength a universe at rest asks `Λκ = a`. The three strengths are put in, and that the lattice carries that universe is not proved. -/
  action_is_law : type_of% @OneThread.one_action_one_law
  /-- A horizon is a viscous fluid: Raychaudhuri's equation along it is the energy balance of a fluid with shear viscosity `η = 1/16π` and bulk viscosity `ζ = −1/16π` (Damour). -/
  horizon_fluid : type_of% @HorizonFluid.horizon_fluid
  /-- With the entropy a quarter of the area, its shear viscosity over its entropy density is `η/s = 1/4π`. -/
  eta_over_s : type_of% @HorizonFluid.eta_over_s
  -- Quantum gravity
  /-- At one point of space: from Einstein's equations to the Hecke waves, 45 clauses. -/
  one_point : type_of% Root.RootI
  /-- On a circle of points, as `ħ → 0`: the quantum lattice follows every vacuum universe of Gowdy in the table, and only these: all of Einstein's equations. -/
  limit : EinsteinLimit.RootIIVacuum
  /-- With no condition on the momentum, what states of bounded energy follow are exactly the universes of Gowdy with streams of light round the circle. That this light is the energy of the lattice's own ripples is not proved. -/
  limit_with_light : type_of% @RipplesLight.rootII_light
  /-- The same through the walls of the table. -/
  limit_across : UnfoldedOnly.RootIIVacuumUnfolded
  /-- And for universes that lie along a wall, the field equations of the two waves. -/
  limit_along : OnTheWall.RootIIAllWalls
  /-- On the circle of tables only light is left: after `n` steps every table is within `2N‖c‖/√(n + 1)` of the mean of the start, the wave that is the same at every table. -/
  light_is_left : type_of% @StringStitch.light_is_left
  /-- And the string's waves in the expanding Gowdy universe fade as light does, whatever the number of tables and the strength. -/
  string_fades : type_of% @StringStitch.string_fades_as_light
  -- The forces
  /-- The gauge fields of `SU(N)` on the four-dimensional lattice have a mass gap, the same in every large volume, at strong coupling. -/
  gap : (∀ β : ℝ, 0 ≤ β → β ≤ 11 / 25 → TransferOperator.UniformGap 2 β) ∧ (∀ β : ℝ, 0 ≤ β → β < 9 / 40 → TransferOperator.UniformGap 3 β) ∧
    ∀ N : ℕ, 4 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 40 → TransferOperator.UniformGap N β
  /-- And they confine, at strong coupling: a loop costs its area. -/
  confinement : type_of% @CurvatureGap.wilson_loop_area
  /-- A closed slice holds quarks only by multiples of `N`. -/
  colour : type_of% @ClosedSums.su_colour
  /-- The smallest `SU(3)` crystal with flux has a gap in each phase of the centre at every weak coupling: past some `b₀`, one level on top and every other at most `θ` times it, for every `θ > (2 − √3)²`. -/
  crystal_gap : type_of% @CrystalStep.phase_gap
  /-- Gluons are folded light: an `SU(3)` field with a unit of flux has the levels of light on a box three times as wide, the light that adds to nothing over the nine places folded on one. -/
  gluons_fold : type_of% @FoldedLight.folded_light.{0, 0}
  -- The primes
  /-- The four-dimensional shadow of `E₈` counts them: `n` is prime exactly if `240 (n³ + 1)` of its points have the number `2n`, and its zeta function is `ζ(s) ζ(s − 3)` up to a factor. -/
  shadow_primes : type_of% @LightVortex.prime_iff_shell ∧ type_of% @LightVortex.shadow_zeta
  /-- And in real time: in space-time of four dimensions the shadows of the light of energy `n` are massive, all go one way in time, and `n` is prime exactly if they are `240 (n³ + 1)`. -/
  primes_in_time : type_of% @LightVortex.shadows_count_primes
  /-- The zeros of `ζ` are on their line. -/
  zeros : RiemannHypothesis
  /-- They are the tones of the modular surface, halved. -/
  tones : ∀ μ : ℂ, WaveSystem.TrackG2.surface.IsEigen μ ↔ ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ μ = ρ / 2 - 1 / 2

/-! ## What is open -/

namespace Open

/-- **The mass gap at every coupling.** Proved for strong coupling only (`Physics.gap`). -/
def Gap : Prop := ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → TransferOperator.UniformGap N β

/-- **Quantum gravity at a fixed `ħ`**: the points taken to infinity first. Proved for `ħ → 0` with the points (`Physics.limit`). -/
def FixedPlanck : Prop := RootIILimit.RootIIRen

/-- **The momentum constraint along a wall**: what is followed is a vacuum metric, whatever it does at the walls. Proved if it meets them in a null set (`Physics.limit_across`). -/
def MomentumAlong : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → UnfoldedLattice.HU n ≃ₗᵢ[ℂ] UnfoldedLattice.HU n) (N : ℝ → ℕ),
  Root.Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, UnfoldedLattice.IsUnfoldedFlow L (Root.gRen (fun _ _ => 1) ħ) (Root.cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ UnfoldedOnly.EveryVacuumU L f V N ∧
  ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, UnfoldedLattice.HU (N ħ)), (∀ r : Coord 2, r 0 ∈ Set.Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Set.Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
    (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
    UnfoldedOnly.FollowsVacuumU L f V N x P P' τ₀ τ₁ → EinsteinLimit.VacuumPair L P P' {r | r 0 ∈ Set.Ioo τ₀ τ₁}

/-! Open, and with no statement in Lean yet: the gap in the continuum, in the units of nature; quantum gravity for metrics with no symmetry; the gauge fields and matter on a quantum metric. -/

end Open

/-! ## The proofs -/

/-- **Every line of the page is a theorem.** -/
theorem physics : Physics where
  every_world := FrontPage.every_world
  motion := SchrodingerJoin.world_schrodinger
  hopping := @SchrodingerJoin.lattice_follows
  paths := @SchrodingerJoin.all_paths
  fringes r hr a := SchrodingerJoin.seen_two r hr a
  readout W φ i j := SchrodingerJoin.time_reads W φ i j
  slow_electron := @SchrodingerJoin.dirac_to_schrodinger
  two_kinds := Pauli.two_kinds
  exclusion := Pauli.no_two_in_state
  electron_excludes := @Pauli.electron_is_anti
  fermi := @Pauli.shy_filled
  primes := primes_warm
  lattice T n _ hε _ hβ := gravity_warm T n hε hβ
  primes_gas := ⟨TwoWorlds.primes_are_a_gas⟩
  tied T n hn _ hε _ hβ := TwoWorlds.gravity_apart_iff T n hn hε hβ
  closed_space _ _ _ hc s := ClosedSums.field_iff hc s
  information f _ hp := CompressionJoin.shannon_eq_kept_add_lost f hp
  third_law := @CascadeBoxes.third_law
  one_action := @OneLagrangian.dirac_of_action
  light_on_ways := @OneLagrangian.maxwell_of_action
  maxwell := @OneLagrangian.maxwell
  charge_kept := @OneLagrangian.charge_kept
  lorentz_force := @OneLagrangian.lorentz
  light_pays := @OneLagrangian.light_pays
  standing_waves := @OneLagrangian.standing_waves
  force_in_waves := @OneLagrangian.source_least
  coulomb := @OneLagrangian.coulomb
  wave_costs := @OneLagrangian.wave_costs
  light_carries_137 := OneLagrangian.light_137 ℝ
  no_light_lost := @OneLagrangian.chances_add_to_one
  out_or_inside := @OneLagrangian.out_or_inside
  ways_share := @OneLagrangian.ways_share
  light_between := @OneLagrangian.light_between
  kicked_light := @AlphaEmission.alpha_emission
  alpha_of_waves := @OneLagrangian.alpha_of_waves
  charge_in_thirds := @FourColours.charge_forced
  charges_cancel := @ThesisCh8.charges_cancel
  light_free := @WeakMasses.light_free_iff
  law_of_gravity := natural_empty
  newton := @ShrinkingPair.einstein_gives_the_pull
  kepler := @ShrinkingPair.kepler_third
  matter_falls := @MatterFalls.grain_geodesic
  wave_weighs := @PairWaves.wave_weighs
  waves_become_light := @PulseRow.pulses_become_light
  same_light := @PulseRow.same_light
  universe_grows := @Friedmann.einstein_iff_turning
  four := @TorsionForms.only_four_lorentz
  no_torsion := @TorsionForms.cartan_empty
  spin_turns := @TorsionForms.spin_turns
  electron_turns := @TorsionForms.electron_turns
  one_wave := @TorsionForms.field_no_turn
  packed_turns := @Pauli.packed_turns
  hole := KerrVacuum.kerr_isVacuum
  hole_of_prime := @LightVortex.curve_kerr
  shadow := @LightVortex.the_shadow
  shadow_forced := @LightVortex.forced_shadow
  mass_costs_energy := @LightVortex.least_mass
  eight_masses := ⟨@LightVortex.e8_masses, @LightVortex.golden_mass⟩
  hole_with_lambda := TurningLambda.isEinstein_turning
  hole_is_warm := Bogoliubov.hawking_metric
  hole_spin_half := @Pauli.hole_spin_half
  electron_at_horizon := @Pauli.electron_at_horizon
  space_is_warm := @SphereField.observer_warm
  one_number := @OneThread.one_thread
  action_is_law := @OneThread.one_action_one_law
  horizon_fluid := @HorizonFluid.horizon_fluid
  eta_over_s := @HorizonFluid.eta_over_s
  one_point := Root.RootI
  limit := EinsteinLimit.rootIIVacuum
  limit_with_light := @RipplesLight.rootII_light
  limit_across := UnfoldedOnly.rootIIVacuumUnfolded
  limit_along := OnTheWall.rootIIAllWalls
  light_is_left := @StringStitch.light_is_left
  string_fades := @StringStitch.string_fades_as_light
  gap := ⟨fun β h h' => (CurvatureGap.gap_ranges.1 β h h').2, fun β h h' => (CurvatureGap.gap_ranges.2.1 β h h').2, fun N hN β h h' => (CurvatureGap.gap_ranges.2.2 N hN β h h').2⟩
  confinement := @CurvatureGap.wilson_loop_area
  colour := @ClosedSums.su_colour
  crystal_gap := @CrystalStep.phase_gap
  gluons_fold := @FoldedLight.folded_light.{0, 0}
  shadow_primes := ⟨@LightVortex.prime_iff_shell, @LightVortex.shadow_zeta⟩
  primes_in_time := @LightVortex.shadows_count_primes
  zeros := RH.riemann_hypothesis
  tones := WaveSystem.surface_isEigen_iff_zeta

end RH.FrontPage

/-- info: 'RH.FrontPage.physics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RH.FrontPage.physics
