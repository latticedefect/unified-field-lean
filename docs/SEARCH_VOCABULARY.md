# What we have, by every name

A list to look things up in, reviewed against the record and the folders on 2026-12-30. Each entry has the formal name, what it is in plain words, everything else it is called in this tree
(number theory, gravity, gauge theory, ym_gap, the thesis), its formulas and numbers, and the folders it is in. 95 entries; every December folder of `Vendor/Whole` is in at least one.

```sh
sh scripts/search_tree.sh find 'sigma model'  # which entries mention a word
sh scripts/search_tree.sh @points             # show the entry, then search the whole tree for all its names
sh scripts/search_tree.sh @points 'a formula' # the same, with your own words, formulas or numbers added
sh scripts/search_tree.sh @                   # every entry, one line each
```

What is in backticks under an entry is a search pattern. Statuses, proved or open, are in [LIVE_PROOF.md](../LIVE_PROOF.md) §§1–4, not here. A new name for something goes into its entry.

## The same thing under two formal names

Each line is a theorem: the two are one object, or one statement.

| formal name | formal name, elsewhere | in plain words | theorem |
|---|---|---|---|
| Frobenius roots of the Hecke polynomial `X² − λX + q` | the two horizons of a Kerr hole, `M = λ/4`, `a = √q/2`; of an anti-de Sitter hole in every dimension | two numbers whose product is the prime | `RH.HorizonHecke.horizon_is_hecke_factor` |
| Ramanujan–Petersson conjecture for Maass forms | every state above the vacuum is past extremal: no two horizons | everything but the uniform state shrinks as fast as it can | `RH.PastExtremal.rp_iff_root` |
| zero mode of a closed harmonic string of coupled tables | kernel of the network's Wilson term, `only_light` | light: the wave that is the same at every place | `RH.GravityLaw.FreeString.light_on_tables` |
| semiclassical limit of a lattice quantum sigma model into the modular table | Einstein's vacuum equations for the Gowdy space-times | with Planck's constant small the quantum circle of tables can move along every solution of Einstein's equations, on a number of points that is a power of `1/ħ` | `RH.GravityLaw.EinsteinLimit.einstein_limit_rate`, `einstein_limit`; both directions, `rootIIJoint`; with the momentum constraint, `rootIIVacuum` |
| mass gap of 4D lattice Yang–Mills | the same statement, in its strict form | the same thing, for the strong force | `RH.PastExtremal.uniformGap_iff_root` |
| Hecke operator `T_p` | sum over the degree-`p` covers of a solution of Einstein's equations | visit each neighbour and add up | `RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp` |
| Kneser's `p`-neighbour of a lattice | Lorentz boost of rapidity `log p` | a step at a prime is a change of speed | `RH.D16Rung.map_nbrIso` |
| Néron–Severi lattice `I_{1,9}` of the rational elliptic surface, shifted by half the canonical class | the lattice of the `(2, 3, 7)` star and the M-theory walls, `U ⊕ E₈` | the surface seen from half a fibre away; its sections are light there, one at each point of `E₈` | `RH.HalfFibre.star_class`, `walls_class`, `half_fibre` |
| fundamental theorem of arithmetic; Doppler factor `(1 + v)/(1 − v)`; relativistic velocity addition | the speed `(n − 1)/(n + 1)` of a number, `velocity n 1` | every rational speed is one list of prime boosts; `φ` is the one more boost of `ℚ(√5)` | `RH.PrimeSpeeds.rational_speed`, `prime_speeds`, `recoil`, `Golden.golden_speed` |
| drift, escape rate or speed of the random walk on a regular tree; net forward flow; twin primes round 6 and 12 | `q/(q + 1) − 1/(q + 1) = (q − 1)/(q + 1)` | forward less back; the crystal's `5/7`, `11/13` and `5/6` | `RH.PrimeSpeeds.Crystal.crystal_flow`, `twin_speeds`, `walk_speed`, `crystal_stops` |
| random walk driven by `T_p/(p + 1)`; expansion of `T_pⁿ` in Hecke spheres; spectral radius `2√q/(q + 1)` of the regular tree | `√(1 − v²)` at the walk's speed `v = (q − 1)/(q + 1)` | Ramanujan's bound is the time dilation of the speed at which Hecke's operator walks away | `RH.PrimeSpeeds.Network.hecke_walk`, `hecke_speed`, `ramanujan_iff_dilation`, `tree_speed` |
| Liouville's function, `Σ λ(n) n^(−s) = ζ(2s)/ζ(s)`; mean of `(−1)^Ω(n)` for the zeta distribution; Fresnel reflection at normal incidence; polarisation of a two-level system | the product of the primes' speeds, `∏_p (p^s − 1)/(p^s + 1)` | even less odd: seven tenths of the numbers, at the weight `1/n²`, have an even number of prime factors | `RH.PrimeSpeeds.Parity.speeds_are_parity`, `seven_tenths`, `balance`, `mirror`, `two_states` |
| summatory Liouville function `L(x) = Σ_{n≤x} λ(n)`; Landau's `L(x) = O(x^{½+ε})` on RH; `λ = Σ_{d²∣n} μ(n/d²)`; Pólya's conjecture | even less odd up to `N`, no weight | half the whole numbers have an even number of prime factors, with the primes' square root | `RH.PrimeSpeeds.Count.count_sqrt`, `half`, `L_eq`, `sq_square` |
| coordination shell of fcc along `[111]` (3 + 6 + 3) and `[001]` (4 + 4 + 4); centrosymmetry; spacetime diode; 6 + 1 cascade; net forward flow `5/7` | the crystal's steps ahead, across and behind an axis | no axis gives six ahead and one behind; six to one is the geometry of no closed loop | `RH.PrimeSpeeds.Diode.no_diode`, `no_six_one`, `time_axis`, `across_hexagon`, `first_shell`, `second_shell`, `six_one_on_a_tree` |
| axial versus polar vector; gravitomagnetic dipole; equatorial symmetry of Kerr; biased random walk, drift under a potential slope | a spin is a hand and a push is a direction: only the push tells ahead from behind | the chain's six to one is a push with Doppler factor six | `RH.PrimeSpeeds.Diode.spin_even`, `no_drift`, `push_drifts`, `six_one_push`, `kerr_up_down`, `kerr_hand`, `push_is_boost` |
| canonical form of a segment, `⟨ab⟩/(⟨Ya⟩⟨Yb⟩)`; the amplituhedron `k = 1`, `m = 1`, `n = 2`; dlog form; Cayley transform | the segment between the two light rays, brackets `1 ± v` | positivity is slower than light, the canonical coordinate is twice the rapidity | `RH.PrimeSpeeds.Segment.brackets`, `positive_iff`, `canonical_form`, `canonical_coordinate`, `prime_coordinates` |
| moments of a regular polygon; isotropy of a lattice Laplacian to order `n − 1`; crystallographic restriction; centrosymmetry; Taylor expansion of lattice hopping | the `n`-fold star's moments `Σ_j cos(θ + 2πj/n)^k` | square and hexagon never tell ahead from behind, the pentagon does at the fifth order | `RH.PrimeSpeeds.Star.mom_eq`, `even_circle`, `odd_vanish`, `odd_first`, `square_hexagon`, `pentagon`, `pentagon_sides` |
| elementary symmetric polynomials of `p^{−s}`; exterior powers of a torus element; Euler product as a Grassmann determinant; Möbius sign as the parity of a level | the even and odd levels `Gr(k, S)` of the primes' Grassmannian | the product of the primes' speeds is the speed of even levels over odd | `RH.PrimeSpeeds.Levels.all_levels`, `even_sub_odd`, `even_add_odd`, `speeds_levels`, `levels_two_fifths` |
| functional equation, `s ↦ 1 − s` | exchange of a hole's two horizons; the universe's two sheets | swap the two sides | `RH.InversionPath.kerr_inversion` |
| trivial eigenvalue `q + 1` | Hawking–Page point; the vacuum's boost | the uniform state | `RH.HorizonHecke.hawkingPage_is_vacuum_boost` |
| band between Ramanujan's bound and the trivial eigenvalue | hysteresis band of a black hole in anti-de Sitter space | where a hole remembers its phase | `RH.Hysteresis.band_eq` |
| time share times rapidity, `exp(s · η)` (a root's share of a projection times the projection's rapidity) | the exponent version's root `ℓ^ρ` of the pair `q^β + q^{1−β}` (`pairSum`) | the exponent multiplies the rung `log ℓ` | `RH.ThesisCh7.top_over_higgs` |
| Higgs mass `4 − a²/q` of a Frobenius turn on the `SU(2)` torus | four times the lowest value of the Satake pair's factor `1 − at + qt²` | how near the pair comes to condensing | `RH.ThesisCh7.higgs_four_depth` |
| the photon's pair, trace `q + 1` | the exponent version's pair at `β = 0` | as far off the line as a pair goes | `RH.ThesisCh7.photon_is_pair` |
| Satake angle under Ramanujan's bound | imaginary chemical potential | a wave's angle is the price of its charge | `RH.ChemicalPotential.ramanujan_iff_imaginary` |
| nontrivial zeros of `ζ` | Lax–Phillips resonances of the modular surface, `ρ/2 − ½` | the tones of the surface | `RH.WaveSystem.surface_isEigen_iff_zeta` |
| nontrivial zeros of `ζ` | eigenvalues of a self-adjoint operator (Hilbert–Pólya) | the notes of an instrument | `RH.SyntheticRR.zeros_iff_eigenvalue_sac` |
| `Γ(s) ζ(2s)` | area transform of 2D Yang–Mills on a torus | a flat sheet of force, summed over its area, is zeta | `RH.YangMillsTheta.mellin_ymTorus` |
| root number of an elliptic curve | parity of its Mordell–Weil rank | the sign counts the points, up to evenness | `RH.DensityFunctional.sign_eq_neg_one_pow_rank` |
| Mordell–Weil rank | residue of the excess of the primes' densities (Hohenberg–Kohn) | the rank is read off the densities | `RH.DensityFunctional.rank_density_curve_unconditional` |
| Frey curve | quotient of the time torus of Boyle and Turok's universe by its two sheets | the curve of a sum is a universe folded in half | `RH.InversionPath.frey_is_sheet_quotient` |
| Rademacher function of a modular geodesic | linking number of the billiard's cycle with the trefoil | a closed bounce is a knot | `RH.GhysLink.ghys` |
| Einstein's vacuum equations for Bianchi IX | Ricci flow of its space, in imaginary time | one force, two laws | `RH.HalphenFlow.one_force_two_laws` |
| Einstein's equations for Bianchi IX with a perfect fluid and `Λ` | the flow of its space with the same source | one force, two laws, with matter; rates of the flow are squares of rates of gravity | `RH.MatterFlow.one_force_with_matter`, `square_of_the_rate` |
| tennis racket in free fall; rigid body in a gravitational field; supersingular Frobenius as a half-turn | a falling body that turns as one piece is Euler's top, all of them and no others | gravity does not touch the flip; with the trace 0 Frobenius is the flip times light's stretch | `RH.PairWaves.falls_iff`, `falling_racket`, `falling_read`, `frobenius_turns_over` |
| Euler's equations of a free top (tennis racket theorem, Dzhanibekov effect) | even motion on the Frey curve of `A + B = C`, one term to each axis | a spinning body walks round a curve; the axis that flips is the one where the curve crosses itself | `RH.SpinningTop.on_curve`, `moves_evenly`, `split_iff_unstable` |
| stability of a steady spin of a top | sign of Frobenius at a node, at the primes `ℓ ≡ −1 (mod 4N)` | Frobenius knows which axis flips | `RH.SpinningTop.frobenius_reads_stability` |
| Euler factor of a moving top at a prime dividing `off` of an axis | `1 − (reading·mo/p) X`, `reading` the class of the growth rate, `mo` the squared angular momentum | a prime reads the flip only where it sees the spin as steady | `RH.SpinningTop.factor_mid`, `factor_mid_steady`, `factor_mid_moving`, `racket_in_factors` |
| rational states of a free top with given energy and angular momentum | a coset of `2E(ℚ)` on the Frey curve of the level (the `x − T` descent class of the spin) | one rational spin of infinite order gives infinitely many: its odd multiples | `RH.SpinningTop.rational_spins`, `infinitely_many_spins`, `descent_root`, `level_line` |
| the motion covers its polhode; the level of a free top is two loops | an elliptic rotation `y = y₀ cos θ + p z₀ sin θ` by an angle that grows without bound reaches its whole ellipse | the spinning body passes through every state of its energy and angular momentum, up to a half-turn | `RH.SpinningTop.motion_reaches`, `Motion.angle`, `ellipse_reach`, `motion_meets_partners` |
| Ramanujan's circle and the racket's handle | `|α| = √p` for the moving body; the split node `ℝˣ` (a line of boosts) at the middle axis, the non-split node (a circle in `ℂ`) at the stable axes | the circle is Ramanujan, off the line is the handle | `RH.SpinningTop.circle_and_handle`, `real_node_circle`, `uIn_norm_one` |
| the racket's handle against a moving body's Frobenius | the gap `(ℓ + 1) − λ = 2√ℓ(cosh η − cos θ) ≥ (√ℓ − 1)²` between a boost and a rotation (`RH.BoostRotation.gap_eq`, `gap_ge`) | the handle is the vacuum, the moving body is matter, and their lag is the strong-coupling gap | `RH.SpinningTop.handle_gap` |
| the racket's handle as a black hole | the Kerr hole of the prime, `M = (ℓ + 1)/4`, `a = √ℓ/2`, horizons `ℓ/2`, `½`; the moving body is the Poisson angle `θ` with denominator `M − a cos θ` | the handle is the hole's horizons; the gap is at least the mass above extremality | `RH.SpinningTop.handle_is_kerr` |
| the holes of a cycle of the billiard (periodic row, quadratic irrational `u`) | primes dividing values of the cycle's binary quadratic form `F_M`, discriminant `(a + d)² − 4 det M` | cycles, quadratic form classes and the holes of primes are one bookkeeping | `RH.SpinningTop.cycle_holes`, `hole_divides_form`, `epoch_handle_dvr` |
| the Frey or epoch curve of a Collatz cycle's triple `3^m + (2^K − 3^m) = 2^K` | the epoch `u = (2^K − 3^m)/3^m`, `1 + u = e^Λ`: split at `2`, `(−1/ℓ)` at the gap's primes, `3` by the parity of `m` | a Collatz cycle is an epoch whose heat is `e^Λ` | `RH.SpinningTop.collatz_two`, `collatz_parity`, `collatz_heat` |
| the qubit of the tennis racket; Pauli group; stabilizer state; Klein four-group; 2-torsion of the curve; binary tetrahedral group; Hurwitz units of the racket | half-turns = `X, Y, Z` = `T₁, T₂, T₃`; commutator = `sympForm`; Lagrangian lines = stabilizer states = `{0, T_i}`; half-turns + cycle of axes = the 24 Hurwitz units, the node at `2`; `H` = OpenAI's code transform, the twist by `−1` on the curve | the racket is a qubit; the racket's qubit is the node at `2` | `RH.SpinningTop.Qubit.two_torsion_toPt`, `pauli_comm_symp`, `lagrangian_iff`, `hurwitz_from_racket`, `code_is_racket_hadamard`, `flip_equation` |
| OpenAI's circuit of the rank proof; four-square blocks; Lagrange's four squares as quaternion norm; Euler's four-square identity; orbit of a circuit | a four-square block is a quaternion; an orthogonal turn of the blocks keeps the Gram; the racket's turns carry circuits to circuits | the freedom in OpenAI's circuits is the racket's qubit | `RH.SpinningTop.Qubit.circuit_turn`, `racket_turns_circuits`, `gram_turn`, `lmat_euler`, `OAI.NumberTheory.RankCircuits.Spectral.Exterior.circuit` |
| the price of the racket's gates; two coupled rackets; controlled half-turn; entangling two tops | one racket is free in the circuits' price; the controlled NOT is the controlled half-turn; a Bell pair of rackets costs exactly one wire | coupling is what costs | `RH.SpinningTop.Qubit.racket_circuit_free`, `racket_no_bell`, `cnot_is_controlled_halfTurn`, `two_rackets_bell`, `RH.CircuitPrice.bell_attains` |
| coupling of two tops; spin–spin coupling; Ising coupling `Z ⊗ Z`; controlled half-turn from mechanics; Lee–Yang for two spins as a Boltzmann operator; imaginary-time gate | each top turns about the axis at the rate of the other's spin; a quarter period gives the controlled half-turn; `e^{βJ Z⊗Z}` is Lee–Yang's two-spin model at real `β` and the gate at imaginary `β` | the entangling gate is the Ising coupling at imaginary temperature | `RH.SpinningTop.Qubit.coupled_controlled_halfTurn`, `ising_quarter`, `ising_two_spins`, `coupled_leeYang`, `boltzmann_imaginary` |
| coupled tops with unequal moments; symmetric tops coupled; the racket's flip reverses the coupling | free precession is a common turn; the flip of an end axis reverses the third spin and the coupling's sign | the racket's flip is the control, applied to itself | `RH.SpinningTop.Qubit.axisym_controlled_halfTurn`, `flip_reverses_coupling`, `energy_const`, `free_is_motion` |
| two coupled rackets; gyrostat; rotor term; stabilising the intermediate axis; stopping the Dzhanibekov flip by coupling | the partner is a rotor along the coupled axis; past `λ s' > (p − r) s` the middle axis is linearly stable; two rackets stop each other's flip | coupling stops the flip | `RH.SpinningTop.Qubit.partner_stops_flip`, `mutual_stop`, `partner_on_axis`, `lin_bounded`, `lin_grows` |
| energy–Casimir function of the racket; Lyapunov function; nonlinear stability of the middle axis; Arnold's energy–Casimir method | `V = −E + ((r+k)/2)C − ½ks²` is conserved and definite past the threshold | the Casimir stops the flip for good | `RH.SpinningTop.Qubit.lyapunov_conserved`, `casimir_stops_flip`, `casimir_stable`, `racket_in_field_stable`, `gyrostat_casimir` |
| what a bounce near the bang does to the primes | `u ↦ u − 1` on `y² = x(x − 1)(x + u)`: the split nodes (handles, Kerr holes of `ℓ`) move from the primes of `P + Q` to those of `P` | each bounce closes some holes and opens others | `RH.SpinningTop.bounce_moves_holes` |
| the bounce at the end of an era (`u ↦ 1/(u − 1)`, `P/Q ↦ Q/(P − Q)`) | the cusps of the old denominator `Q` become nodes and the primes of `P − Q` become the new cusps | at an era's end the cusps and the nodes swap | `RH.SpinningTop.era_end_moves_holes` |
| additive reduction of the epoch curve at an odd power of the denominator | Euler factor `1`, `a_ℓ = 0`: the rescaled Frey model `y² = x(x − ℓ^{2k+2})(x + ℓb)` with `c₄ = ℓ² ε` is minimal | the cusps of the bounces | `RH.SpinningTop.epoch_ap_odd`, `economical_of_c₄` |
| the epoch curve at the prime `2`; Frey's condition `16 ∣ b` | for `P`, `Q` odd it depends on `v₂(P + Q)`: `≤ 3` additive, `4` good (`a₂ = −1`), `≥ 5` split (`a₂ = 1`) | the bounce's sum `P + Q` decides the prime `2` | `RH.SpinningTop.two_odd`, `two_P_even`, `semistable_model` |
| minimal Weierstrass model at `2`; Kraus's congruence | `c₄ = 64·unit` is minimal (`c₄ ≢ 4 mod 8` for integral models); `c₄ = 16·unit` with `c₆/64 ≡ 1 (mod 4)` is minimal (`c₆ ≡ 3 mod 4` when `c₄` is a unit) | no smaller model at `2` | `RH.SpinningTop.econ_c4_64`, `econ_kraus`, `kraus_c₆`, `c4_ne_four` |
| local root number at `2` of the epoch curve; PARI's `w₂E` | `−a₂` at the multiplicative epochs, `1` at the good ones (proved against the table); PARI's value at the additive ones | `w₂ = −a₂` at `2` too | `RH.SpinningTop.w₂E_mult`, `w₂E_good`, `w₂L`, `EpochRootSignTwo` |
| local root number at `2` at the additive classes (Rizzo's tables) | the rule `w₂A` in `v₂` and odd parts mod `8`, with `χ(n) = (−1/n)`; with `w₂R` the whole factor at `2` in words | PARI's digit string replaced by a rule | `RH.SpinningTop.w₂A`, `w₂R`, `EpochRootSignRule` |
| bounce of vacuum Bianchi II, one Kasner epoch into the next | separatrix of the free top, from one spin about the middle axis to the opposite one | a bounce near the bang is a racket's flip | `RH.SpinningTop.bounce_is_flip` |
| velocity of a Kasner epoch, null for the DeWitt form | square of a real spinor: `s₀ + s₁ + s₂ = 0`, `vᵢ = −sⱼ sₖ` | an epoch is a sum of three numbers that is zero | `RH.SpinningTop.null_root` |
| reflection of the closed universe in a wall, the bounce | reversing the sign of one of the two numbers of that wall | a bounce is a sign | `RH.SpinningTop.flip_is_sign` |
| row of bounces of the closed universe; the BKL map | Euclid's algorithm; the squares cut from a rectangle | each bounce cuts the largest square off a rectangle | `RH.SpinningTop.squares_fill`, `euc_bkl` |
| a bounce of the closed universe, `u ↦ u − 1` | Penrose's crossover `u ↦ −1/u` (or the sheet swap `u ↦ −u`) followed by a quadratic twist of the epoch's curve | the next epoch has the `j` of the current one moved by Penrose's map | `RH.SpinningTop.bounce_crossover`, `bounce_sheet`, `penrose_j` |
| the epoch's curve `y² = x(x − 1)(x + u)` in units of `Q` | the Frey curve `y² = x(x − Q)(x + P)` of the root, `u = P/Q` | changing the dimension is a twist | `RH.SpinningTop.dimension_twist` |
| change of rank parity across a bounce | signs of the nodes closed and opened, `(−1/p)` at the kept number's primes, a factor at 2 | a bounce flips the rank's parity by what it does to the nodes | `RH.SpinningTop.bounce_parity`, `bounce_nodes` |
| the epoch's curve `y² = x(x − 1)(x + P/Q)` | the Frey curve of `Q² + PQ`, the twist by `Q` of the root's curve; additive at the primes of `Q` | in units of `Q` the epoch is a sum | `RH.SpinningTop.epoch_model`, `epoch_cusp` |
| rank parity of the epoch's curve across a bounce inside an era | `∏_{p∣P}(−1/p) · (−1)^{#p∣P+Q} · ∏_{p∣P−Q}(−(−1/p))` times a factor at 2; the primes of `Q` cancel | the bounce changes the parity by counting primes and their classes mod 4 | `RH.SpinningTop.inside_era_parity`, `inside_era_signs` |
| rank parity of a rational epoch of the closed universe | product of the bounce factors along its row, down to the Schwarzschild epoch | the parity is read off the continued fraction, one bounce at a time | `RH.SpinningTop.row_parity` |
| parity sequence along an era of step `Q` | two-point correlation `f(n) g(n + Q)` of multiplicative functions along a progression (Chowla at shift `Q`) | an era is a Chowla sum | `RH.SpinningTop.era_sequence`, `integer_parity` |
| twin Frey curve `y² = x(x − n)(x + 2)` twisted by `−2` | the epoch curve of the closed universe at `u = n/2` | twin primes live on the eras of step 2 | `RH.SpinningTop.twin_is_epoch`, `twin_parity_epoch`, `twin_parity_epoch_rank` |
| `TwinParityZ`, `(1/x) Σ μ(m² − 1) → 0` (two-point Chowla for `μ`, the parity input of twin primes) | the rank signs of the epochs at `u = n/2` of the closed universe average to `0` | twin primes need the epochs near the bang to have even rank as often as odd | `RH.SpinningTop.twinParityZ_iff_epochs` |
| `μ(m² − 1)` as a rank parity | `−(−1)^rank` of the epoch `y² = x(x − 1)(x + (m − 1)/2)`, given `EpochRootSign`; the sign at `2` is `χ₄(n)` and cancels | twin primes need the epochs near the bang at `u = n/2` to have even rank half the time | `RH.SpinningTop.moebius_eq_rank`, `twinParityZ_iff_rank_parity` |
| `a_p` of the Euler factor at a node (Mathlib's `localPolynomial = 1 − a_p X`, OpenAI's `localFactor`) | the node's sign: split `+1`, non-split `−1`; `(−1/p)` and `+1` at the epoch curve's nodes | the `a_p` in `w_p = −a_p` is the tangent split at the node | `RH.SpinningTop.frey_ap`, `epoch_ap`, `apAt` |
| Regge's equation of a link, on the lattice with 24 neighbours | one sum over 29 lengths, `wayCurv`; Einstein's weak equation | what the angles are missing is a sum of lengths | `RH.WaysJoins.regge_is_wayCurv` |
| the 24 links of that lattice | Frobenius of the supersingular curve at 2, with its 24 symmetries | each step is a squaring | `RH.WaysJoins.ways_are_frobenius` |
| first anisotropy of the Hurwitz lattice, in the sixth power | Hecke eigenvalue of the newform of weight 8, level 2 | how far a star of steps is from round is a trace of Frobenius | `RH.WaysJoins.departure_is_frobenius` |
| birefringence of gravitational waves on the lattice, `|a⁸ + 14 a⁴b⁴ + b⁸|/12` | the octahedral invariant of degree 8; Hecke eigenvalue of the newform of weight 10, level 2 | the two shapes of a gravitational wave part by one form | `RH.WaysJoins.waves_part`, `RH.WaysJoins.eighth_eigenform` |
| linearised vacuum equation on the 16-cells of the D₄ lattice | the walk by Hurwitz's 24 units: `8 E + Σ E = 0` | the strain of a cell is minus an eighth of the sum of its neighbours' | `RH.WaysJoins.strain_law` |
| splitting of a gravitational wave on the rung of norm `m` | coefficient of `η(2z)¹²`, the newform 4.6.a.a; trace of Frobenius at a prime | the split is Frobenius round its circle, seen from the side | `RH.WaysJoins.rung_split`, `rung_theta`, `rung_eigenform`, `split_is_frobenius` |
| every linear wave that strains a cell is `e^(−at)` times a turn, `a` real and not 0 | turn in space, boost in time; growing and decaying pair | it spins but either grows or decays; the wave is the medium | `RH.WaysJoins.spins_and_grows`, `grows_and_decays`, `boost_and_turn`; the rule itself `RH.OneRule.turn`, `boost` |
| product of Jacobi's three theta functions to the fourth power | the numbers of the rungs; its square is Ramanujan's `Δ` | the rungs two by two are Ramanujan's numbers | `RH.WaysJoins.rung_tau` |
| exact gravitational wave: pp-wave, Brinkmann metric, plane-fronted wave; Gowdy space-times | wave map into the half plane; Kerr–Schild metric with a constant null direction (`□H = 0`) | empty space rippling, not only weakly | `RH.GravityLaw.Gowdy.wavy_isVacuum`, `RH.GravityLaw.EinsteinLimit.everyVacuum_rate`, `RH.GravityLaw.MyersPerryVacuum.ricci_ks_eq_zero`; weak: `planeWave_vacuum_iff` |
| work identity (Jarzynski equality), second law for a driven system, Bogoliubov's inequality for the free energy | mean of `e^{−W/ϑ}` `=` ratio of partition functions, from the sum rule of a unitary | what the evolution really does, averaged once, gives the free energy of a state it never reaches | `RH.LatticeWork.work_identity`, `gowdy_work_identity`, `gowdy_second_law`; entropy does not fall: `gowdy_entropy_rises`; lowest state: `RH.GravityLaw.RootIILimit.heat_ceiling` |
| time crystal; discrete self-similarity of a Gowdy space-time; light cone of the Gowdy metric; primon gas as the closing of the cone | the cover of degree `N` is the same metric `log N` later; `cone(τ + log N) = cone/N`; weight `N^{−β}` of the state `N` | one clock: crystal, gravity's cone, primes and work | `RH.LatticeWork.one_clock`, `gas_is_cone`, `work_follows_cone`; `RH.GravityLaw.HoleLattice.cone_touch`, `coupling_touch`; spinning hole: `RH.AbcStacking.time_crystal`, `generator_null_iff` |
| Lorentz boost of the celestial sphere (Penrose, Terrell); dilation of conformal time; Fricke involution of level `N` | the long-wave step of the Gowdy lattice, `diag(e^{−t/2}, e^{t/2})` | the sky closes as gravity's light cone does | `RH.LatticeWork.step_is_boost`, `sky_follows_cone`, `penrose_clock`; `RH.PenroseSky.boost_sky`, `RH.LongWaveFricke.longBench` |
| transitivity of `SL₂(ℤ)` on the `p + 1` sublattices of index `p`; uniqueness of the Hecke operator `T_p`; invariance under large diffeomorphisms of the torus | why gravity adds up the covers | forgetting the labels is adding | `RH.LatticeWork.weights_equal`, `hecke_forced`, `gravity_forces_hecke`; `RH.HeckeUnfolded.heckeDiag_covers` |
| Killing fields of a Gowdy metric with coefficients that depend on the point; global large diffeomorphisms | one set of labels for the whole of space | the axes of the torus are the same everywhere | `RH.LatticeWork.axes_fixed`, `labels_fixed`, `space_forces_hecke`; `RH.GravityLaw.UnfoldedLattice` |
| classical limit of the quantised Gowdy wave map on the unfolded lattice; coherent state glued over `PGL₂(ℤ)` | Root II across the walls; a universe that crosses a wall is followed | the walls are marks of the labels | `RH.GravityLaw.UnfoldedLimit.everySolutionU`, `unfolded_follows`, `moves_of_inTable`, `wavy_followed`, `no_return` |
| second half of Root II on the unfolded lattice; wave map equation from conserved currents by resolvent smoothing | what the quantum lattice follows across the walls solves Einstein's equations | smoothing without eigenvectors; the energy falls along the evolution | `RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, `onlySolutionsU`, `everyFollowedU`, `OffWalls`, `wavy_both`, `tested`, `FSys.IsSol.form_falls`, `exists_falling_flow` |
| momentum constraint, total momentum, level matching on the unfolded lattice; lower semicontinuity of energy and momentum | all of Einstein's vacuum equations across the walls | with the waves' energy and no momentum the quantum lattice follows vacuum universes and nothing else, through any walls | `RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, `onlyVacuumU`, `everyVacuumU`, `mom_limit`, `lower_full`, `momU`, `square`, `mean_limit`, `first_law`, `ThinWalls`, `wavy_vacuum_both` |
| polarised Gowdy metrics, totally geodesic wall, mirror-odd states | universes that lie on a wall | a wall is a straight line: the fields see the motion along it, and no other is possible | `RH.GravityLaw.OnTheWall.onlySolutionsAll`, `rootIIAllWalls`, `polarised_followed`, `polarised_wave`, `polarised_both`, `wavy_on_wall`, `lawW`, `weak_wave` |
| degenerate levels, stationary coherence; generalised Gibbs state; converse of the first law; Hodge form of Einstein's equation | steady but not warm; a temperature for each prime; the entropy is a quarter of the area; a plane and the plane across from it | gravity's levels come in twins and the primes' do not | `RH.LeadJoins.counts_iff`, `primes_counted`, `twins_infinite`, `gravity_not_counted`, `primes_settled`, `sums_settled`, `entropy_forced`, `entropy_quarter`, `across_iff`, `planes_across` |
| compression of a black hole, source coding, chain rule for Shannon entropy, conditional entropy, lossy map; gauge labels and links | squeezing a hole shortens its code; what the points of space forget | one factor on the area and on the information; one common label is free to forget | `RH.CompressionJoin.squeeze_bounds`, `squeeze_loses`, `closed_floor`, `shannon_eq_kept_add_lost`, `lost_eq_zero_iff`, `uniform_labels`, `gravity_labels`, `links_carry` |
| Householder reflection in the all-ones vector, half-spin glue, D₈⁺ | the mirror of the average; why eight | a mirror that swaps time with the centre of the star and leaves one sign alone | `RH.EightReflection.keeps_iff`, `ones_root`, `split_ip`, `split_frame`, `split_mirror`, `mirror_time`, `mirror_leaves`, `same_four`; from a finite return: `return_divides`, `pair_returns_iff`, `one_never` |
| Poincaré recurrence, almost periodic functions, no equilibration for discrete spectrum | a closed world never settles; forgetting is leaking | everything measured comes back; only an open surface forgets | `RH.CascadeScout.mean_returns`, `settles_iff`, `gravity_never_warms`, `gravity_no_second_law`, `zeta_returns`, `zeta_no_limit`, `surface_forgets` |
| Fredholm alternative for a graph Laplacian, Gauss's law on a compact space, N-ality, neutrality of a closed universe | what a closed space cannot hold | charge, colour and momentum round the circle sum to zero, one law | `RH.ClosedSums.current_iff`, `field_iff`, `no_lone_source`, `source_167`, `su_colour`, `no_electron_alone`, `momentum_closes`, `lambda_unique` |
| Lovelock's theorem in four dimensions, natural tensors, O(p,q)-equivariant maps, Weyl's invariant theory | Einstein's equation from symmetry | a law that is a form and turns with the frame | `RH.FromSymmetry.natural_einstein`, `natural_empty`, `two_numbers`, `covariant_three_numbers`, `empty_is_einstein`, `form_affine`, `flux_across`; also `RH.GravityLaw` `only_four_all` |
| cosmological constant as the one constant of a natural law, Gibbons–Hawking temperature, Einstein–Yang–Mills static universe | one number through gravity, heat and a field | `Λ = 12π²T²`, `e² = 64π³ G T²` | `RH.OneThread.Number`, `exists_number`, `number_unique`, `every_number`, `Obeys`, `heat_iff`, `Holds`, `rest_is_heat`, `one_thread`, `quantum_follows_law`; with the action of `RH.OneAction`: `any_signs`, `wholeWith`, `lengths_with_number`, `action_is_law`, `rest_in_action` (`Λκ = a`), `one_action_one_law` (`Jan01/OneThread`) |
| geodesic motion from conservation, Einstein–Grommer, relativistic Euler equation, universality of free fall | matter falls freely because gravity's equation holds | each grain of dust, each ray of light, and a small body with a field of its own | `RH.MatterFalls.stream_div`, `dust_falls`, `grain_geodesic`, `light_goes_straight`, `pressure_pushes`, `weigh_alike`, `law_falls`, `RH.PairWaves.body_falls`, `body_geodesic` |
| Tolman–Oppenheimer–Volkoff equation, interior Schwarzschild mass function, gravitational binding energy | a star: what is inside it, and why it needs pressure | the parts weigh more than the star | `RH.MatterFalls.star_ricci`, `star_iff`, `mass_grows`, `balance`, `star_mass`, `lighter`, `no_dust_star` |
| reconstruction of the scalar potential, quintessence, null energy condition for FLRW | a scalar field that holds up a universe | it fits almost any, so it says nothing | `RH.MatterFalls.carries_iff`, `gather_nonneg`, `every_universe`, `scalar_wave` |
| Glashow–Weinberg–Salam masses, `ρ = 1`, Weinberg angle, massless photon | light is free exactly if empty space is neutral | `m_W² = m_Z² cos²θ`, `⅝` where the couplings are one | `RH.WeakMasses.light_free_iff`, `masses`, `only_light`, `ratio`, `ratio_one_coupling`, `e8_neutral` |
| Lovelock's theorem in every dimension, Gauss–Bonnet, parity-odd Chern–Simons-like currents | every law that is a form and turns | why four, from symmetry alone | `RH.TorsionForms.form_resp`, `lovelock`, `mirrors_needed`, `only_four_lorentz`; `RH.CascadeBoxes.only_four_all` |
| Kerr–de Sitter and Kerr–anti-de Sitter metrics, Carter's metric, cosmological horizon, area product formula | the turning hole with `Λ` | four horizons share one fixed entropy | `RH.TurningLambda.isEinstein_turning`, `turning_kerr`, `three_horizons_iff`, `first_law`, `sum_entropies`, `product_entropies`, `reads_both`; without spin `RH.DeSitterHole.isEinstein_hole`, `RH.OneConstant.two_entropies` |
| Osterwalder–Schrader reconstruction on the sphere, Gibbons–Hawking effect for a free field, Widder's theorem, geodesic observer | what one observer sees of the field on the sphere | the mirror and the closed circle make the heat | `RH.SphereField.observer_sees`, `observer_warm`, `observer_is_horizon`, `energies`, `one_temperature`, `closed_universe`, `not_a_world`; also `RH.CascadeBoxes.sphere_positive`, `temperature` |
| Product state, tensor product of systems, independence, second quantisation, modular Hamiltonian | worlds side by side; tied or not; many quanta | the warm state knows the clock | `RH.TwoWorlds.part_each`, `heat_fixes_clock`, `apart_iff`, `gravity_apart_iff`, `gas_part`, `primes_are_a_gas`, `divides_apart_iff`; the space: `prodBasis`, `tensorU`, `manyFlow` (`Dec24/GravityLaw/ManyPoints`) |
| Pati–Salam SU(4), quark–lepton unification, `M_e = M_dᵀ`, exotic leptons of the 27, seesaw | the electron is the fourth colour of the down quark | charged leptons, neutrinos in E₈ | `RH.Leptons.lepton_all`, `electron_is_down`, `same_levels`, `agree_iff`, `neutrino_up`, `three_massless`; `one_mass` (a spectral density read at three scales) |
| Massless fields of helicity `s` on S³, spin-weighted harmonics, linearised gravity on the Einstein static universe | waves on the three-sphere, the graviton's count | frequency squared less spin squared | `RH.SphereWaves.spin_count`, `spin_count_freq`, `light_onto`, `graviton_mem`, `graviton_count`, `four_spins`; also `RH.DiracTwistor.every_spin` |
| Berry connection of a plane of states, meron | the gauge field is the connection of the lowest waves | both signs of frequency in equal parts | `RH.SphereWaves.waves_make_field`, `field_is_waves`, `share_static`, `transport` |
| Spherical design, unisolvent set of degree 2; Kelvin transform | fourteen ways; a prime as a charge | the critical line is the sphere | `RH.SphereWaves.sees_iff`, `least_fourteen`; `euler_charge`, `critical_sphere`, `kelvin`, `pole_is_arrival` |
| Trinification, SU(3)⁴ in E₈, the tetracode, charge quantisation, triality of SU(3) | the four colours are family, colour, left, right | why a quark has a third of a charge | `RH.FourColours.matter_glue`, `charge_colour`, `charge_forced`, `where_states_are`, `hand_tri`, `not_colour_alone`, `family_shape`, `any_higgs`, `seven_couplings`, `down_escapes`; also `RH.ColourGlue.e8_glue`, `RH.ThesisCh8.gen16`, `RH.FamilyCoupling.one_coupling` |
| Hadwiger–Nelson problem, chromatic number of the plane, unit-distance graph, Erdős problem 508, Isbell's hexagonal colouring | seven colours for the plane | one cell and its six neighbours; three colours at a corner are a Fano line | `RH.PlaneSeven.seven_suffice`, `plane_le_seven`, `colour`, `neighbours`, `corner_colours`, `corners_are_fano`, `flat_wheel`; joined to `RH.PrimeLadder` and `E₈`: `squares_eq_qr`, `corners_give_e8`; to `RH.TwistedNode`: `four_keeps_three`; to `√−7`: `corner_wave`, `loop_turns_corner`; to the 7 of `144 − 7` (frustration, Hashimoto discriminant, golden Frobenius `X² + X + 2`): `golden_is_corner`, `frustration_is_hands`, `backbone`; cited: `HadwigerNelson` |
| Self-loops of the Brandt graph at 167, the `D = −7` cell, maximal order of `(−7, −167)`, CM point `j = −3375`, diagonal of the modular polynomial `Φ₂(X, X)` | the two loops of cell 12 are the golden Frobenius | receipt 87 in Lean | `RH.PlaneSeven.loops_are_golden`, `loop_disc`, `loops_everywhere`, `phi2_diag`, `cell_twelve_maximal`, `cell_twelve_ring`, `cell_twelve_is_cm7`, `cell_twelve_j`, `golden_root_is_turn`, `loop_is_turn`; two loops of degree 2 force `j = −3375`: `j_of_two_loops`; the loops as holonomies, Wilson loops of the network: `wilson_values`, `adjoint_sum`, `turn_word`, `vacuum_at_loops`; the loop as the complex multiplication and the Frobenius at 2 of 49a1: `roots_are_loops`, `omega_is_loop`, `frobenius_two`, `E49_is_cm7`, `loop_is_frobenius_at_two`; the reduction of the complex multiplication at 2 (Deuring) is the Frobenius: `omega_formula`, `omega_reduces_to_frobenius`, `reduction_is_frobenius`; at the other prime over 2 it is the Verschiebung, the dual of Frobenius: `verschiebung`, `verschiebung_formula`, `verschiebung_dual`, `reduction_is_verschiebung`; the residue field `O/πO = 𝔽_{167²}` of the shtuka's ideal, the uniformiser `π` acting as the Frobenius `z ↦ z¹⁶⁷`: `rho`, `rho_eq_zero`, `residue_frobenius`, `frobenius_acts_as_frobenius`, `reduction_is_shtuka_frobenius`; the Frobenius at 167 as the half-turn `crossM` that makes the electron's pass, the algebra `(−7, −167)` as `RH.HalfTurns`: `frobenius_is_crossM`, `frobenius_makes_the_pass`, `the_pass_is_frobenius`; at 197, the electron's level, the `√−2` cell (`j = 8000`, `cm8`) and its Frobenius: `O197`, `maximal197`, `frobenius197_is_crossM`, `residue_frobenius197`, `cm8_anticomm197`, `natCard_cm8_197`, `frobenius197_relations`, `electron_level_frobenius`; `End(cm8) = O197` at 197 and its Frobenius `±π`: `cell197_j`, `cm8_is_cell197`, `frobenius197_is_pi`, `cm8_cell_and_frobenius`; the muon's level 263, the `√−2` cell `O263`, `End(cm8) = O263`, the quarter turn ruled out: `the_pass_at_263`, `frobenius263_relations`, `no_sqrt_neg_one263`, `cm8_is_cell263`, `frobenius263_is_pi`, `cm8_cell_and_frobenius263`; the tau's level 349, `O349`, `End(cm8) = O349`, `ω` ruled out: `the_pass_at_349`, `frobenius349_relations`, `no_omega349`, `cm8_is_cell349`, `frobenius349_is_pi`, `cm8_cell_and_frobenius349`; the same curve at 167, cell 14 of `B₂(167)`, `j = 8000`: `cm8_is_cell_fourteen`, `is_cell_fourteen`, `frobenius_cell_fourteen_is_pi`, `cm8_cell_fourteen_and_frobenius` |
| Permutohedral lattice `A_n*`, neighbours of the body-centred cubic lattice (14), cube projected along its diagonal, `2ⁿ − 1` colours | 7 in the plane, 14 in space | the cube's corners off the diagonal, each other colour once | `RH.PlaneSeven.plane_shadow`, `space_shadow`, `each_colour_once`, `colour_shadow`; `RH.CellDefect.fourteen`; the corner as Penrose's impossible staircase: `doubling_closes_iff`, `three_steps_iff`, `corner_stairs`, `loop_goes_down`; Wilson loop wound `n` times, Lucas sequence of `x² + x + 2`, Ramanujan–Nagell numbers: `wind_value`, `wind_defect`, `never_round`, `colours_round`; non-abelian holonomy, commutator of two walks: `commutes_iff`, `short_walks_commute`, `mu_turn`, `turns_dont_commute`, `commutator_wilson`, `path_to_eleven`; Frobenius at 167 as `√−167` in the endomorphism ring, Frobenius at 2 by complex multiplication, quaternion algebra `(−7, −167)`: `frobenius_167`, `unique_frobenius`, `frobenius_reverses_loop`, `long_walk_split`, `frobenius_blind`, `curve_frobenius`; the curve's Frobenius in the ring, Čerednik–Drinfeld kernel ideal of Frobenius, prime over 167 of the maximal order: `frobenius_is_pi`, `frobenius_is_pi'`, `frobenius_ideal`, `shtuka_ideal`, `cell_twelve_fixed` |
| Kirchhoff's matrix-tree theorem; cofactor of a graph Laplacian; Markov chain tree theorem; arborescences | a diagonal entry of `adj(N·I − B)` is the number of spanning trees toward that vertex | count the ways every cell can find its way to one cell | `RH.NetworkTrees.matrix_tree`, `treeCount`, `IsTreeTo`, `adjugate_expand`, `trees_eq_const_mul`, `massNum_dvd_trees`, `trees_every_level` |
| Mazur's Eisenstein prime 83 at level 167; Eichler's mass `(p − 1)/12`; cusp value `det(3 − T₂ | cusp) = 90387` | the spanning trees of the network at 167: `1089` times each class's mass, `90387 = 83 · 1089` in all | Mazur's 83 counts trees | `RH.NetworkTrees.Level167.trees_167`, `all_trees`, `mazur_counts_trees`, `trees_times_weight`, `trees_mazur_index` |
| The weight-4 matter bridge at 167, "26 = F₄"; Atkin–Lehner split of `S₄(Γ₀(167))`; weight-4 Brandt module with the Fricke twist | the `W = −1` part, `(41 + h(−167))/2 = 26`, traces `5, 11, 34, 83`; `√−167` in the eleven Fricke-fixed orders | the 26 is the class number, not `F₄` | `RH.LevelTheta.Fricke.fricke_split`, `fricke_traces`, `fricke_trace_eq`, `norm167_iff_fixed`, `dim_weight_four`, `eleven` |
| `N_{B₆} = Tr T₆₄ = 144`, the cavity lock, "the unique prime" | Gross's `Tr B(64)` is 144 at exactly 167 and 431; with genus 14, 167 alone | two primes, then the genus decides | `RH.CavityPrimes.cavity_primes`, `gross_trace_144`, `cavity_and_genus`, `eichlerSumP_64`, `four_levels`, `alpha_backbone_eichler`, `golden_decides`, `c431` |
| Membrane paradigm; Damour's horizon fluid; Kovtun–Son–Starinets bound `η/s = 1/4π`; bulk viscosity of a horizon | Raychaudhuri's equation is a viscous fluid's energy balance, `η = 1/16π`, `ζ = −1/16π` | a horizon flows like honey, with the quarter of the area | `RH.HorizonFluid.horizon_fluid`, `viscosities_unique`, `eta_over_s`, `focusing_is_fluid` |
| Ultraspinning regime; black membrane (pancake) limit of a Myers–Perry hole; Emparan–Myers threshold; thermodynamic stability of a rotating hole; Kerr bound | at fixed mass a plane of a hole is stable while its spin is below the horizon radius: the second derivative is one square per plane with the sign of `r² − aᵢ²` | spun fast in six or more dimensions a hole thins into a sheet and opens a second unstable direction; in four it stops first; the hole Frobenius makes never does | `RH.HoleSheet.form_squares`, `round_one`, `one_sheet`, `one_flattens`, `kerr_round`, `kn_round`, `frobenius_round`, `axis_opening`, `pair_uncharged`, `shtuka_holes_never_flat` (Jan01/HoleSheet) |
| Number of spanning trees of a Ramanujan graph; Kesten–McKay; spectral gap of the Brandt walk; Alon–Boppana; tree number bounds | the walk mixes at `a/M` of the photon's hole, `2√ℓ/(ℓ + 1)`; the trees lie between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}` | one warm hole, the photon's, and every other mode at or past extremality | `RH.HoleNetwork.r_eq_spin_over_mass`, `no_gap_iff_opening`, `mode_overExtremal`, `spring_energy`, `eig_bounds`, `trees_every_level`, `holes_every_level` (Jan01/HoleNetwork) |
| Sunrise (sunset) Feynman integral, equal masses; Bloch–Vanhove; Symanzik polynomials; Landau singularities, threshold and pseudo-threshold; modular curve `X₁(6)`, Tate normal form of a point of order 6; Laporta's four-loop elliptic constants; 2-isogeny; Beauville family of `Γ₁(6)` | the graph cubic `(a+b+c)(ab+bc+ca) = t·abc` is the curve `y² = x³ + (t²−6t−3)x² + 16tx` with a point of order 6; `Δ = 2¹²t²(t−1)³(t−9)` | the two-loop diagram's curve breaks into lines on the electron's shell and pinches at the three-particle threshold; four loops bring it back through one 2-isogeny | `RH.Sunrise.sunrise_to_curve`, `singular_iff`, `shell_three_lines`, `threshold_node`, `addOrderOf_six`, `sunrisePair`, `sunrise_j`, `two_isogeny`, `c4_to_quotient`, `quotient_to_c4`, `quotient_same_j`, `sunrise_is_X1_6` (Jan01/Sunrise) |
| Vacuum-polarisation chain; bubble chain; Uehling insertions in the photon of the `g − 2` vertex; Laporta's set 17; Lautrup–de Rafael | the graph with `n` bubbles is `∫₀^∞ e^{−2η}(2·loop(η/2))ⁿ dη` on the tree's one-loop function | the running coupling averaged over the kick, one power per bubble | `RH.BubbleChain.chain`, `chain_zero`, `loop_le`, `chainF_integrable`, `two_loop_eq`, `chain_eq_u`, `chain_step_one`, `moment`, `zeta_integral`, `zr_eq_riemannZeta`, `split_one`, `integral_R1`, `chain_one`, `chain_one_pi`, `loop_split`, `rmoment`, `rmoment_up`, `rmoment_down`, `rmoment_zeta`, `chain_list`, `chain_two`, `chain_three`, `chain_three_pi`, `chain_four`, `chain_five`, `chain_six`, `zr_six`, `chain_running`, `chain_sea`, `chain_light`, `loop_above`, `chain_le`, `chain_ge`, `family_diverges`, `family_in_alpha`, `chain_sharp`, `chain_upper`, `planck_moment`, `log_is_planck`, `gas_energy_dim`, `heat_three_is_zeta`, `gas_energy_one_is_zeta` (Jan01/BubbleChain) |
| Cauchy relations; central-force crystal; Poisson's ratio; Zener anisotropy; incompressibility | springs along the bonds give `ν = 1/(d + 1)` on a 4-design, `1/3` on the FCC contacts | a lattice of springs squeezes sideways by a third, never by a half | `RH.JitterbugSprings.isotropic_iff_design`, `poisson_values`, `central_poisson`, `central_not_incompressible`, `ways_poisson` |
| Strong CP problem; `θ`-vacuum; `θ`-term; CP from reflection positivity; topological charge | time reflection preserves the Wilson law and maps `θ` to `−θ` | the symmetry keeps `θ = 0` and `θ = π` | `RH.StrongCP.measurePreserving_reflectConfig`, `wilson_odd_zero`, `wilson_theta_reflects`, `theta_cp_points` |
| Genus of `X₀(p)`; elliptic points; the genus-14 shortlist | `g(X₀(p)) = 14` iff `p ∈ {167, 173, 181}` | three primes, and 167 the one with `Tr B(64) = 144` | `RH.GenusFourteen.genus_fourteen`, `roots_quad_le_two` |
| `PSL(2, 7)` as frames of the Fano plane; non-associating octonion triples; `168 = 7 · 6 · 4` | the two 168s by one map, `σ ↦ (σ0, σ1, σ3)` | a first unit, a second, a third off their line | `RH.FanoFrames.frames`, `assoc_iff_line` |
| Fano configuration; Fano's axiom; complete quadrangle with collinear diagonal points; characteristic 2 | the Fano plane drawn with straight lines exists over `K` iff `2 = 0` | the seven colours of note 56 drawn in the plane | `RH.FreshNuggets.fano_iff_two`, `frame_two`, `labels_realise`, `isLine_iff_fanoLines`, `corners_not_straight`, `corners_straight_mod_two` |
| Spherical 4-design; orthogonal split of the E₈ roots; `Σ|Px|²|(1 − P)x|²`; note 00's 960 | every `k + (8 − k)` split gives `12k(8 − k)` | the golden frames' `960 = 5·192` | `RH.FreshNuggets.e8_split`, `e8_split_scaled` |
| Kuramoto model; Kuramoto–Sakaguchi; synchronisation on a regular graph; phase lag | the network's clocks beat as one and fall back at Ramanujan's gap | the clock of the network | `RH.FreshNuggets.clock_sync`, `clock_linear`, `clock_decay`, `clocks_every_level`, `ergo_every_level` |
| Extremal Myers–Perry with unequal spins; a spin switched off | an extremal hole turns in every plane | no extremal hole with a spin off | `RH.FreshNuggets.extremal_spins_on`, `hasDerivAt_prod` |
| Logarithmic derivative `ξ′/ξ`; argument principle; zeros of `ξ′`; Lagarias's criterion; plane-fronted wave with profile `log abs(f)` | the gravitational field of a function; the zeros of zeta as bodies | where the pulls of all the zeros cancel is on the critical line | `RH.NightSpace.ZeroField.zeroField`, `force_zeroField`, `empty_off_zeros`, `still_iff`; `RH.NightSpace.ZetaBodies.loop_reads_count`, `pull_law`, `grip`, `still_on_line` |
| Hasse's bound; degree form of End(E); `4p − a²`; Heron's form; interval, mass shell | Hasse's bound is the speed of light: a curve is a displacement `(#E, 1, p)` | a curve is slower than light; light is two endomorphisms that depend on each other | `RH.NightLight.CurveBody.never_faster`, `light_iff_dependent`, `curve_body`, `hasse_iff_causal`, `one_mass` |
| Auxiliary split prime of the activation; Chebotarev `auxPrime` | OpenAI's split prime in every window `[m², 2m²]` | it follows from counting the split primes | `RH.SplitPrimes.splits_iff`, `aux_prime`, `split_primes_unbounded` |
| Chebotarev density theorem with error term; effective Chebotarev; Lagarias–Odlyzko; prime ideal theorem for Frobenius classes; GRH-effective Chebotarev, uniform in the discriminant | the primes counted by their Frobenius, every class, with the error of a square root | proved in Alpöge's Lean (`w085756`), named here, not built at this pin | `RH.InputJoins.ZilberPinkInputFrobenius.ChebotarevBound`, `ChebotarevOfBundle`, `conjDensity`, `logDisc`, `smallFrobenius_of_chebotarev` |
| Chebotarev density theorem, qualitative; Frobenius in every class infinitely often | OpenAI's Chebotarev | built, no hypothesis, for Galois `K ⊂ ℂ` | `RH.InputJoins.RestD9.openai_chebotarev`, `split_primes_unbounded`; OpenAI `Primes.Chebotarev`, `Primes.frobAnalytic` |
| Chebotarev over a function field; Bombieri's twisted Chebotarev | Chebotarev over `𝔽_{q²}(t)` with an explicit error | built | `RH.PrimeTuples.chebotarev_twisted`, `frobenius_class_count`, `dir_frobenius_class_count` |
| Chebotarev density theorem for the identity class, with error term under GRH, the constant depending on the field (a special case of `ChebotarevBound` above); completely split primes | the primes that split completely, counted as the primes are | a Galois field shows a share `1/n` of the primes | `RH.SplitPrimes.Splits`, `splitSum`, `split_primes`, `split_window`, `single_split`, `efac_eq_one` |
| Parity of the rank; Kramers degeneracy on the zeros of `L(E, s)`; root number | the mirror of a curve's zeros knows whether its rank is even | the rational points are what stands still on the side of the zeros | `RH.NightQuantum.RankMirror.order_eq_rank`, `rest_is_rank`, `sign_is_rank`, `curve_mirror`, `every_curve` |
| Dispersion at rest of the Wilson–Dirac operator and the Euler factor at 2 | the electron's own wave moves by Frobenius at 2 | its step in time is read off its curve's five points | `RH.NightMatter.ElectronWave.rest_is_frobenius`, `electron_wave`, `electron_steps` |
| N-ality, colour singlets; dimension of the invariants by Haar average; `ε` tensor | quarks close exactly when three divides their number | the centre is the only thing that can forbid it | `RH.NightMatter.Triality.average_is_count`, `ways`, `closes_iff`, `closes_iff_integral` |
| Pólya's theorem, transience from three dimensions; isotropic second moment, spherical 2-design of steps | in every even crystal from three dimensions a knot needs strength | averaging changes `1/abs(x)` by `κ(3 − m)` | `RH.NightSpace.EvenCrystal.EvenSteps`, `falls`, `even_crystal`, `axes_even`, `cubic` |
| Pólya's theorem, recurrence in two dimensions; weak coupling bound state in the plane | in a flat layer the weakest defect holds a wave | a walk in the layer comes home too often | `RH.NightSpace.FlatLayer.six_steps`, `returns`, `never_finite`, `weakest`, `flat_layer` |
| No square-summable eigenfunction above `2√q` on the tree (Kesten); radial reduction; bound state on the Bethe lattice | on the tree of a prime a defect sees only distance | every held wave is round | `RH.NightSpace.TreeDefect.Held`, `held_is_round`, `whole_tree`, `same_as_radial`, `energy`, `no_free_wave`, `line` |
| Complete splitting; places of degree one; decomposition of a prime in a cyclotomic field | a field's charge at a prime is all or nothing | the characters add up to it | `RH.NightQuantum.SplitPlaces.ones`, `all_or_none`, `ones_galois`, `ones_characters`, `charge_characters`, `splits_iff`, `local_quotient` |
| Dilaton coupling; field-dependent gauge coupling; null electromagnetic field | light in a strength that changes | what is at rest in the field pays, not light | `RH.NightQuantum.LightStrength.Free`, `loses`, `keeps_iff`, `equal_iff`, `light_keeps`, `rest_loses` |
| Gauge-invariant lattice current; Peierls phase; minimal coupling; Noether current | what light pulls on is the charge's own current | the phase of a link can be turned, and the energy knows by how much | `RH.NightQuantum.ChargeCurrent.Symm`, `flux`, `charge_current`, `frame_free`, `light_pulls`, `real_case` |
| Moduli of a torus as a point of the hyperboloid; Hecke correspondence as a Lorentz boost; `SL₂` and `SO(2,1)` | to cover a universe by a prime is to boost it | the rapidity is the time by which the cover is early | `RH.NightLight.ShapeVector.vec`, `on_shell`, `moved`, `boost_rapidity`; `RH.NightLight.ShapePlane.vec_is_hs`, `lor_is_step`; `RH.NightLight.CoverBoost.cover_is_boost`, `prime_covers`, `rapidity_is_clock` |
| Lie bracket of Killing vector fields; structure constants of `su(3)` | the symmetries of colour on the hole close | the octonions say which two gluons make a third | `RH.NightLight.ColourCloses.stab_closes`, `linear_bracket`, `carried_bracket`, `colour_closes` |
| Energy as a number of points; `#E(𝔽_p)` as an eigenvalue of the Laplacian; points of a Jacobian and spanning trees | flips missing are points of curves | where a wave has a curve its energy is a whole number | `RH.NightLight.PointsAndTrees.flips_are_points`, `kept`, `electron_misses_five`, `trees_are_points` |
| Root number and the parity of the order of vanishing at the central point | the body at the centre of a mirror | sign, mass and mirror are one parity | `RH.NightSpace.CentreBody.pull_odd`, `centre_body`, `sign_is_parity`, `mirror_iff_sign`, `centre_rest` |
| Ergosurface at the horizon; static limit; `g_tt` and the horizon's velocity | the clock on the horizon is its speed, squared | nothing stands still to the depth that the horizon moves | `RH.NightSpace.HorizonClock.clock_on_horizon`, `clock_is_speed`, `touch_iff`, `fastest_clock`, `root_clock` |
| Elser–Sloane projection restricted to space; jitterbug under the golden fold; 6 + 6 split | the golden shadow is a stretch along one axis | the shell of a contact is decided by its height | `RH.NightSpace.ShadowStretch.golden_stretch`, `crystal_shadow`, `contact_shell`, `six_and_six`, `shadow_latitude`, `ratio_iff`, `only_cuboctahedron`, `icosahedron_place` |
| Commutant of position and Hamiltonian; connected graph | place and energy cannot be known together | the network is in one piece | `RH.NightQuantum.PlaceEnergy.commutes_iff`, `only_constant`, `only_constant_every_level`, `place_167` |
| Continuity equation; probability current on a weighted graph | chance goes along the isogenies | it cannot jump from curve to curve | `RH.NightQuantum.NetworkCurrent.flux`, `network_current`, `network_balanced`, `flip_current` |
| Measurement back-action; mean energy after a position measurement | asking light where it is | light has no energy only while no one asks | `RH.NightQuantum.ReadingLight.place_energy`, `reading_light`, `reading_light_167` |
| CHSH value of a purified thermal qubit | the warm golden pair | the overlap of the two energies is what the cells share | `RH.NightQuantum.WarmGolden.overlap`, `means`, `bell_value`, `always_above_two`, `cold_limit` |
| Thermofield double; purification of a thermal state; KMS state from a pair | two cells that share one state, each warm by itself | warmth is how one half of a pair looks by itself | `RH.NightQuantum.JoinedPair.joined`, `exists_iff_warm`, `each_side`, `near_mean`, `mirror_never_warm`, `zeros_never_warm`, `one_mode` |
| Prime number theorem for graphs; prime geodesic theorem; heat trace of a graph | the prime walks of the network are counted as the primes are | light is the main term, Ramanujan's bound the error | `RH.NightLight.WalkLaw.walks_law`, `primes_law`, `primes_limit`, `thermal_sum`, `thermal_limit` |
| Residue of the Ihara-type zeta function of a graph; analytic class number formula, finite case; complexity of a graph | the prime walks count the trees | the pole is at light, and its strength is one over the number of trees | `RH.NightLight.TreePole.det_factor`, `tree_pole`, `primes_count_trees`, `pole_167`, `bosons_at_light` |
| Resolvent trace; Lambert series over prime orbits; Bose–Einstein occupation | the walkers' mean number of steps, over the prime walks | each prime walk of length `d` holds quanta of the energy `d log β` | `RH.NightLight.PrimeSteps.walks_over_primes`, `steps_over_primes`, `gas_over_primes`, `action_over_primes`, `full_over_primes` |
| Bound state of a point defect; Koster–Slater; Watson's integral; Pólya's theorem, transient walk; Hardy's inequality on a lattice | a knot in the crystal holds a wave only above a least strength | the least strength is the walks that come home, inverted | `RH.NightSpace.DefectLevel.bound_iff`, `hardy`, `least`; `RH.NightSpace.CrystalDefect.defect`, `Vc_bounds`, `walks_home` |
| Fourth moment of `E₆`, `A₂` and the matter roots; triality of the roots; `32 + 112` | what the colourless roots see of a vector | how much of it lies outside colour | `RH.NightLight.SectorShares.neutral_share`, `colour_share`, `matter_share`, `matter_root`, `weights`, `triality` |
| Matrix-tree theorem; leading Taylor coefficient; regularised determinant | trees at the centre | the order is the one light, the coefficient the trees | `RH.NightQuantum.LeadingTrees.leading_is_trees`, `leading_is_cuspDet`, `one_light`, `order_one` |
| Dedekind zeta function as a partition function; Hagedorn temperature | the warm gas of the ideals | all number fields break down at one temperature | `RH.NightQuantum.WarmIdeals.warm_iff`, `part_eq_zeta`, `freezes`, `over_numbers` |
| Analytic class number formula; Dirichlet characters at 1 | one finite factor for each charge | the class number is in the product | `RH.NightQuantum.CyclotomicResidue.residue_prime`, `residue_every` |
| Busch's theorem; Gleason's theorem; effects, POVM; Born rule | `P = abs(ψ)²` is forced | the square comes from the adding | `RH.NightQuantum.BornForced.Effect`, `Chances`, `born_forced`, `born_square`, `near_rule` |
| Composite Hecke steps; `σ₁(n)` against `d(n)√n` | light is above every other wave at every step | light adds the two divisors of a pair, a wave has their geometric mean | `RH.NightLight.EveryStep.bound_below_light`, `light_above`, `light_alone` |
| Boson determinant; free field on a network; Gaussian integral; cancelling of boson and fermion | boson and fermion share one list of prime walks | any number of times against at most once | `RH.NightLight.BosonWalks.boson_times_fermion`, `boson_walks`, `network_bosons` |
| Velocity angle; Hashimoto phase; Lorentz factor of a wave | the speed of a curve | Ramanujan's bound is the speed of light | `RH.NightLight.CurveSpeed.curve_shares`, `curve_speed`, `wave_speed`, `edge`, `constant_wave` |
| Spherical design; the 600-cell; isotropy of the window | one shell of 120 is the same in every direction | the shadow looks alike already from one shell | `RH.NightSpace.OneShell.shell_size`, `second`, `fourth`, `no_direction` |
| Square Fibonacci numbers; kissing number; `12² = 144` | twelve neighbours and the one square that is a Fibonacci number | only three dimensions close the square, in this family | `RH.NightSpace.SquareTwelve.square_iff`, `a_series`, `d_series`, `contacts` |
| Ball count of the face-centred lattice; partial sums of its theta series; 137 and 144 as counts of a ball | the balls of the crystal go 135, 141, 177 | growth by distance parts from growth by steps at the third layer | `RH.NightSpace.CrystalBalls.first_balls`, `gaps`, `never`, `inside_three` |
| Mackay shells; magic numbers; centred cuboctahedral numbers; `10k² + 2` | how the crystal grows | the ball for steps to the twelve neighbours | `RH.NightSpace.CrystalGrowth.count`, `count_factor`, `shell`, `first_four` |
| Spin double cover; kernel of `SL(2, ℂ)` on events; centre of the braid group; 720° | what space forgets of a braid and a spinor keeps | one bit: odd or even full twists | `RH.NightQuantum.BraidSpinor.moves_nothing_iff`, `braid_moves_nothing_iff`, `full_twist_sign` |
| Dirac belt trick; plate trick; Dirac strings; orientation entanglement; `π₁(SO(3)) = ℤ/2`; `SU(2) → SO(3)` as a covering; `S³` simply connected; 720° | one full turn cannot be undone and two can; a ball on strings | the second turn is carried over by a half-turn and cancels the first | `RH.DiracBelt.belt_iff`, `twice_undone`, `strings_iff`, `two_kinds`, `two_loops`, `no_third`, `cover_is_covering`, `undone_iff_spinor`, `held_costs` |
| `π₁(SO(3)/G)`; binary polyhedral groups, binary tetrahedral, octahedral, icosahedral; double group of a crystal or molecule; spherical space form `S³/Γ` | the closed ways of turning a body with a symmetry; colour and sign in one group | the symmetries of the body, doubled: 2, 6, 8, 24, 120 | `RH.DiracBelt.body_loops`, `body_count`, `body_phase`, `set_body`, `triangle_body`, `triangle_phase`, `racket_body`, `hurwitz_body`, `icosian_body` |
| Velocity spectrum; five latitudes; horizon speed `Ω_H √g_φφ`; magic angle | the roots of `E₈` on the latitudes of the fastest hole | `Σv² = 114` | `RH.NightLight.HorizonLatitudes.horizon_speed`, `extremal_speed`, `latitudes`, `speed_sum`, `two_readings` |
| Fermion determinant; Grassmann multiplet; principal minors; exclusion | the fermions of a network are its prime walks | a sum over sets is a product over walks | `RH.NightLight.FullPlaces.full_places`, `exchange`, `full_is_primes`, `network_fermions` |
| Uniformisation of a Markov semigroup; Poisson sum; energy as flip count | energy is the rate of the flips that are missing | light takes every flip and is the only wave that does | `RH.NightLight.FlipRate.flips_at_random`, `network_flips`, `wave_flips`, `flips_missing`, `light_misses_none` |
| Spinor; charge conjugation; the pair `ρ`, `1 − ρ` | a zero and its mirror image are a spinor | the two minus signs are one matrix | `RH.NightQuantum.PairSpinor.quat_pair`, `flow_pair`, `flow_turns_space`, `mirror_boost` |
| Quaternionic structure on the zeros of `ζ` | the mirror with the sign is there because the centre is empty | `ξ(½) ≠ 0` | `RH.NightQuantum.ZetaMirror.xi_mirrored`, `zeta_both`, `quat_is_mirror` |
| Canonical commutation relation; lattice momentum | `iħ` built into the lattice, as a mean over twelve neighbours | among plane waves only light has Heisenberg's rule exactly | `RH.NightQuantum.CrystalCommutator.crystal_commutator`, `heisenberg_iff_light`, `slope_has_heisenberg`, `no_finite_heisenberg` |
| Partial trace, reduced state; no-communication theorem; the Ansible | what is done far away is not seen near | what the pair has beyond its halves shows only when the records are compared | `RH.NightQuantum.NoSignalling.near`, `near_channel`, `far_reading`, `golden_far_reading`, `bell_not_product` |
| Grading, chirality of the network; bipartite | the step cannot be turned round, because no wave has the value `−(q + 1)` | light has no dark twin | `RH.NightQuantum.EveryLevelKO.light_alone`, `no_dark_light`, `no_grading_every_level`, `no_quaternion_every_level`, `only_ko_zero_every_level` |
| Varying coupling; varying cosmological term; `∇·(ΩT)` | where the strength of a source may change | across a stream, not along it | `RH.NightSpace.ChangingStrength.weight_div`, `full_iff`, `metric_iff`, `ray_iff` |
| Tolman–Oppenheimer–Volkoff from conservation; anisotropic star; Einstein cluster | a star stands because its stress is kept | pressure across alone can hold it | `RH.NightSpace.HeldStar.held_iff`, `fluid_iff`, `side_holds`, `dust_cannot_rest` |
| Deflection of light; factor two; post-Newtonian `1 + v²` | light is pulled twice as hard | half from time, half from space | `RH.NightSpace.LightPull.moving_acceleration`, `across`, `light_twice`, `turn`, `turn_light` |
| Connes distance; Lipschitz seminorm; `‖[𝒟, a]‖` | a function is steep as far as it does not commute with Dirac's operator | the distance at 167 is Connes's own | `RH.NightLight.DiracNorm.slip_bound_iff`, `lip_is_norm` |
| Product of spectral triples | the network with something inside | what the place gives and what the inside gives add as squares | `RH.NightLight.ProductTriple.product_sq`, `network_mass`, `light_inside` |
| Prime closed walks; necklaces; exact period | a prime walk of length `d` can start at `d` places | the whole difference between walks and primes | `RH.NightLight.PrimeWalkCount.closed_walks`, `weight_counts`, `prime_product`, `network_primes` |
| Quartic CM field; simple abelian surface over `𝔽₂` | one turn in two places | the golden Frobenius does not split | `RH.NightMatter.GoldenTurn.P_irreducible`, `both_turn`, `walk_root`, `sqrt_five_inside`, `forty_one` |
| Split and inert primes of `ℤ[φ]` in golden norms; `18905 = 5·19·199` | why the golden denominator has these factors | the norm of `137 + φ` | `RH.NightMatter.GoldenNorms.golden_denominator`, `primes_of_norm`, `inert_divides` |
| `G₂/SU(3) = S⁶`; tangent space at `e₇` | the octonions single out no direction of time | the hole's rotation is what selects `e₇` | `RH.NightMatter.TimeDirections.reach`, `expand` |
| Zeros of Ihara's determinant as time steps; Frobenius angle `3π/4`; `E₁₉₇` at 2 | the electron's clock is Frobenius at 2 | the sign after four steps is Frobenius's fourth power, `−4` | `RH.NightMatter.ElectronClock.step_is_half_frobenius`, `step_is_horizon`, `electron_clock`, `five_points` |
| `dim U(n) = n²`; maximal torus; `u(3) = su(3) ⊕ u(1)`; ninth gluon, colour singlet | eight and one | the ninth is the hole's own rotation | `RH.NightMatter.TurnCount.turns`, `different_spins`, `equal_spins`, `eight_and_one`, `ninth_not_octonion` |
| Lucas sequence `U_n(151, 1008)`; divisibility sequence | why 151 comes back in the chain | the cofactors obey Frobenius's rule | `RH.NightMatter.GoldenNumbers.cof_is_lucas`, `cof_dvd`, `returns_151`, `phi_twelve` |
| Isometry enhancement `U(1)ⁿ → U(n)` of equal-spin Myers–Perry holes; hidden complex structure; `Stab_{G₂}(e₇)` | every turn that keeps the spins keeps the hole | colour acts on the hole; its rotation is `e₇` | `RH.NightMatter.SpinIsometry.isKilling_turn`, `mixes_only_equal`; `RH.NightMatter.ColourActs.colour_acts`, `spin_is_e7`, `planes_apart` |
| Fermat–Torricelli point; Steiner point; Y-junction | three strings at 120° | the three colours are a Y in balance | `RH.NightLight.Junction.junction_least`, `angle_iff`, `colours_at_120`, `colours_meet` |
| Transverse plane wave as an exact Navier–Stokes flow; shear wave | the travelling photon | light does not push itself | `RH.NightLight.TravellingPhoton.photon_flows`, `photon_keeps_volume`, `photon_is_light` |
| SSH chain; Jackiw–Rebbi; chiral symmetry, symmetric spectrum | the chain loses its mass at one half | the mass is the difference of the two hops | `RH.NightLight.HalfPoint.energy_momentum`, `chain_is_dirac`, `massless_iff`, `golden_loop`, `mirror_spectrum` |
| Lattice Bianchi identity; DeGrand–Toussaint monopole number; naive continuum limit of Wilson's action | nothing begins in a cell; the cost of a face is `½a⁴F²` | a boundary has no boundary | `RH.NightLight.LatticeLight.cube_closed`, `cell_charge`, `flow_out`, `plaquette`, `wilson_limit` |
| Bowen–Lanford formula; Artin–Mazur zeta function of a subshift; dynamical zeta | the prime walks of a network | the network's determinant is made from its closed walks as `ζ` from the primes | `RH.NightLight.PrimeWalks.walk_product`, `prime_walk_product`, `network_product` |
| Radial harmonic function; fundamental solution of Laplace's equation; Green's function of the regular tree at `q + 1`; inverse square law | the field of one body | one step on the tree takes the potential down by `q` | `RH.NightSpace.RadialField.radial_space`, `radial_tree`, `space_to_tree`, `tree_from_space`, `one_fall` |
| ISCO; marginal stability; Bardeen–Press–Teukolsky radii; static limit | where circular orbits stop being stable, at every spin | the radii 1, 2, 4, 9 are on one hole | `RH.NightSpace.KerrLandmarks.Marginal`, `marginal_iff`, `extremal_marginal`, `extremal_light`, `landmarks` |
| Quaternionic structure on the zeros; charge conjugation; order at the centre | the zeros at the centre must pair off for the sign | the kind of the mirror is decided at one point | `RH.NightQuantum.ZeroMirror.quaternion_iff_even`, `real_always`, `mirror_minus_iff`, `HM` |
| Frobenius polynomial of an abelian surface with real multiplication; number of points of its Jacobian; non-backtracking (Hashimoto) matrix | the sum is the operator, the product is not turning back | the 144 at 11 is the norm of 12 | `RH.NightMatter.GoldenFrobenius.frobenius_norm`, `count_is_norm`, `carries`, `only_the_step` |
| Probability current; continuity equation on a lattice | what the hop carries over a link | nothing is lost at any one place | `RH.NightSpace.HopCurrent.hopFlux`, `hop_current`, `hop_balanced` |
| Zeros of a logarithmic derivative; Gauss–Lucas with the count; equilibrium points | the dark places of `N` bodies, exactly `N − 1` | take the energy away and one dark place goes to infinity | `RH.NightSpace.DarkPlaces.dark_exact`, `dark_fewer` |
| Momentum constraint under Hecke correspondences; trivial eigenvalue `σ₁(n)` | every cover has the momentum of the universe | what is kept is what all covers see alike | `RH.NightSpace.CoverMomentum.cover_momentum`, `cover_energy`, `hecke_momentum`, `prime_momentum`, `cover_closes` |
| Hecke coset matrices; symmetric square on binary forms; `SO(2, 1)`; elliptic element; norm form of `ℤ[π]` | a prime's step on the crystal of light is a boost by `log p`, a shear and a scale | Frobenius turns about its own curve | `RH.NightLight.HeckeBoost.hecke_is_boost`, `hecke_rapidity`, `hecke_mass`; `RH.NightLight.FrobeniusTurns.frobenius_fixes_body`, `trace_is_turn`, `half_turn` |
| Kramers' theorem, Kramers degeneracy; quaternionic structure, `J² = −1`; KO-dimension, real structure; time reversal (not Kramers and Wannier's duality) | a mirror that changes the sign when done twice needs its states in pairs | light has no partner, so the network's mirror done twice is nothing | `RH.NightQuantum.Kramers.kramers_iff`, `one_state_has_none`; `RH.NightQuantum.NetworkKO.only_zero`, `only_ko_zero`, `ko_zero_167`, `dirac_flow_reversed` |
| Frobenius polynomial; characteristic equation; horizon function; `Del`, `kerrDelta`, `heckeQ`, `frobPoly` | the one quadratic under its names | a curve's Frobenius roots are twice its hole's horizons | `RH.NightMatter.OneQuadratic.frobenius_is_horizon`, `curve_horizons`, `del_eq`, `kerrDelta_heckeQ`, `frobRoots_two` |
| Primitive extension; no intermediate field; primitivity of `S₁₂`; orbit-b | the twelve matter tones are read whole or not at all | no operator sorts them into groups | `RH.NightMatter.MatterTones.tone_field_atom`, `wave_value`, `tells_all_or_none`, `no_golden_value` |
| Magic angle, `cos²([110], [111])`; Koide's quotient; tight frame of the cuboctahedron | one third over one half, twice | the contacts that stay and the contacts that leave | `RH.NightMatter.TwoThirds.leaving_angle`, `koide_share`, `agree_iff`, `two_thirds` |
| Jarlskog invariant; CP violation; Kobayashi–Maskawa phase; rephasing invariant | two families can be made real, three cannot | the hand of the three colour waves | `RH.NightMatter.Jarlskog.hand`, `hand_phases`, `two_none`, `three_do`, `commutator_det` |
| Resultant; product formula; Arakelov degree; von Mangoldt's function | the energy between two sets of bodies is paid at the primes | a ring of `N` bodies tells whether `N` is a prime power | `RH.NightSpace.WholeNumbers.between_eq`, `free_iff`, `field_difference`, `ring_reads_prime_powers` |
| Reduction of binary quadratic forms (Gauss, Selling, Conway); Weyl chamber of AE₃; DeWitt metric; `A₁ ⊕ U` | the bounces near the bang are the mirrors of the crystal of light | the billiard's table is the order of the three colours | `RH.NightLight.BouncePaths.interval_is_dewitt`, `crystal_is_lattice`, `bounce_is_wall`, `causal_is_light_path`, `light_is_one_colour`, `no_neighbour` |
| Triangle group (2,3,5) is finite, von Dyck group, positive combinatorial curvature, discrete Myers theorem, finite triangulation | five round one closes up, six goes on for ever | the sphere at five, the plane at six | `RH.PlaneSeven.Curvature.finite_orbit`, `five_closes`, `six_open`, `sign_law`, `group_five_finite`, `group_six_infinite` |
| Kinetic (diffusive) limit, Green–Kubo formula, Goldstein–Taylor model | viscosity of a walk, friction from exchange | Ramanujan's bound is a bound on a viscosity | `RH.Friction.kinetic_limit`, `viscosity_bounds`, `family_bounds`, `viscosity_every_level_free`, `family_points`, `level11`, `two_streams`; the arrow of time: `fold_no_arrow`, `gravity_no_arrow`, `hops_settle` |
| Eichler–Shimura for a curve of prime conductor on the Brandt module, Birch–Swinnerton-Dyer product | one curve is one fluid at every prime | the points of a curve are friction | `RH.CurveFluid.level_eq`, `curve_form`, `curve_speeds`, `curve_fluid`, `fluid_eleven`, `primeConductor_of`, `viscosity_product`, `rank_of_counts` |
| Unimodular gravity, trace-free Einstein equations, running vacuum energy | one free constant between two sources | light reads `Λ` from the curvature | `RH.OneConstant.exchange`, `constant_iff`, `one_constant`, `light_reads`, `traceless_iff`, `universe_curvature`, `gauge_curvature`, `field_iff` |
| Gibbons–Hawking entropy, Schwarzschild–de Sitter thermodynamics | the entropy of a universe's horizon | every hole costs `π r₁ r₂` | `RH.OneConstant.first_law`, `edge_temperature`, `entropy_forced`, `empty_is_inside`, `two_entropies`, `empty_is_most`, `hole_costs` |
| PT and CPT of Weyl's equation; decoherence, pointer states | two signs; a record | only the product of time's direction and space's hand is fixed | `RH.OneConstant.linear_iff`, `anti_iff`; `told_alone`, `record_iff`, `record_is_readout`, `many_copies` |
| Headline theorem, summary of all results, quantum statistical system, covariance of the Gibbs state | physics on one page; a world | the front page, `Physics.lean` | `RH.FrontPage.physics`, `World`, `Same`, `Laws`, `every_world`, `primes`, `gravity`; open: `Open.Gap`, `Open.FixedPlanck`, `Open.MomentumAlong` |
| The unified theory as one statement; number theory on one page; the bridges between number theory and physics | one theory, proved | every line a theorem, with the joins that make the two subjects one | `RH.OneTheory.theory`, `Theory`, `Numbers`, `Bridges`, `Accepted` |
| Weyl scalar `Ψ₂`, Newman–Penrose, Petrov type D | mass and spin read from the curvature at one place | the mass is the strength, the spin is the place | `RH.ClosedSums.reads_weyl`, `same_hole`, `read_all`, `mass_then_spin`, `equator_blind`, `hidden_twin`, `sphere_reads_mass`; `RH.HoleComplexTime.weyl` |
| KMS condition (Kubo–Martin–Schwinger); modular flow; Gibbs state; Bost–Connes at `β > 1` | the flow fixes the thermal state | heat is motion at an imaginary time | `RH.ThermalFlow.kms_iff`, `exists_kms_iff`, `primes_kms`, `gravity_kms`, `Kms`, `NState`, `Clock` |
| unattainability principle; partial trace of a unitary contact | third law: no finite number of contacts reaches zero | never cold | `RH.CascadeBoxes.third_law`, `never_cold`, `meet_ge` |
| minimal coupling, Hamilton's equations of a charge | Lorentz force | the field never changes the mass | `RH.CascadeBoxes.hamilton_iff_lorentz`, `magnetic_keeps_speed`, `mass_kept` |
| `S(U(3) × U(2))`, centraliser of hypercharge in `SU(5)`, kernel `ℤ/6` | the gauge group of the Standard Model | six elements forgotten; read from a warm state (`RH.WeakMasses.warm_group`, `charge_from_warmth`) | `RH.CascadeBoxes.commutes_iff`, `smMap_surj`, `smMap_ker`, `six` |
| algebraic curvature tensors, `n²(n²−1)/12`, Weyl tensor | twenty numbers of curvature, ten in empty space | tides and twists | `RH.CascadeBoxes.twenty`, `vacuum_ten`, `tides` |
| Osterwalder–Schrader positivity; Dirichlet and Neumann | reflection positivity of the free field on the sphere | the mirror | `RH.CascadeBoxes.mirror_positive`, `sphere_positive`, `second_pole_breaks`, `sphere_one_pole`, `ghost` |
| Gibbons–Hawking temperature; Bunch–Davies vacuum | de Sitter vacuum warm at `H/2π` | `cosh H(s − t)` comes back after `2πi/H` | `RH.CascadeBoxes.balanced_iff`, `temperature`, `cosh_mem` |
| Lovelock tensors, Gauss–Bonnet | only in four dimensions | waves and one empty space | `RH.CascadeBoxes.only_four`, `only_four_all`, `resp_zero`, `lov2_zero`, `second_vacuum` |
| Loxodromic Lorentz map, SL(2, ℂ); cut and project, spacetime quasicrystal, II₉,₁, Salem number, Coxeter element of E₁₀ | why four dimensions; the shadow, the projection into time | a return is a boost and a turn; Frobenius is a spinor; one ray of light fills ten | `RH.LightVortex.curve_moves`, `carry_mul`, `star_euler`, `one_turn`, `leaf`, `ray_fills`, `lehmer_degree`, `colours_close` |
| Kerr horizon generator as a loxodromic element; Elser–Sloane leaf, icosian fold | the hole of a prime with Frobenius in it; the golden leaf | a hole's spin over its heat is the prime's turn over its scale | `RH.LightVortex.return_is_kerr`, `curve_kerr`, `kerr_shape`, `leaf_kerr`, `golden_ray`, `golden_dim`, `return_splits`, `neighbour_scale`, `scale_is_energy` |
| Injective projection of a lattice, model set, Kaluza–Klein mass; Epstein zeta function of `E₈`; icosian ring | the shadow: four dimensions keep everything of ten; light casts a mass; the shadow counts the primes | one ray of light reads the whole | `RH.LightVortex.the_shadow`, `ray_knows_all`, `shade_injective`, `light_casts_mass`, `prime_iff_shell`, `shadow_zeta`, `shadow_euler`, `shadow_zeros` |
| Even unimodular Lorentzian lattice `II_{n,1}`, Milnor's classification; null vectors by height, light-cone quantisation | what forces the shadow; the primes in real time; dawn and dusk; the one time is the volume | each vector of `E₈` is one ray of light | `RH.LightVortex.Perfect`, `perfect_split`, `ten_or_more`, `perfect_ten`, `forced_shadow`, `mordell_two`, `walls_are_charges`, `volume_is_time`, `light_zeta`, `prime_iff_light`, `same_time`, `shadows_count_primes` |
| Resonance that misses closing, Haldane mass from a loop phase; 429 and 428 | the electron is light one cell short; a mode of the lattice, not a root | the phase closes: no mass; it misses by one: a small mass | `RH.LightVortex.mode_mass`, `light_closes`, `light_is_least`, `electron_misses`, `electron_is_dirac`, `one_colour`, `frobenius_mass`; `RH.TurnCost.mass_of_phase` |
| Spinor double cover, Möbius closure, 720°; lattice vertex algebra, character θ/ηⁿ, central charge modulo 24, modular T-matrix | the twisted photon; electron, muon and tau at 8, 16, 24; 32 resets the cycle | one turn of light in 8k dimensions is a third of a turn for each 8 | `RH.LightVortex.one_round_flips`, `electron_is_lightest`, `twist_mass`, `light_turn`, `every_lattice_has_a_rung`, `reset`, `rung_is_colour`, `level_reset`; `RH.FamilyCoupling.koide_iff` |
| Winding number, Rademacher function, Dedekind eta multiplier; braid group B₃, full twist, centre; linking with the trefoil | winding turns the light of a rung in thirds; the spinor has the sign of an odd winding; the central twist is not felt | colour is the winding modulo three, spin the winding modulo two | `RH.LightVortex.light_round`, `light_moves`, `winding_is_character`, `round_closes`, `light_blind_to_twist`, `winding_sign`, `pair_closes`; `RH.EraKnot.era_knot`, `RH.GhysLink.turns_eq_linking`, `RH.ThesisCh7.Braid` |
| Antiperiodic (Scherk–Schwarz) boundary condition, Kaluza–Klein mass; reduced Compton length; ring of the Kerr metric, `a = J/m`; classical electron radius | the electron as a large Möbius loop of light; the defect makes light into matter; `α` is the share outside the loop | spin ½ is energy times radius, for every size | `RH.LightVortex.mobius_spin`, `mobius_mass`, `still_wave_iff`, `light_is_matter`, `gives_off_light`, `square_closes`, `loop_is_large`, `field_outside`, `electron_ring_is_mobius`; `RH.OpenEnd.Pentagon.rim`, `RH.ThesisCh11.round_trip` |
| Christodoulou mass formula; fermion parity, pair creation; supersingular Frobenius `α² = −p`, norm equation `4p = a² + 4(Im α)²` | energy becomes matter by becoming spin, by Frobenius; matter comes in pairs | what runs and what turns add as squares, on a loop, at a prime and in a hole | `RH.LightVortex.rest_is_all_spin`, `never_alone`, `light_makes_two`, `frobenius_shares`, `all_turned_iff`, `frobenius_is_half_round`, `hole_is_the_same` |
| Dzhanibekov effect as an antiperiodic motion; stable and unstable manifold; half-wave symmetry of Fourier series | the racket that keeps flipping is a Möbius wave; blow up and blow down in one flip | light stretches both ways, matter turns half way between | `RH.LightVortex.racket_is_mobius`, `no_light_in_it`, `flip_up_and_down`, `frobenius_is_stretch_and_flip`, `electron_is_between`, `no_blow_down`; `RH.SpinningTop.half_period`, `flip_is_half_turn` |
| Lift of a rotation of order 3 to SU(2), binary cyclic group of order 6; equal-spin Myers–Perry hole; the exponent ½ of `p^s` and of the spinor | the triangle that spins; many of them are matter; the .5 is the line | colour modulo three and twist modulo two are one count modulo six | `RH.LightVortex.triangle_six`, `planes_turn_iff`, `many_triangles`, `one_half`, `own_mirror`; `RH.TurnHand.third_turn`, `mass_is_rate`, `rate_dirac` |
| Contracting eigenvector of the Fibonacci matrix, Pisot conjugate; antiperiodic ring of five; golden flux through a ring; quasi-normal modes of an open network | the electron is a wave of the lattice, 107 golden hops long; electron, muon and tau are defects of one lattice; the mass is a blow-down | each hop shrinks by φ and turns over | `RH.LightVortex.gold_hops`, `electron_is_a_wave`, `ring_of_holes`, `one_step`, `vacuum_closes`, `leptons_miss`; `RH.RingFlux.rung_107`, `RH.Pauli.depth_is_197`, `RH.OpenEnd.LeakRate.leak_rate`, `RH.ThesisCh7.GoldenDet.lepton_dets` |
| Quasi-normal mode width of a graph with several leads; cavity with `k` exits of `B` cells; lepton mass formula `(B² − B − k)/B`, 144/13 and 305/18 | the leak with many exits; the electron never leaks off its ring; the old chain's lepton cavities (a guide, not evidence) | `n = B − 1 − k/B` | `RH.LightVortex.leak_many`, `cavity_leak`, `depth_is_rung_less_leak`, `mass_from_leak`, `three_leptons`, `electron_never_leaks`; `RH.OpenEnd.LeakRate.leak_rate` |
| Lisi's triality as the generation symmetry; circulant mass matrix, `ℤ₃` family symmetry, trimaximal states; central charge 8, 16, 24 | triality turns electron into muon into tau; the electron is d8, the muon d16, the tau d24; the root is the name and the wave is what has a mass | the eigenvalue of triality is the phase of light in `8k` dimensions | `RH.LightVortex.triality_turns`, `lepton_facts`, `kept_iff`, `states_are_waves`, `dimension_is_wave`, `three_dimensions`; `RH.FourColours.hand_tri`, `RH.Leptons.lepton_all` |
| Koide's formula, Brannen's parametrisation `√m = a(1 + √2 cos(δ + 2πk/3))`, phase 2/9 | the three waves and the masses; the mass is the square of the level; the masses rise with the dimension 8, 16, 24 | the electron is light because its wave nearly closes, at 15° | `RH.LightVortex.mass_is_square`, `rises_with_dimension`, `level_eq`, `koide_all`, `tau_from_two`, `electron_closes`, `koide_is_two`; `RH.FamilyCoupling.koide_iff`, `koide_of_contacts`, `phase_is_j` |
| Triality (N-ality), the centre of `SU(3)`, and the electric phase `e^{2πiQ}`; 't Hooft's twist | the phase and confinement; thirds of a turn; a phase that does not close | quarks cannot come free because their phase does not close on its own; the electron's does | `RH.LightVortex.third_is_frame`, `same_levels_iff`, `om_is_centre`, `elec_is_centre`, `elec_closes_iff`, `confined_iff`, `line_pays`, `leptons_close`; `RH.ColourOrbits.twist_colour`, `first_twist`; `RH.FourColours.charge_colour`; `RH.ChemicalPotential.electric_turn` |
| Order of a holonomy; period of a twisted boundary condition; fractional momentum `1/(qR)` | the electron's colour defect, its slip, its higher periodicity; the period is the denominator | the electron comes back after 429 rounds because its miss is too small for colour to hold | `RH.LightVortex.only_thirds_are_held`, `defect_is_not_held`, `comes_back_iff`, `period_is_denominator`, `periods`, `slips_through_the_colours`, `longer_is_lighter`, `rung_period`; `mobius_two_turns`, `triangle_six` |
| `z^(q²) = z`, the involution `z ↦ z^12` on the 143rd roots of unity; `143 = 12² − 1 = 11 · 13`, `429 = 3 · 143` | the phase period, phase closure, the photon's 429 cells, the cells of one colour | go through the twelve twice and the phase is back | `RH.LightVortex.twice_twelve_iff`, `two_hands`, `smallest_cell`, `pairs_are_one_colour`, `three_clocks`, `who_is_open`; `RH.TwinLink.between_twin_chain`, `harmonics_143`; `RH.RootTriangle.phase_closure`; `RH.ThesisCh4.ArkaniHamed.chapter_catalans` |
| Weyl element of `SL₂`, `w² = −1`; `A D A⁻¹ = D^q` on `diag(z, z^q)` | the flip is the half turn; two passes; why the electron needs 720° | turn a phase over twice and the phase is back but the spinor has changed its sign | `RH.LightVortex.pass_exchanges`, `exchange_squares`, `exchange_is_half_turn`, `four_passes`, `sign_forced_iff`, `electron_forced`, `round_of_two_passes`, `scaled_flip`; `RH.HalfTurns.crossM`, `quaternion_relations`; `RH.SpinningTop.flip_is_half_turn` |
| Time reversal; the mirror; twin crystal; Atkin–Lehner as the time mirror; `j ↦ j^p` twice is the identity (`𝔽_{p²}`); the relation `A D A⁻¹ = D^12` | why two passes bring the phase back; why every factor of 2; light and its return; round a five-fold node | mirror it twice and you are back; the spinor has changed its sign | `RH.TwinNode.mirror_is_twin`, `node_reverses`, `twice_round`, `light_into_mass`; `RH.HalfTurns.halfTurn`, `quaternion_relations`; `RH.RicciMirror.mirror_mirror`; `RH.LightVortex.mirror_is_half_turn`, `prime_mirror`, `node_is_twelvefold_iff`, `pair_is_light_and_return`, `electron_is_trapped_light`, `IsPass`, `kept_or_exchanged`, `two_passes_back`, `stretch_is_pass`; thesis §12.1.3b |
| Norm of an algebraic integer, product formula; Salem field of Lehmer's number; mass gap at bounded energy | the five shadows of a charge multiply to a whole number; mass costs energy | below any energy there is a least mass | `RH.LightVortex.chargeNorm`, `Planes.five_shadows`, `mass_costs_energy`, `least_mass` |
| Zamolodchikov's `E₈` masses, affine Toda masses, Coxeter plane, Perron–Frobenius vector, cobalt niobate | a mass is the length of a shadow; the golden mass ratio | eight masses, the second `φ` times the first | `RH.LightVortex.e8_masses`, `golden_mass`, `e8_perron`, `turn_shadow`, `mass_order` |
| plane gravitational wave, pp-wave, Brinkmann metric; non-uniqueness beyond the domain of dependence | two empty universes with one past | what one observer cannot know | `RH.CascadeBoxes.one_observer`, `wave_vacuum`, `wave_tide`, `past_stays` |
| contracted second Bianchi identity, `∇_m R^m_{kij} = ∇_i R_{kj} − ∇_j R_{ki}` | how curvature evolves | curvature has equations like Maxwell's | `RH.CascadeBoxes.curvature_source`, `no_source`, `evolution` |
| dispersion relation of gravitational waves on the lattice | Cayley's nodal cubic `1 − v² − s² − c² + 2vsc = 0` in the characters of `8_v, 8_s, 8_c` | when a wave can run | `RH.WaysJoins.wave_iff_cubic` |
| one-loop running of the SU(2) coupling | Ricci flow of the three-sphere | the coupling runs because the sphere is curved | `RH.FiveProved.coupling_ricciFlow_iff` |
| Migdal–Kadanoff step keeps the box pure (`Purer`) | Perelman's W-functional is monotone | a doubling loses nothing | `RH.FiveProved.purer_iff_mono` |
| one-box criterion `SmallBox` | cube defect: `16 log Z(L⁴) − log Z((2L)⁴) < 1/80` | a box against the box twice as big | `RH.DefectClimb.smallBox_iff_cubeDefect` |
| electric 't Hooft flux | odd wrapping sheets of the toric code | a twist felt only by going round | `RH.CentreFlux.fluxZ_eq_oddWrap` |
| heat inequality `twLoss ≤ loss` | the flux fraction does not fall under one Migdal–Kadanoff step; `Purer` on the flux sector | blocking does not make the twist cheaper | `RH.TwistJoin.fluxFrac_step_iff` |
| CentreHeat's `ℤ/2` box `zb` | the fabric's `gaugeSum`, the theory of Wegner's duality | the centre of SU(2) on its own | `RH.CentreFabric.zb_zero_eq_gaugeSum` |
| every twisted flux of the fabric covers `n²` faces (the face code's second distance) | Peierls bound for the vortex sheets of a deconfined `ℤ/2` field | a twist felt all the way round costs a whole sheet | `RH.CentreStitch.twisted_area` |
| the fabric's `ℤ/2` gauge theory | the sum over fields on the cubes of their boundary words (cubes as dual links) | flipping links is flipping cubes | `RH.CentreStitch.gaugeSum_eq_cubeSum` |
| energy the Penrose process can mine | stiffness of a pair of horizons, which bounds the Wilson loop | what the spin lets you take | `RH.PenroseProcess.mined_eq_stiffness` |
| zeros of the Maass forms' `L`-functions on the line | square-root cancellation in their sums over primes | two ways to say the noise is as small as it can be | `RH.WaveExplicit.waveZerosOnLine_iff_primeSum` |
| quantum unique ergodicity | Lindenstrauss: every limit is the area | high waves spread evenly | `RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_iff_que` |
| `CountCL`, the rank-16 neighbour count | Hecke relation of the Schottky form (Ikeda lift) | one count is one eigenvalue | `RH.EichlerProof.countCL_iff_schottkyEigen` |
| Lehmer's conjecture for `τ` | no prime shell of `E₈` is a spherical design of strength 8 | no shell is too round | `RH.DimensionVelocity.lehmerTau_iff_no_design` |
| partition function of the `E₈` lattice theory | theta series of `E₈`, which is `E₄` | count by distance is count by energy | `RH.HermiteJoin.twinZ_e8_eq_thetaE8` |
| kissing number of the Leech lattice | slope of the magic function at the first shell | touching neighbours are a slope | `RH.KissingSlope.leech_euler` |
| kissing number of any lattice with a tight Cohn–Elkies function | slope of that function at the first shell, `N · 2m · p′(m) = −d · f(0)` | touching neighbours are a slope, in every dimension | `RH.KissingSlope.kissing_law_profile` |
| zero dilation charge of a Fourier-even function on a self-dual lattice | the golden qubit's "definite in `Z`, unbiased in `X`" | a sum the flip leaves alone cannot see what the flip reverses | `RH.KissingSlope.flip_unbiased` (`dilation_charge_zero_from_flip`, `golden_energy_unbiased_from_flip`) |
| Fourier transform and dilation of space, on Gaussians | the modular `S` and the geodesic flow `diagMat` on `ℍ` | the packing's flip and stretch are moves on the modular curve | `RH.KissingSlope.packing_modular_dictionary` |
| sign flips of a point of the amplituhedron | Morse index of a chain of lenses | how many times it changes its mind | `RH.ArkaniHamedJoin.amplituhedron_index` |
| Euler product's local pole | horizon of the wave's hole at that prime | each prime's factor is a hole | `RH.GravityLaw.HoleLattice.euler_pole_iff_horizon` |

The Lean has 1,145 theorems of this kind with `iff` in the name: `rg --no-ignore -n 'theorem \S*_iff_\S*' Vendor/Whole .lake/ym_gap/YMGap -g '*.lean'`.

## Gravity

### @einstein: Einstein's vacuum equations; Ricci-flat and Einstein metrics
- plain: empty space bending itself; the equations every universe and hole here solves
- names: `IsVacuum` `EinsteinEquation` `christoffel` `kerr_isVacuum` `mpMetric_isVacuum` `Bianchi identit` `newton_acceleration` `planeWave` `finrank_graviton`
- where: Dec24/GravityLaw, Dec25/ColeyProblems

### @latticegravity: Regge calculus on the D₄ lattice; linearised Einstein equation on links; perfect and strongly perfect lattices; Goldstone's theorem for the metric
- plain: Einstein's equation read off the lengths of the links of a lattice
- names: `wayCurv` `regge_is_wayCurv` `FreeWays` `WaysEinstein` `WaysJoins` `Protected` `long_waves_free` `cross_is_residue` `ways_are_frobenius` `departure_is_frobenius` `Splitting` `eighth_eigenform` `strain_law` `CellWaves` `Cayley's cubic` `waves_part` `birefringence` `forced` `rung_split` `rungNum` `4.6.a.a` `rung_eigenform` `split_is_frobenius` `spins_and_grows` `rung_waves` `Law.wave_iff` `16-cell` `einstein_on_star` `einstein_from_light` `stress tensor` `deficit angle` `Regge` `16-cell` `24-cell` `Goldstone` `eutactic` `lattice gas`
- numbers: `2, −½, ½` `Ric(v,v) − ⅓ R g(v,v)` `2/(n+2)`
- where: Dec30/ThesisDirac, Dec30/WaysJoins, Dec24/GravityLaw/Linearised

### @billiard: Belinski–Khalatnikov–Lifshitz singularity; Mixmaster, Bianchi IX; cosmological billiard
- plain: near the bang a universe is a ball bouncing on the modular table
- names: `RootI\b` `bianchiNine` `billiard` `Kasner` `returnMap` `wallForce` `kasner_cubic` `Mixmaster` `BKL` `Gauss map` `epoch` `\bera\b` `AE₃` `PGL₂\(ℤ\)` `ringstrom`
- formulas: `u ↦ u − 1`
- where: Dec24/GravityLaw, Dec21/BilliardBound, Dec22/HartnollAdelic, Dec25/ColeyProblems, Dec28/VeiledTable, Dec28/FreeBoundary, Dec28/CollatzTable, Dec31/SpinningTop

### @wdw: Wheeler–DeWitt equation; quantisation of the Hamiltonian constraint; minisuperspace
- plain: the wave function of a universe, with the logarithm of its size as the clock
- names: `wheelerDeWitt` `Wheeler.DeWitt` `generator_sq` `quantum_walls` `dirichlet_walls` `DeWitt` `evolution_complete` `RootI_quantised`
- where: Dec24/GravityLaw, Dec26/GeneratorSquare, Dec26/RootInputs

### @waves: Maass cusp forms, odd and even; Hecke eigenforms of weight zero
- plain: the standing waves of the modular table; the quantum states of a universe near its bang
- names: `HeckeWave` `Maa[sß]` `exists_hecke_wave` `waves_span` `WaveBasis` `table_weyl_law` `EvenWave` `IsTableFn` `hypLap` `SelbergEven` `cusp form` `even_cusp_count` `cusp_infinite` `even_waves` `selbergEven_bump` `approx_identity` `exists_evenWaveB` `KopB` `Bump` `bε` `cusp_ne_bot` `Selberg's even count` `truncLine` `pseudo-Laplacian`
- where: Dec21/BilliardBound, Dec24/GravityLaw, Dec29/GLnWaves, Dec30/WaveSystem

### @wavezeros: Riemann hypothesis for the L-functions of Maass forms; square-root cancellation; Rankin–Selberg, symmetric square and cube
- plain: the zeros of each wave's own zeta function are on its centre line
- names: `WaveZerosOnLine` `WavePrimeSum` `WaveEdge` `SymSqEntire` `wave_L_inputs` `EigenformSource` `DedekindFactor` `WaveFirstLayerSum` `primeSum_bound` `Rankin.Selberg` `symmetric square` `symmetric cube` `Shimura.s integral` `square.root cancellation` `triality`
- where: Dec25/WaveEdge, Dec25/SymSqEntire, Dec25/WaveDoors, Dec24/WavePrimeDoor, Dec24/PrimeLayer, Dec26/WaveExplicit, Dec28/TrialityJoin, Dec29/GLnWaves

### @que: Quantum unique ergodicity; Lindenstrauss's and Soundararajan's theorems
- plain: high waves spread evenly, and none of their weight escapes up the cusp
- names: `LimitsAreArea` `QuantumUniqueErgodicity` `NoEscape` `cusp_integral_le` `HeckeRecurrent` `MeasureRigidity` `twisted_pretrace` `EisensteinPart` `Lindenstrauss` `Soundararajan` `escape of mass` `microlocal` `amplifier` `quantum unique ergodicity`
- where: Dec25/LimitsAreArea, Dec25/NoEscape, Dec26/QUE, Dec30/QueEisenstein

### @points: Gowdy space-times; wave maps; nonlinear sigma model into the modular table; its continuum limit
- plain: many points of space at once, each playing the billiard and pulling on its neighbours
- names: `ExactRipple` `string_fades_as_light` `one_virial` `ripples_become_light` `PulseRow` `pulses_become_light` `same_light` `pulseWave` `row of pulses` `row_weighs` `wave_weighs` `limit_with_light` `waves_become_light` `impulsive wave` `shear` `forced_le` `ripples_exist` `exists_ripples` `escape_exists` `escaped energy` `ripples_exist_moving` `moving_wave` `ripples_exist_short` `shortest ripples` `ShortAt` `Pol` `polarized Gowdy` `steadyU` `standing_wave` `stiff` `perfect transmission` `transmission` `tight_later` `nothing is lost` `ripple_light` `ripple_light_limit` `virial_law` `virial` `Tight` `no energy escapes` `redshift of ripples` `ripple_between` `no_ripple_iff` `exE` `excess energy` `plane wave` `Rosen` `RipplesLight` `rootII_light` `gowdy_light_iff` `SolvesWithLight` `null dust` `streams of light` `beams` `MixConverse` `only_mix` `rootII_mixtures` `FollowsJoint` `piece_law` `cut_move` `UniverseMix` `rootII_mix` `FollowsMix` `superposition` `decoherence` `mixture of universes` `ContinuumCore` `ContinuumExistence` `CircleExistence` `RootII` `GowdyCore` `CoreAt` `SpeedOne` `Interacting` `FreeSpectrum` `UniformTime` `UniformSpeed` `LatticeCausal` `many_points` `hamU` `CircleSmallBox` `circle of tables` `Gowdy` `wave map` `sigma model` `harmonic map` `coupled points` `Lieb.Robinson` `trivial field` `gowdyTarget_ricciFlow` `target_expands_sphere_contracts` `target of gravity` `EinsteinLimit` `einstein_limit` `wave_followed` `ClassicalLimit` `classical limit` `semiclassical` `Gaussian packet` `coherent state` `Egorov` `Ehrenfest` `WKB` `Riccati` `IsLatticeWaveMap` `exists_lattice_near` `RootIIJoint` `rootIIJoint` `onlySolutions_rate` `rootIIVacuum` `RootIIVacuum` `FollowsVacuum` `VacuumPair` `momentum constraint` `total flux` `momQ` `ripples` `defect measure` `oscillation` `bond_square` `waveE` `follow_field` `followed_not_vacuum` `conserved current` `Noether` `Killing field` `WeakLaw` `current_law` `velocity_law` `exists_slow` `uniform integrability` `rootIIJoint_rate` `everySolution_rate` `einstein_limit_rate` `EverySolution` `OnlySolutions` `exists_lattice_stable`
- where: Dec31/ExactRipple, Jan02/PulseRow, Dec31/RipplesLight, Dec31/UniverseMix, Dec31/MixConverse, Dec24/GravityLaw, Dec25/CircleBox, Dec25/RootIILimit, Dec28/CircleTime, Dec30/FreeString, Dec30/EinsteinLimit, Dec29/HeckeUnfolded, Dec26/LongWaveFricke, Dec25/VortexJoins

### @primongas: Primon gas; Julia's gas; deep Riemann hypothesis; renormalised Euler product; Hagedorn counterterm; thermodynamic limit of the Euler product
- plain: the gas with one species per prime; its partition function is ζ, and right of the critical line it has a limit once the density of species is subtracted
- names: `PrimonGas` `deepRHZeta` `DeepRHZeta` `deep_limit` `boson_gas` `fermion_gas` `primeSum_sub_EN_tendsto` `EN` `kern` `stages_tendsto_of_primeSum` `PrimonGasLeeYang` `theta_sharp` `prime_sum_abel` `Hagedorn` `charged_gas` `primeSeriesRight` `PrimeSeriesRight` `thetaChi_bound` `thetaChi` `psiChi` `charged gas` `GasCharge` `neutral_gas` `counterterm_closed` `bare` `neutral_at_one` `fermions_named` `pair_gas` `two_gases` `hole_mass_gases` `crystal_gases` `mass_over_time` `spin_over_time` `colour_over_time` `charge_mean` `charge_dies` `golden_charge` `charge_washed_out` `counterterm_at_one` `wave_gas` `every_wave_gas` `wave_gas_HY` `glued_gas` `thetaA_bound` `seriesA_tendsto` `tendsto_primesBelow` `wave's gas` `Maass form Euler product` `Satake charges` `curve_gas` `charged_euler` `cyclotomic_gases` `all_characters_gases` `cyclotomic_dedekind_gases` `cyclotomic_dedekind_far` `charged_count` `cyclotomic field as gases` `Dedekind zeta as gases` `photon_is_counterterm` `mertens_is_counterterm` `counterterm_order` `counterterm_is_photon_pole` `counterterm_over_zeta` `photon is the counterterm` `field_charge` `field_gas` `field_gas_at_one` `field_gas_right` `golden_field_gas` `localK` `chargeK` `d1` `localK_hasProd` `number field as a gas` `class number formula as a gas` `Dedekind zeta gas` `charge_eq_char` `field_charge_char` `field_gas_char` `d1_eq_idealCount` `hole_is_gaussian_field` `mass_is_gaussian_field` `crystal_is_eisenstein_field` `crystal_at_one` `LFunction_chiNeg3_one` `hexagonal_shells_are_the_crystal_gas` `golden_charge_is_chi5` `the hole is the Gaussian field` `the crystal is the Eisenstein field`
- formulas: `primesBelow` `1 \+ \(p : ℂ\) \^ \(-s\)` `EN N s`
- where: Dec31/PrimonGas, Jan01/GasCharge, Oct30/ZetaPoleDoor, Nov21/DrhChallenge, Nov12/PrimonGasLeeYang, Dec24/PrimeErrors, Nov16/BlowupReader

### @deepline: Deep Riemann hypothesis on the critical line; Conrad's condition; truncated explicit formula; sharp truncated Perron formula; almost-everywhere deep RH
- plain: whether the Euler product still converges on the critical line: it does exactly when the prime sum twisted by `χ` is a logarithm smaller than GRH gives, which holds on average and for almost every `x`
- names: `DeepLine` `deepRH_iff` `DeepRHPrimitive` `SharpEuler` `sharpEuler_iff_psiLittleO_primitive` `PsiLittleO` `deepRH_almost_every_primitive` `avgPsi_littleO_primitive` `avgPsiT_littleO_primitive` `avgEulerLog_tendsto_primitive` `psi_bound` `explicitFormulaQuarter` `ExplicitFormulaQuarter` `ExplicitFormulaClosed` `perron_sharp` `perronInt` `zeroCount_holds` `ZeroCount` `recip_bound` `zfin` `grhChi` `GRHChi` `Gχ` `psi0` `zsum` `zsumR` `zerosIn` `Conrad` `SubGaussianMoments` `moment` `slow_variation` `moment_one_le` `psiLittleO_of_subGaussian` `deepRH_of_subGaussian` `sub-Gaussian` `Wick` `moments of the zeros` `CharJoin` `deepRHChar_iff` `DeepRHPrimitiveChar` `offZeros_iff` `DeepRHCharOffZeros` `tail_tendsto` `eulerProd` `ZeroAtLine` `DRH_for_comparator`
- formulas: `psi0 χ u` `zsum χ 0 T` `Real.sqrt u \* Real.log u`
- where: Dec31/DeepLine, Dec26/PrimesInAP, Dec26/NFExplicit, Dec25/ZetaDirac, Nov21/DrhChallenge, Ports/AlpogeRow0b

### @deepcentre: Birch and Swinnerton-Dyer's product at the centre; Goldfeld's theorem; Kuo–Murty; deep RH at the centre of L(E, s); N_p/p ~ C (log x)^r
- plain: how the number of points of a curve modulo each prime, multiplied up, grows with the primes, and why its power of log x is the rank
- names: `DeepCentre` `deepRHCentre_iff` `deepRHCentre_exponent` `deepRHCentre_of_subGaussian` `explicitFormula_curve` `explicitFormula_input` `SymSquarePNT` `CurvePsiLittleO` `CurveSubGaussian` `cE` `SE` `DeepRHCentre` `centreProduct` `RampLaw` `cor:counts` `Goldfeld` `Kuo–Murty` `Mestre` `curve_gas` `curve_euler_right` `openai_euler_right` `curve_charges` `charged_euler` `curve's gas` `Euler product right of the centre`
- formulas: `centreProduct` `curveC E n` `N_p/p`
- where: Jan01/DeepCentre, Dec28/DensityFabric, Dec26/CurveExplicit, Dec24/DensityFunctional, Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/C09/Energy, Jan01/GasCharge

### @weilgap: Spectral gap of the Weil form; bottom of the Weil quadratic form over unit windows; coercivity; zeros as a uniqueness set; distinct zeros on the line
- plain: the Weil form is a system in a box of size log x/2; it has a gap in every box and goes massless as the box grows
- names: `WeilGap` `weil_gap` `bottom` `bottom_pos` `bottom_nonneg` `bottom_tendsto_zero` `bottom_antitone` `term_le_weilForm` `Ordinates` `OrdinatesSuperlinear` `ordinatesSuperlinear` `cosEntire` `GroundExists` `minimizingCompact` `thmA0` `N0star` `Ndist` `sum_divisor_le` `bottom_le_exp` `xiTail_weight_le_dexp` `weilBInf_molCut_self_le` `size of the gap` `rate` `Jensen` `uniqueness set` `ground state`
- formulas: `bottom x` `0 < .*bottom` `N0star T \(2 \* T\)`
- where: Dec31/WeilGap, Nov18/GroundStateExists, Nov21/HodgeKernel, Nov17/HodgeCount, Dec25/ZetaDirac, P2M (Zeta23)

### @string: Free massless field on a circle; closed harmonic string; vertex operators; discrete Gaussian free field
- plain: the tables at small coupling move like beads on a closed string; a kick of one bead
- names: `FreeString` `light_is_left` `ring_is_lazy` `continuumCore` `circleExistence` `vertex operator` `free string` `kick` `oneStep` `groundUpper` `defectSmall` `strPhase` `covF` `sigF` `freeK` `zero mode` `no_mass_gap` `only_light` `light_on_tables` `grid_goes_massless` `mollify` `Green function` `imaginary chaos` `harmonic chain`
- formulas: `2 ?sin\(πk/N\)` `cos\(p`
- where: Dec30/FreeString, Dec30/ThesisDirac, Dec24/GravityLaw, Dec28/CircleTime

### @horizon: Kerr, Myers–Perry and Schwarzschild black holes; event horizon, ergosphere, extremality
- plain: a spinning hole; its two horizons are the two roots of one quadratic
- names: `kerr_isVacuum` `surfaceGravity` `kerrBL` `horizon_radius` `mpMetric` `kp M a` `omp M a` `rp M a` `ergo_` `Kerr` `Myers.Perry` `ergosurface` `extremal` `BTZ` `Kottler` `Schwarzschild–de Sitter` `cosmological horizon` `deSitter_temperature` `isEinstein_hole` `AdsHole` `LateHorizon` `last_light` `hole_from_light` `even_ticks` `late horizon` `retarded time` `ringdown` `ultraspinning` `flat sheet` `black membrane` `pancake` `form_squares` `round_one` `shtuka_holes_never_flat`
- formulas: `M ?\^ ?2 - a ?\^ ?2` `√\(M² − a²\)`
- formulas, the twist over the boost: `1 ?/ ?(Real\.)?sinh` `potential_over_temperature` `prime_ratio` `omega_div_kappa` `conjRap` (also the averaged light of an era, `era_average`, and the kernel `KA` of the trace formula)
- where: Dec24/GravityLaw, Dec14/HorizonHecke, Dec23/QueensKerr, Dec22/HolePlacement, Dec25/HoleComplexTime, Dec25/TorusJoins, Dec27/HoleDirections, Dec29/KerrPhase, Dec30/HoleStretch, Dec30/HalfBoost, Dec31/DeSitterHole, Dec31/LateHorizon, Jan01/HoleSheet

### @censorship: weak and strong cosmic censorship; naked singularity; maximal globally hyperbolic development
- plain: whether what happens at a singularity can be seen from far away, and whether the data decide the whole future
- names: `CosmicCensorshipFails` `kerr_censorship` `no_overspin` `two_failures` `strong_fails` `weak_fails` `StrongCensorship` `WeakCensorship` `kerr_in_their_language` `Cauchy development` `Cauchy horizon` `cosmic censorship` `naked singularit` `HasDev`
- where: Dec31/VacuumCensorship, Dec25/ColeyProblems

### @nbody: Newtonian N-body problem; non-collision singularities; Painlevé's conjecture; Simon's problem BS1
- plain: whether stars that only pull on each other can fly apart in finite time
- names: `BS1A` `BS1B` `not_bs1A` `bs1B` `bs1A_to_five` `HasGlobalSolution` `PositiveVolumeEscape` `AlmostEverywhereComplete` `N-body` `Painlev` `FliesOff` `pair_closes` `floor_stops_it` `every_start` `energy_conserved` `virial` `any_lifetime` `leaves_newton` `einstein_gives_the_pull` `pull_is_gradient` `kepler_third` `kepler_exact` `light_circles` `push_needs_the_pair` `inverse_square_law` `newton_acceleration` `pointMass` `quantum_floor` `bs1A_through_five` `six_fly_off` `simon_is_false` `painleve` `lasts_iff` `semiclassical_escape` `six_entangle` `gaussian_halting_probability` `survival_not_computable` `survival_irrational` `computable_iff_five` `newton_solves_halting` `end_not_computable_from_start` `ComputableReal` `PrefixMachine` `nobody_gets_to_infinity` `no_force_gets_to_infinity` `speed_lt_light` `flight_iff_no_limit` `limit_every_start` `limit_ends_iff` `longest` `silent_ring` `ring_moves` `FlightWaves` `first_silent` `source_diverges` `strain_is_the_well` `strain_capped` `PairFalls` `pair_falls` `fall_iff_limit` `flight_or_fall` `fall to the centre|relativistic collapse` (also: maximal solution, longest motion, collision singularity, regular polygon of bodies, relative equilibrium, Maxwell's ring, waves of the flight, gravitational waves of N bodies, halting problem, halting probability, Chaitin's Omega, computable real number, uncomputable, speed limit, faster than light, special relativity, relativistic momentum, relativistic mechanics, cosmological constant's push, vacuum energy and orbits, Kottler orbits, Newton's law, inverse-square law, Kepler's third law, orbits, Poisson's equation, Newtonian gravity, three-body problem, binary, Kepler's similarity, Lagrange–Jacobi identity, von Zeipel, escape in finite time, hydrogen's lowest level)
- where: Jan01/ShrinkingPair, Dec24/GravityLaw (`Linearised/Newton.lean`), Dec31/ThesisCh4 (`kepler_4`, `kepler_9`), Dec31/SixBodies, Dec25/ColeyProblems, Ports/OpenaiErh/OAI/MathematicalPhysics/NewtonianGravity

### @penroseprocess: Penrose process; superradiance; Christodoulou's irreducible mass
- plain: how much of a hole's energy its spin lets you mine
- names: `Penrose process` `superradian` `mined_eq_stiffness` `christodoulou` `irreducible mass` `extractable_le` `pairStiff` `penrose_kerr`
- formulas: `1 − 1/√2`
- where: Dec24/PenroseProcess, Dec25/ColeyProblems

### @hawking: Hawking radiation; Bogoliubov coefficients; greybody factors; mode stability
- plain: a hole glows, and how much of the glow gets out
- names: `electron_at_horizon` `electron_number` `atHole` `hole_spin_half` `spin_half_number` `spin_half_le_one` `Hawking radiation of fermions` `fermi_of_bogoliubov` `hawking_` `Bogoliubov` `greybody` `noMode` `exists_hole_scattering` `Whiting` `Teukolsky` `Planck` `occ_planck` `occupation`
- where: Jan01/Pauli (Hole), Dec24/GravityLaw, Dec25/RootIILimit

### @thermo: Black-hole thermodynamics; first law; Bekenstein–Hawking and Cardy entropy
- plain: heat, temperature and disorder of holes, universes and lattices, with one bookkeeping law
- names: `first_law` `smarr` `cardy` `komar_mass` `komar_spin` `entropy_of_action` `three_bodies` `hole_entropy` `FabricEntropy` `KerrCFT` `Bekenstein` `zeroth_law`
- where: Dec14/FabricEntropy, Dec14/KerrCFT, Dec14/HorizonFreeEnergy, Dec25/RootIILimit, Dec30/HotHole, Dec31/LatticeWork

### @heat: Gibbs states; relative entropy; detailed balance; Bogoliubov quanta
- plain: the flip is the energy; heat is what the flips cost
- names: `flipRate` `heat_eq_occ` `flipEntropy` `gowdy_first_law` `HeatStep` `thermZ` `paysHeat` `Gibbs` `detailed balance` `KMS` `Hagedorn` `Shannon` `von Neumann` `Arrhenius`
- where: Dec25/RootIILimit, Dec25/PictureJoins, Dec23/ChemicalPotential, Dec30/ThesisCh5

### @hysteresis: Hawking–Page transition; Bose–Einstein condensation; first-order hysteresis
- plain: a hole remembers its phase exactly on the band between the two bounds; the loop's width is the gap
- names: `band_eq` `window_is_strip` `hawkingPage` `latent` `ladder_loop` `condensed_of` `hysteresis` `Hawking.Page` `two wells` `supercool` `Bose condens` `spinodal` `ads5_thermal`
- where: Dec28/Hysteresis, Dec14/HorizonFreeEnergy, Dec30/ConfinedPeak, Dec30/HotHole, Dec30/ThesisCh9, Dec27/Condensation

### @throat: Near-horizon geometry (NHEK, AdS₂); Jacobi polynomials; Gaussian quadrature; su(1,1) coherent states
- plain: the long neck of a hole near its horizon, and the sums that converge to it
- names: `jacobi_throat` `throat_gauss` `ThroatNodes` `ThroatLattice` `thetaA_S` `throat` `coherent state` `Gaussian throat`
- where: Dec29/JacobiThroat, Dec29/ThroatNodes, Dec29/ThroatLattice, Dec29/KerrPhase, Dec30/HermiteJoin

### @trapped: Photon sphere; light ring; Selberg's ¼; tempered spectrum
- plain: light that stands still on a prime's ergosphere; past a quarter it oscillates instead of dying
- names: `frequency_is_light` `trapped_on_line` `photonOrbit` `PenroseFocusing` `rp_iff_no_trapped` `rp_iff_rays` `light ring` `Raychaudhuri` `focusing` `waves_focus_as_matter` `pair_rate` `PulseRow` `selberg_quarter` `SelbergClassical` `Selberg eigenvalue conjecture` `lambda at least one quarter` `HyperbolicReal`
- where: Dec29/TrappedLight, Dec25/PenroseFocusing, Dec30/ConfinedPeak, Dec14/TreeTrapping, Jan01/GLnSelberg

### @ricci: Ricci flow; Perelman's entropy; Poincaré conjecture; one-loop renormalisation
- plain: a shape smoothing itself out; the same step as the coupling running with scale
- names: `Ricci flow` `ricciFlow` `RicciFlow` `Perelman` `one_force_two_laws` `universe_life` `purer_iff_mono` `RicciMirror` `Hamilton` `one_force_with_matter` `einstein_fluid_iff` `stiff_same_force` `static_iff` `shape_rings` `dust_runs` `radiation_runs` `maxwell_iff` `field_turns` `strength_kept` `field_flow_iff` `field_breaks_round` `standing_light` `round_again_iff` `back_to_round` `on_the_line` `crushed` `product_law` `flow_from` `flow_unique` `every_round_start` `stays_bounded` `three_endings` `across_meet` `ends_round` `ends_crushed` `ends_on_line` `every_shape` `some_field_on_line` `critical_field` `one_field` (also: critical field strength, threshold between two endings of a flow, long-time existence of the flow, magnetic field in a closed universe, Einstein–Maxwell on Bianchi IX, Yang–Mills flow, Ricci–Yang–Mills flow, Einstein's static universe, Eddington's instability, stiff matter, perfect fluid in a closed universe, Ricci flow with matter)
- where: Dec25/HalphenFlow, Jan01/MatterFlow, Dec29/RicciMirror, Dec30/FiveProved, Dec28/CurvatureBite

### @knot: Modular knots; Rademacher function; Dedekind sums; Ghys's theorem; Gauss linking integral; Hopf fibration
- plain: a closed bounce of the billiard is a knot, and the discriminant counts how often it goes round the trefoil
- names: `era_knot` `ghys` `ghys_dedekind` `reciprocity` `Rademacher` `Dedekind sum` `linking number` `trefoil` `Hopf` `dirac_string` `CollatzKnot`
- where: Dec29/EraKnot, Dec29/GhysLink, Dec29/DedekindSum, Dec28/HopfLink, Dec29/CollatzKnot

### @gaugeuniverse: Einstein–Yang–Mills on a closed Friedmann universe; homogeneous SU(2) field; sphaleron, meron; double-well potential; left-invariant frame of S³
- plain: the light of a closed universe is a gauge field that breathes the same way everywhere
- names: `GaugeUniverse` `IsGaugeUniverse` `IsYangMillsOn` `breathing` `gaugeStress` `stress_is_radiation` `static_iff` `pulse` `sphaleron` `Einstein–Yang–Mills` `double well` `Kottler` `Lovelock`
- where: Dec31/GaugeUniverse, Dec24/GravityLaw (Friedmann, BianchiNine)

### @universe: CPT-symmetric universe (Boyle–Turok); Friedmann equations; Landen transformation; gravitational entropy
- plain: a universe and its mirror through the bang, glued by a sign change of its size
- names: `turok_swap` `TwistedTime` `twisted_iff_never_turns` `potential_det` `twisted_iff_rotation` `recollapse_iff_boost` `modes_are_twisted_universes` `photon_recollapses` `gravitational entropy` `Friedmann` `LandenJoin` `universe_landen` `two sheets` `Boyle` `einstein_iff`
- formulas: `a ↦ −a` `a ↦ 1/a`
- where: Dec28/TwistedTime, Dec28/LandenJoin, Dec28/RadiationEntropy, Dec18/TurokCmHartnollMp, Dec28/FreeBoundary, Dec30/LightTravel, Dec31/OneLoop (UniverseTransfer: the potential is det(a² − T_K))

### @radiation: Stefan–Boltzmann law; blackbody on the three-sphere; Eisenstein series E₄
- plain: the warm light filling a closed universe, counted mode by mode
- names: `shy_filled` `fermi` `stefan_boltzmann` `light_count` `scalar_exact` `RadiationEntropy` `Casimir` `gas_first_law` `weyl_complete` `planck_moment` `gas_energy_dim` `heat_three_is_zeta` `Planck's integral`
- where: Jan01/Pauli (Warm), Dec28/RadiationEntropy, Jan01/BubbleChain (Planck: `∫xᵏ/(eˣ − 1) = k! ζ(k + 1)` in every dimension)

### @pairwaves: Gravitational waves of a binary; quadrupole formula; retarded (outgoing) wave; Green's function of the wave equation; Kirchhoff's potential; Hertz potential; Lorenz (de Donder) gauge; dipole radiation; tensor virial theorem; conserved stress-energy of N bodies
- plain: the waves of two bodies that circle each other, what cancels and what adds
- names: `PairWaves` `source_vacuum` `outgoing_wave` `hertz_vacuum` `lorenz_vacuum` `first_cancels` `light_dark_iff` `second_adds` `moment_double` `pair_wave_vacuum` `face_on` `edge_on` `half_turn_iff` `strain` `binary` `two bodies` `ret_wave` `einstein_with_source` `far_field` `stress_is_moment` `quadrupole_formula` `bodies_stress` `pair_quadrupole` `above_the_orbit` `wide_pair` `lorentz_on_star` `star_is_wave` `quaternions_give_the_pair` `tone_on_the_rung` `tone_is_frobenius` `cross_curv` `plus_curv` `pair_on_lattice` `both_alike` `gap_cube` `hand_length` `birefringence` `wave plate` `helicity flip` `solved` `solvedC` `every_kept_load` `cubic_is_shells` `KeptC` `green` `green_eq` `compact_load` `one_pair_alone` `pair_work` `same_source` `cellStar` `siteStar` `lattice Green's function` `Regge propagator` `radiates` `given` `given_sky` `given_nonneg` `pair_loss` `pair_loss_limit` `energy loss` `gravitational luminosity` `Peters–Mathews` `radiated power` `flux at infinity` `stress_in_field` `wave_weighs` `crossing_arrives` `Isaacson` `lattice_weight` `inspiral` `merger time` `coalescence` `chirp` `chirp mass` `orbital decay` `Hulse–Taylor` `twelve_listen` `icosahedron` `spherical design` `sky_lam` `sky_four` `radiation reaction` `Burke–Thorne` `2.5PN` `half` `half_wave` `half_near` `tideOf` `tide_gauge` `ownOdd_vacuum` `own_tide` `own_tide_near` `own_pull` `tide_metric` `pull_pays` `kepler_fifth` `quint` `slow_near` `adiabatic` `averaging` `falls_near` `falls_exist` `bodies_spiral` `tidal tensor` `half-retarded minus half-advanced` `perihelion` `periastron advance` `apsidal precession` `Mercury` `42.98` `lap_mean` `every_lap` `every_orbit` `orbit_shape` `exists_orbit` `relativistic anomaly` `arithmetic–geometric mean` `post-Newtonian` `1PN` `Einstein–Infeld–Hoffmann` `EIH` `firstL` `forced` `hole_first` `isotropic coordinates` `pairE` `lineE` `pairU` `any_lap` `onward` `pair_onward` `bodies_drift` `slow_nearU` `pair_spirals` `two_bodies_spiral` `effective one body` `symmetric mass ratio` `perturbation theory` `ricci tensor of a metric` `second-order Ricci` `quadRicci` `ricci_second` `slowMetric` `beyond_newton` `NewtonNext` `VacuumNext` `gravitomagnetic` `frame dragging` `superpotential` `bodies_vacuum` `Lorentz–Droste` `boosted Schwarzschild` `boost of the hole` `movedHole` `hole_moved` `matched asymptotics` `mass_fixed` `test particle Lagrangian` `light_action` `Euler–Lagrange` `Obeys` `first_body` `from_einstein` `Fokker action` `self-field` `motion of small bodies` `Einstein–Infeld–Hoffmann` `Gralla–Wald` `surface integral` `superpotential of Freud` `Landau–Lifshitz pseudotensor` `quasi-local momentum` `SmallBody` `ownField` `NormalAt` `normal coordinates` `Riemann normal coordinates` `ric_change` `lin_small` `balance` `inside_change` `own_mom` `body_balance` `body_falls` `body_geodesic` `body_at_rest` `fallAcc` `nextAcc` `geodesic equation to first post-Newtonian order` `fall_next` `act_next` `own_field_law` `gyroscope` `spin precession` `Fermi–Walker transport` `parallel transport of a vector` `Mathisson–Papapetrou–Dixon` `angular momentum flux` `Komar integral` `ADM angular momentum` `gravitomagnetic dipole` `Lense–Thirring` `spin of Kerr` `SpinningBody` `spinField` `turn_change` `spin_flux` `dipole` `spin_kept` `carry` `carry_pullback` `metric compatibility along a curve` `pair_d` `spin_carried` `kerr_spin` `spin_at_rest` `rigid body in general relativity` `Tumbles` `FallingTop` `falling_top` `falls_iff` `falling_racket` `falling_turns_over` `falling_read` `trace_zero_turns` `frobenius_turns_over` `geodetic effect` `de Sitter precession` `Thomas precession` `Schiff` `Gravity Probe B` `gravity_probe` `spin–orbit coupling` `spin–spin coupling` `Barker–O'Connell` `spin precession of a binary pulsar` `comoving frame` `symbols_turn` `arrow` `arrow_length` `turnRate` `spin_turns` `body_pull` `body_curl` `spin_curl` `body_rate` `two_spins_turn` `one_lap` `polar_mean`
- formulas: `32/5 m₀²m₁²(m₀ + m₁)/r⁵` `5 r⁴/(256 m₀m₁M)` `Ω^(11/3)` `1/5` `½ ∫ T ∂h` `256 cayley = 192 − 12 S₁ + S₃` `4 m₀m₁/(r R)` `g(t − R)/R` `−4π f` `∫ f(t − |z|, x − z)/|z|`
- where: Jan01/PairWaves, Jan01/ShrinkingPair (Einstein: Kepler), Dec24/GravityLaw (Linearised)

### @sidebyside: Several bodies in general relativity; pp-wave; Bonnor beam; Aichelburg–Sexl shock wave; Kerr–Schild superposition; holomorphic force; residue, holonomy of a loop; multipole moments
- plain: any number of bodies side by side at the speed of light, an exact solution, and what a loop round them reads
- names: `SideBySide` `empty_iff_holomorphic` `bodies_empty` `bodies_force` `side_by_side` `push_zero_iff` `ricci_const` `beam` `Holonomy` `holonomy` `loop_reads_energy` `strain_is_holonomy` `pair_turns` `ring_turn` `ring_silent` `rest_iff_dark` `dark_inside` `dark_count` `ksMetric` `many bodies` `N bodies` `multi-body` `parallel light` `Gauss–Lucas`
- formulas: `Σ m_j/(ζ − a_j)` `∮ ζⁿ` `2πi Σ m aⁿ`
- where: Jan01/ShrinkingPair (SideBySide, Holonomy, Ring), Dec24/GravityLaw (MyersPerryVacuum/KerrSchild), Dec26/DiracTwistor (HoleFields), Jan01/PairWaves

### @twoholes: Two black holes at rest; Weyl metric; static axisymmetric vacuum; Bach–Weyl; Israel–Khan; Curzon; conical singularity, deficit angle, strut; force between two black holes
- plain: two black holes that do not move, and the angle between them that does not close
- names: `TwoHoles` `holes_empty` `one_hole` `axis_angle` `nobody_rests` `two_push` `newton_far` `blows_up` `cross_ratio` `gap` `Weyl` `weyl_vacuum_iff` `still_iff` `Rods` `ends_empty` `slope_S` `deficit` `strut` `two slow bodies` `double black hole` `exact force`
- formulas: `m₀ m₁/(d² − (m₀ + m₁)²)` `2π e^G` `−e^{2ψ} dt²`
- where: Jan01/ShrinkingPair (Weyl, Rods, TwoHoles), Dec24/GravityLaw (Calculus/Diagonal: `ricci_diagExp`)

### @chargedholes: Reissner–Nordström; Einstein–Maxwell; electrovacuum; Majumdar–Papapetrou; extremal charged black holes, BPS, no-force condition; Harrison transformation
- plain: charged black holes at rest, the pull less the push, and bodies that rest by themselves because the two are equal
- names: `StaticLight` `electric_iff` `light_stress` `IsElectric` `ChargedHoles` `charged_empty` `charged_holes` `one_charged` `charged_force` `force_vanishes` `boost_square` `Balanced` `balanced_iff` `balanced_bodies` `between_regular` `hang_iff` `ChargedFall` `charged hole` `charge equal to mass` `Maxwell on a metric`
- formulas: `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)` `1 − 2m/r + q²/r²` `m² − q²` `−V⁻² dt² + V² dx²`
- where: Jan01/ShrinkingPair (StaticLight, ChargedHoles, Balanced), Dec31/GaugeUniverse (the gauge field on a metric), Jan01/OneAction (EinsteinMaxwell, on the lattice)

### @driftingholes: Slow motion of extremal black holes; moduli space metric, geodesic approximation (Manton, Ferrell–Eardley); capture, critical impact parameter; coalescence; velocity-dependent force; Maupertuis, Jacobi metric
- plain: charged holes that hold still by themselves and pull on each other when they move; when two merge and when they pass
- names: `SmallMoves` `work_kept` `speed_law` `push_law` `path_is_shortest` `room` `conf` `geodesic_conf` `MergeOrPass` `merge_or_pass` `Valley` `Radial` `drift` `two_holes` `equal_holes` `slow_small` `small_merges` `merger` `scattering` `two bodies that move`
- formulas: `V³ (2 + w V)` `(1 + M/r)³ − 2μM²/r³` `(3 + √3)/2` `3√3/2`
- where: Jan01/ShrinkingPair (SmallMoves, MergeOrPass, Balanced), Dec24/GravityLaw (KerrGeodesic/General)

### @pairmaking: Pair production and annihilation; Stueckelberg–Feynman antiparticle; CPT of a charged path; Klein paradox, Dirac sea, Schwinger threshold; generalised ergosphere (Denardo–Ruffini); electric potential of the horizon, charged superradiance
- plain: an electron and a positron out of light or out of a field; the positron is the electron backward in time; what it costs
- names: `PairMaking` `backward_is_anti` `energy_back` `never_turns` `two_bands` `pair_cost` `pair_mass` `light_needs_a_partner` `free_pair_iff` `partner_stays` `partner_near` `edge_potential` `edge_tanh` `free_somewhere_iff` `no_own_kind` `gas_rests_iff` `gas_or_pairs` `antimatter` `positron` `1.022 MeV`
- formulas: `2/V` `(e + 1)/(e − 1)` `M(e − 1)/2` `q/r₊ = tanh (α/2)` `|μ| < ε`
- where: Jan01/ShrinkingPair (PairMaking, Balanced, ChargedHoles), Dec23/ChemicalPotential (ChargedGas, HawkingPotential), Dec24/PenroseProcess, Jan01/LightVortex (EnergySpin, Winding), docs/DERIVATION_CHAIN_CLEAN.md §2.3.9

### @howoften: Schwinger pair production rate; Landau–Zener formula, adiabatic transition; parabolic cylinder (Weber) function; Dirac equation in a constant electric field; vacuum persistence; Breit–Wheeler, threshold of pair production (1.022 MeV)
- plain: how often an electron and a positron come out of an electric field; what energy light needs to make them; neutrinos made at the big bang
- names: `OneWave` `chance` `Wave` `middle` `ElectronWave` `electron_chance` `dirac_plane` `sea_to_air` `levels` `bang_chance` `HowOften` `how_often` `made_eq` `across_sum` `none_at_all` `no_mass` `edge_exponent` `LightPays` `light_pays_iff` `light_must_bring` `two_rays` `rest_gives_two` `tunnelling through the gap` `Dirac sea`
- formulas: `e^(−πκ²)` `ε²/(4π³) · e^(−πm²/ε)` `2m + 2m²/M` `Σ e^(−jπm²/ε)/j²` `ε²/(24π)` `e^(−πp²/γ)`
- where: Jan01/ShrinkingPair (LightPays, OneWave, ElectronWave, HowOften, PairMaking), Dec24/GravityLaw/Bogoliubov (Gamma, Spectral), Nov08/ThetaOrbits (`hasSum_lattice`), docs/DERIVATION_CHAIN_CLEAN.md §2.3.9, literature/papers/boyle2018neutrinodm.md

### @chargedthroat: Near-horizon geometry AdS₂ × S² (Bertotti–Robinson); charged Klein–Gordon equation, Whittaker function; Schwinger effect of an extremal Reissner–Nordström black hole; Breitenlohner–Freedman bound; charged superradiance
- plain: the space at the edge of a charged hole, and how many pairs its own field makes
- names: `HalfTurn` `arc` `ThroatWave` `far_end` `comes_back` `number` `Throat` `throat_exact` `ChargedWave` `at_rest_iff` `throat_wave` `round_every` `hole_makes` `border` `large_hole` `flat_limit` `rate_there` `waves_exist`
- formulas: `V = M/r` `1/4 + u² = (qM)² − (mM)² − n(n + 1)` `(e^(−2π(L − u)) − e^(−2π(L + u)))/(1 + e^(−2π(L + u)))`
- where: Jan01/ShrinkingPair (HalfTurn, ThroatWave, Throat, Balanced, HowOften), Dec24/GravityLaw/Bogoliubov (Gamma), Dec24/GravityLaw/Greybody (the same for a spinning hole; `Extremal.lean` at its fastest); the throat of scales is `@throat`

### @fullsea: Dirac sea, second quantisation; Slater determinant, one-body operators, free fermions; Bogoliubov transformation (two-mode), canonical commutation relations; vacuum mean number
- plain: why the chance of a wave is a number of pairs: the full sea as one wave, and the field at a charged hole
- names: `FullSea` `one_sea` `overlap` `above_slater` `none_slater` `seaWave` `lifted` `places_left` `none_lifted` `CountsPairs` `mix_ccr` `mix_mean` `forced` `field_exists` `extra_is_pairs` `pairs_from_nothing`
- formulas: `|A|² − |B|² = 1` `Σ 2 e^(−π(m² + p²)/ε)` `∏ (1 − e^(−π(m² + p²)/ε))²`
- where: Jan01/ShrinkingPair (FullSea, CountsPairs), Jan01/Pauli (Exclusion, Stable), Dec24/GravityLaw/Bogoliubov (Fock)

### @onelaw: Monodromy of a second-order wave equation, regular singular point, Stokes and connection coefficients; quasinormal modes and scattering from monodromy; Klein–Gordon equation in a constant electric field, scalar Schwinger effect, parabolic cylinder (Weber) functions
- plain: one law behind Hawking's number, the charged hole's and the uniform field's: a full turn about the far end multiplies the wave by `e^(−2πl)`; a particle without spin in a uniform field
- names: `OneLaw` `one_law` `half_is_full` `loss` `hawking_law` `hole_why` `hole_law` `hole_number` `hole_closed` `electron_after` `electron_law` `electron_number` `spinless_half` `spinless_law` `spinless_number` `SpinlessField` `no_spin` `without_spin` `watson` `q_flip`
- formulas: `⟨w, M w⟩ = e^(−2πl) ⟨w, w⟩` `φ″ + (b + x²) φ = 0` `e^(−πb)` `1 + e^(−πb)` `(e^(2πu) − e^(−2πu))/(e^(2πL) + e^(−2πu))`
- where: Jan01/ShrinkingPair (OneLaw, SpinlessField, ThroatWave, HalfTurn, OneWave), Nov22/HeckeTouch (HawkingRungs), Dec24/GravityLaw/Bogoliubov

### @electronhole: Dirac equation in Majumdar–Papapetrou and Bertotti–Robinson (AdS₂ × S²) space, spin connection of a static conformastatic metric; spinor spherical harmonics, κ quantum number; fermionic Schwinger effect and no superradiance at an extremal charged hole; canonical anticommutation relations, fermionic Bogoliubov transformation
- plain: electrons from a charged hole: Dirac's equation at its edge, what comes back, the number of pairs, and the sum over all the ways to turn
- names: `DiracRest` `still` `spin_still` `dirac_still` `dirac_rest_iff` `SpinWave` `Two` `falls_far` `comes_back_less` `numberE` `spin_law` `spin_number` `ElectronHole` `Spun` `spun_up` `spun_down` `hole_dirac` `hole_makes_electrons` `mix_rule` `forced` `field_exists` `electrons_from_nothing` `HoleCount` `all_ways` `same_rate` `steps`
- formulas: `N = (e^(2πu) − e^(−2πu))/(e^(2πqM) − e^(−2πu))` `u² = (qM)² − (mM)² − k²` `|A|² + |B|² = 1` `ε²/(4π³) e^(−πm²/ε)` `ω_(ABC) = δ_(AC) w_B − δ_(AB) w_C`
- where: Jan01/ShrinkingPair (DiracRest, SpinWave, ElectronHole, HoleCount), Dec26/DiracTwistor (DiracCurved)

### @interference: Interference; superposition; sum over paths; path integral; decoherence; visibility; which-way record; dephasing
- plain: two ways to one place add as amplitudes; a record or a long look takes the fringes away
- names: `all_paths` `two_ways` `fringes` `seen` `visibility` `no_fringes` `pattern_follows` `fringes_wash` `time_reads` `time_is_snap` `path_sum` `sum_over_paths` `told_alone` `record_iff` `readout` `snap` `superposition` `born_conservation` `round_trip` `pair_min` `density_is_fringes` `wave_is_two_ways` `readout_is_time` `grating` `slits` `powers_are_gratings` `factor_is_last_light` `only_four` `steps_iff` `three_ways` `visibility_le` `ways_causal` `two_lights` `mass_is_fringes` `hop_is_left` `wilson_is_left` `wave_is_left` `gap_is_unequal` `points_are_left` `mass_is_left` `hole_bright_and_dark` `hole_reads_prime` `bright_or_dark` `code_energy` `ways_times_places` `macwilliams_is_fringes` `squeezed_code` `self_bright` `lattice_is_bright` `bright_shell` `bright_counts_primes` `hamming_counts_primes` `sigma_hecke` `bright_compress` `leech_at_prime` `leech_is_mass` `code24_split` `golay_split` `shears_interfere` `heckeSum_coeff` `theta_boost` `boost_link` `mass_shell` `form_moves` `one_action` `hecke_one_action` `one_action_pattern` `binary quadratic form` `root of a form` `Möbius action` `mass shell` `Hecke operator` `roots of unity` `Hecke relation` `compression` `dual code` `orthogonality of characters` `Hurwitz's theorem` `composition algebra` `division algebra` `cross term` `third term`
- where: Jan01/SchrodingerJoin (Interference, Washes), Dec30/MassRule (TurnCost), Jan01/OneConstant (Record), Jan01/Snap, Dec30/MeasurementFrobenius, Dec31/UniverseMix, Dec31/MixConverse, Jan01/ThesisCh11, Dec30/ThesisCh7 (PairInterference), Dec29/CollatzWindow (Interference), Jan01/InterferenceStitch, Jan01/LightStitch, Jan02/FourRungs

### @schrodinger: Schrödinger's equation; unitary evolution; Foldy–Wouthuysen; paraxial wave equation
- plain: how a quantum state moves in time: `i` times its rate is its energy
- names: `slow_spin` `lattice_follows` `hop_to_schrodinger` `dirac_to_schrodinger` `world_schrodinger` `hop_world` `current` `two_pictures` `Noether current` `schrodinger` `schrodinger_iff` `schrodinger_coef` `psi_schrodinger` `beam_wave` `turn_to_rest` `IsLatticeFlow` `IsUnfoldedFlow` `hasDerivAt_flow` `Schrödinger` `Schroedinger` `wave function` `hopping`
- where: Jan01/TorsionForms (Electron), Jan01/SchrodingerJoin, Dec24/GravityLaw (Evolution, UnfoldedLattice, Root), Dec25/RootIILimit (HeatWave, CausalCut), Dec26/GeneratorSquare, Dec25/PenroseFocusing (Lens), Dec30/ThesisDirac (RestClock), Jan01/ThesisCh11, intake/raw/thesis_other/11_qm_brandt_arithmetic/sage/01_schrodinger_from_fcc_hopping.sage

### @pauli: Pauli exclusion principle; Fermi–Dirac statistics; antisymmetric wave functions; degenerate Fermi gas
- plain: no two electrons in one state; exchange changes the sign
- names: `shy` `shy_filled` `primes_shy` `hole_spin_half` `spinHalfNumber` `Fermi–Dirac distribution` `occupation number` `two_kinds` `no_two_in_state` `slater_ne_zero_iff` `same_falls` `anti_least` `electron_is_anti` `sea_step` `one_full_state` `rule_is_sea` `fermion determinant` `one_price` `roots_alike` `chance_240` `delta_from_roots` `no_return` `light_law` `matter_law` `at_rest_two` `fermi_least` `packed_turns` `prime_once` `seaEnergy` `fermion_gas` `half_spin_silent` `exclusion` `Pauli` `fermion` `boson` `Slater determinant` `identical particles` `spin-statistics` `filled sea` `Dirac sea` `Fermi sea` `Fermi energy` `degeneracy pressure` `white dwarf` `squarefree`
- where: Jan01/Pauli, Jan01/CuspDressing (Sea, Price, Returns), Dec29/SpinSlip (the sea), Dec31/PrimonGas (Gas), Jan01/TorsionForms (Electron)

### @electronmass: Rest mass of the electron; hierarchy problem; gravitational coupling of the electron; Planck mass
- plain: how heavy the electron is, and why gravity is so weak on it: 107 golden steps below Planck
- names: `light_average` `forward_mass` `backward_mass` `forward_spread` `alpha_kept_moving` `any_light` `keeps_symmetry` `weight_fixed` `spreadMass` `change of the network` `trio_det` `alpha_kept` `added_const` `alone_det` `host_mass_limit` `twin_mass_limit` `sheet_mass_limit` `kernelMass` `negative twin` `two_sheets` `two_sheets_plain` `local_answer` `vacMass` `vacuum_trace` `vacuum_det` `vacMass_slope` `vacuum correction` `one-loop determinant` `predicted G` `rungMass` `depth_is_197` `two_forms` `rung_coupling` `rung_turns` `rung_hole` `electron_at_horizon` `atHole` `planck_from_alphaG` `electron_rung` `rung_stiffness` `tower_chords` `depths` `n_e` `n_e_formula` `alpha_G` `m_Pl` `electron mass` `phi^107` `φ^(-214)` `25/27` `4 + φ` `electron_line` `electron_bare_mass` `electron_slope` `E197` `level 197`
- where: Jan01/Pauli (Rung, Electron), Jan01/ThesisCh12 (Numbers, Stiffness, TreeJoins), Dec31/ThesisCh5 (HeckeTable), Dec30/ThesisDirac (ElectronLine, ElectronFlow, RestClock), docs/DERIVATION_CHAIN_CLEAN.md §9.1, docs/thesis_ch7 §7.3.2, docs/thesis_ch12 §12.1.2, intake/raw/thesis_lean_framework/Framework/Brandt/LeptonPhiDepth.lean

### @torsion: Einstein–Cartan theory; torsion bounce
- plain: a universe that spin turns round before it can collapse
- names: `electron_turns` `field_no_turn` `rest_spin` `every_direction` `axial torsion` `Kerlick` `Hehl–Datta` `Popławski` `spin fluid` `spin_bounce` `spin_turns` `torsion_is_fluid` `cartan_second` `cartan_empty` `TorsionForms` `TorsionBounce` `sheared_einstein` `torsion` `Cartan` `christoffel_unique` `christoffel_frame` `spinConn` `gamma_parallel` `t_torsion` `contorsion` `spin density` `ECKS`
- where: Jan01/TorsionForms, Dec29/TorsionBounce, Dec24/GravityLaw/BianchiNine (Frame), Dec26/DiracTwistor, docs/thesis_ch12 §12.1.6

### @ghost: Four-derivative scalar field; Krein space; Ward identity; Lee–Wick ghosts
- plain: a field with one negative-norm partner per mode, and a probability rule that still adds up
- names: `backward` `back_in_time` `backward_weight` `any_light` `bell_poly` `prograde` `retrograde` `backward in time` `trio_det` `pair_form` `pair_is_krein` `negative twin` `GhostField` `phi4_is_square` `Krein` `Ward identit` `ghost parity` `Bateman` `Born rule`
- where: Dec28/GhostField, Jan01/Pauli (Twin: the pair is hidden from light), Dec30/TreeStitch (LinksGravity), Nov17 (GhostHost), Jan01/GhostAsymmetry (the forward/backward time dilation, `mass_product`)

### @lightreach: Conformal time; particle horizons; the periods of a universe's elliptic curve
- plain: how far light goes from the bang, or toward it; for Boyle and Turok's round universe it is a period of its curve
- names: `conformal time` `particle horizon` `horizon radius` `Taub` `tortoise` `clock_inv` `aeon_length` `end_of_time` `life_of_lt` `conformalLength` `lightRate` `taub_no_horizon` `cone_lt` `tortoise_is_time` `EchoRay` `echo` `discretely self-similar` `finite_length` `curvature_is_periodic` `both_signs` `Kretschmann exponent`
- where: Dec25/AeonCurve, Dec28/TwistedTime, Dec24/GravityLaw, Dec25/HalphenFlow, Dec30/LightTravel, Jan01/EchoRay

### @twistor: Twistors; conformal cyclic cosmology; aperiodic tilings; gravitational collapse of the wave function
- plain: Penrose's ideas, each as a theorem on the tree's objects
- names: `twistor` `PenroseSky` `AeonCurve` `PenroseTiles` `PenroseCollapse` `PenroseFigures` `crossover` `spin network` `Escher`
- where: Dec25/PenroseTwistor, Dec25/PenroseSky, Dec25/AeonCurve, Dec25/PenroseTiles, Dec25/PenroseCollapse, Dec25/PenroseFigures, Dec26/HalfTurns, Dec26/DiracTwistor, Dec25/HoleQuasicrystal

### @desitter: Flux vacua; de Sitter minimum; M-theory on G₂; Kac–Moody E₁₀
- plain: a certified resting place of an eleven-field energy landscape, with its fluxes in E₈
- names: `exists_deSitter_minimum` `ReferenceWell` `FluxQuantumNumbers` `fluxes_in_E8` `de Sitter` `E₁₀` `M.theory`
- where: Dec21/FrontierDeSitter

## Gauge theory

### @lattice: Wilson lattice gauge theory; transfer matrix; reflection positivity; Osterwalder–Schrader axioms
- plain: the strong force on a grid, and the operator that moves it one tick in time
- names: `wilsonAction` `boxZ` `periodZ` `transferKernel` `transfer_hasRatio` `reflection positiv` `Osterwalder` `Wightman` `JointExistence` `OpenaiLawBridge` `suGauge` `mass_gap_of`
- where: Dec23/TransferOperator, Dec24/TransferCluster, Dec24/OpenaiLawBridge, Dec24/OSFields, Nov17/YmGapNewer

### @gap: Mass gap; spectral gap of the transfer operator; exponential clustering
- plain: the lightest thing above empty space has a definite weight, the same in every large box
- names: `UniformGap` `StrictRoot` `SmallBox` `HasRatio` `CircleUniformGap` `physGap` `boxDefect` `cubeDefect` `SmallExcess` `WeakExcess` `BoundedExcess` `FarSlices` `ChainOpen` `massGap` `spectral ratio` `no negative plane` `condensate` `clustering` `one box` `past extremal` `slow hole` `Cheeger` `bottleneck` `conductance` `uniformGap_iff_noBottleneck`
- ym_gap: `SliceRatio` `RatioBaseAt` `PeriodRate` `OwnStart` `HasMassGap` `WordLossContraction` `CompressionAt` `DoublingBoundAt`
- where: Dec23/OneBox, Dec25/PatchGap, Dec25/SpectralWeight, Dec29/PatchBox, Dec29/PatchWide, Dec29/SU3Floor, Dec28/OneTorusChain, Dec28/BoundedExcess, Dec27/Condensation, Dec27/OwnTorus, Dec25/YmChainJoins, Dec25/YmGapSupplied, Dec29/YMLight, Dec25/IndexFlow, Dec31/CurvatureGap, Jan01/Bottleneck

### @onepoint: Yang–Mills quantum mechanics; constant gauge fields, zero modes, `x²y²` model; flat directions; Simon's theorem; Rellich–Kondrachov compactness; Perron–Frobenius
- plain: the colour field at one point of space, held by what does not commute, and light, which is not held
- names: `ColourPoint` `colour_at_one_point` `commutator_holds` `gap_scaling` `gap_pos` `level_scaling` `vacuum_colourless` `light_no_levels` `compact_form` `Confines` `first_lt_second` `potential_is_strength`
- formulas: `−(g²/2) Δ + (1/2g²) Σ |A_i × A_j|²` `g^(2/3)`
- where: Jan02/ColourPoint, Dec31/GaugeUniverse (the classical field)

### @colourroot: Einstein–Yang–Mills, Bianchi IX with an SU(2) field; electric and magnetic walls of the cosmological billiard; quantum cosmology with matter; Wheeler–DeWitt with a gauge field
- plain: the colour field at one point of a universe that moves: near the singularity the table does not feel it
- names: `ColourRoot` `gravity_and_colour_at_one_point` `walls_with_colour` `einstein_colour_iff` `yangMills_colour_iff` `field_wall` `tendsto_with_weight` `alongAll` `mag` `loadA` `joint` `sol`
- formulas: `e^(2b_i) (π_i² + B_i²)` `φ_i − φ_j φ_k` `½ e^(4b_i)`
- where: Jan02/ColourRoot, Jan02/ColourPoint, Jan01/MatterFlow (one colour), Dec31/GaugeUniverse, Dec24/GravityLaw/QuantumWalls (gravity alone)

### @lightcircle: Einstein–Maxwell Gowdy metrics; Bonnor transformation; electromagnetic field on T³; sigma model for electrovacuum; Root II with light
- plain: light is gravity's second polarisation, and the quantum circle of tables follows it
- names: `LightCircle` `lit_iff_vacuum` `partP` `partL` `backP` `backL` `rootIILight` `EveryLit` `OnlyLit` `LitPair` `one_state` `place` `light_is_followed`
- formulas: `(τ − P)/2` `(λ + τ − 2P)/4` `ψ + i e^((P − τ)/2)`
- where: Jan02/LightCircle, Dec31/RipplesLight (streams of light), Jan01/ShrinkingPair (`IsLit`), Dec24/GravityLaw/Gowdy

### @block: Renormalisation group; block-spin transformation; Migdal–Kadanoff recursion
- plain: look at the grid from twice as far away
- names: `Purer` `PurityStep` `MKPurity` `mkStep` `mkIter` `OneStepAbove` `MoveRateAbove` `DoublingStep` `RunStep` `twLoss` `decimation` `defB` `CompressionAt` `bond.?moving` `D_sandwich` `ShellDrop` `Migdal` `Kadanoff` `blocking` `renormali[sz]ation` `coarse box` `same table`
- where: Dec27/PurityStep, Dec27/SameTable, Dec25/WeakCoupling, Dec25/MagneticPath, Dec25/FixedBox, Dec27/WallDrop, Dec30/FiveProved, Dec30/SwapGrowth, Dec29/FractalFabric

### @running: Asymptotic freedom; beta function; dimensional transmutation
- plain: the coupling changes with the scale you look at
- names: `RunBound` `core_window` `Z_zero` `hatBeta` `twoLoop` `coupling_ricciFlow` `drop_lt_running` `coreAt_tendsto_zero` `steps_sharp` `CurvatureBite` `asymptotic(ally)? free` `beta.?function` `running coupling` `dimensional transmutation`
- formulas: `11 ?/ ?\(?24` `51 ?/ ?121` `11 log 2`
- where: Dec28/CurvatureBite, Dec29/ZeroFree, Dec29/YMLight, Dec25/RootIILimit, Dec30/ThesisCh9, Dec30/FiveProved

### @flux: 't Hooft flux; centre symmetry; electric–magnetic duality; Z_N one-form symmetry
- plain: a twist you can feel only by going all the way round
- names: `fluxZ` `fluxFrac` `noFluxZ` `oddWrap` `boxWTw` `chargedFrac` `wordZ` `twistRatio` `CentreFlux` `faceCode` `seam` `'t Hooft` `hard twist` `vortex` `centre flip` `electric flux` `Pfaffian` `twisted_torus_gap` `twLoss` `twRatio` `heat inequality` `heat_fails_centre` `twWord` `cotorus` `wrap` `twisted_area` `piece_card_ge` `gaugeSumTw` `vortex sheet` `twist_cost`
- formulas: `n 0 \* n 5` `n₀n₅` `Fin 6 → ZMod 2`
- where: Dec24/CentreFlux, Dec24/FluxSpectrum, Dec24/OneLinkSphere, Dec25/TwinObjects, Dec25/VortexJoins, Dec29/TwistedTorus, Dec29/CentreDuality, Dec29/FabricDuality, Dec30/FiveProved

### @arealaw: Quark confinement; Wilson's area law; string tension; Tomboulis–Yaffe inequality
- plain: pulling two charges apart costs the same for every step, so they never come free
- names: `PrimePlaquette` `returnLaw` `exactLaw` `returns_are_area` `exact_tension` `network_is_even_half` `wilson_area` `pairStiff` `stiffness` `tension_` `vortexArea` `blocked_flux_area` `cusp_below_wilson` `area law` `string tension` `Wilson loop` `Polyakov` `confine` `Tomboulis` `static charge` `string_two_sides` `wilson_loop_area` `Durhuus` `Cao, Nissim`
- where: Dec31/PrimePlaquette, Dec31/CurvatureGap, Dec25/ToricCode, Dec24/PenroseProcess, Dec27/ColourClimb, Dec27/ClosedLine, Dec25/WeakCoupling, Dec18/SethWilsonNotes

### @foldedlight: Twisted boundary conditions; 't Hooft flux; momenta in steps of 2π/Nl; field theory on a noncommutative torus
- plain: gluons are folded light: eight gluon fields on a small box are one field of light on a box three times as wide
- names: `FoldedLight` `fold` `spread` `folded_light` `fold_mul` `gluon_wave` `lowest_closes` `folded light` `coloured light` `wilson_folded` `mst` `star product` `four lights` `four_lights` `bracket_size` `line_wilson` `centre_wilson`
- formulas: `X(x+u) = C X C⁻¹` `gl c · gl d = ω^(…) gl (c+d)` `(2π/3l)²`
- where: Jan01/FoldedLight, Jan01/CrystalStep (Flux), Dec29/TwistedTorus (Waves, SU(2))

### @glueball: Glueball mass; strong-coupling expansion
- plain: the lightest lump of pure force: four links round one square
- names: `mass_four_links` `glueball` `lightest state` `ColourOrbits` `PrimeOrbits` `four links` `one_quark_su3` `quarkLink` `first_orbit_su3` `crystal step` `time along the diagonal` `wave_decay` `action_gap` `phase_gap` `levels_meet` `Laplace on SU(3)` `Haar measure near 1` `CrystalMorph` `colour morph` `stepOf_eq_tan` `rr_wick` `slow_is_strong_rung` `centre_lift` `clock_shift_bound` `held_pair` `held_step` `end_face_flux` `su2_colours` `modes_x` `flat_y` `face_hessian` `end_hessian` `colour_morph` `Wick half-turn` `held colour lifts the centre` `morph_ends_on_shtuka` `recursion_iff_circle` `recursion_iff_velocity` `step_is_speed` `step_floor` `step_eq_cayley` `tower_floor_is_step` `slow_links_are_T3_floor` `su2_end_is_T2_floor` `alpha_network_crystal` `alpha_spectrum_crystal` `colour_network_crystal` `ihara_norm` `crystal step is the Ihara circle` `Cayley map` `compression_to_e8` `photon_step` `step_compress` `alpha_base_is_compression_roots` `band_is_crystal_roots` `alpha_network_band` `compression from 32 to E8`
- where: Dec27/ClosedLine, Dec27/ColourOrbits, Dec27/PrimeOrbits, Jan01/QuarkFirst, Jan01/CrystalStep, Jan01/CrystalMorph

### @instanton: Fractional instantons; self-dual fields; topological charge ½
- plain: a clog in the flux that will not drain; its price tends to π²
- names: `clog` `clog_limit` `cheapest_one_hand` `instanton` `self.dual` `topological charge` `hands_le` `farPrice` `one hand` `clog_floor` `box_action_floor` `Z1_explicit` `tunnelling rate` `'t Hooft flux`
- where: Dec29/DiracHands, Dec29/FractalFabric, Dec29/KerrClog, Dec29/TwoEnds, Dec31/OneLoop (ClogBox: the floor on the box `t × a × l × l`, `2tal²/P²`)

### @leeyang: Lee–Yang zeros; Vitali's theorem; analyticity in the coupling
- plain: where a system's partition function can vanish; no zeros near the real line means no phase change
- names: `NoZeros` `leeYang` `LeeYang` `gap_of_noZeros` `Lee.Yang` `Vitali` `strip_sites` `Asano` `gap_iff_strip` `noZeros_curvature` `MixTo`
- where: Dec31/CurvatureGap, Dec29/ZeroFree, Dec29/GapStrip, Dec29/GapToStrip, Dec23/RotorLeeYang, Dec14/HeckeLeeYang

### @actionbound: Feynman–Hellmann; derivative of the gap in the coupling
- plain: how much less energy the lowest excited state has than empty space
- names: `ActionBound` `LowestBound` `StateAction` `mean action` `gap_of_bound` `gap_of_lowest`
- where: Dec29/ActionBound, Dec29/StateAction

### @influence: Dobrushin uniqueness; Poincaré and log-Sobolev inequalities; Bakry–Émery
- plain: how much one link's choice sways its neighbours; too little sway and there is a gap
- names: `uniformGapW_of_infl` `loss_space` `loss_time` `Dobrushin` `ShenZhuZhu` `Poincar[ée] inequality` `log.Sobolev` `Bakry` `slab_forget` `EndLoss` `LipInfl` `mean_sub_le` `curvature_sum` `Ricci` `poincare_every_box` `parallel transport` `logSobolev_link` `logSobolev_of_ratio` `poincare_link` `poincare_haar` `specialUnitaryHaar_logSobolev_matPoly` `suGamma2` `Holley.Stroock` `carré du champ` `entropy`
- where: Dec31/CurvatureGap, Dec25/SpectralWeight, Dec25/PatchGap, Dec29/PatchWide, Dec29/SU3Floor, Dec29/YMLight, Dec30/FiveProved

### @rotor: O(N) and principal chiral models; Heisenberg model; Mermin–Wagner
- plain: arrows on a grid pulling on their neighbours; in two dimensions they always forget
- names: `rotorGap2D` `RotorGap` `leeYangRotors` `rotor` `spinor_sheet` `Heisenberg` `principal chiral` `D.Ambrosio`
- where: Dec23/RotorGap, Dec23/RotorLeeYang

### @ym2d: Two-dimensional Yang–Mills; Migdal's formula; Witten's volumes of flat connections
- plain: the strong force on a flat sheet, solved exactly; its area turns into the zeta function
- names: `uniformGap2D` `migdal_torus` `mellin_ymTorus` `YangMillsTheta` `flat connection` `Narasimhan` `TorusContinuum` `heat kernel`
- formulas: `Γ\(s\)ζ\(2s\)` `ζ\(2g − 2\)`
- where: Dec24/TwoDTransfer, Dec22/YangMillsTheta, Dec24/FlatConnections, Dec24/TorusContinuum, Dec24/OneLinkSphere, Dec25/HurwitzGauge

### @colour: Non-abelian gauge group; SU(N) representations; commutators against abelian light
- plain: turns that do not commute, which light does not have
- names: `light_balanced` `light_stays` `swap_price` `free_iff` `colour_sum` `baryon` `CarriedColour` `two_turns` `commutator` `abelian` `U\(1\)` `gluon` `non.?abelian` `colour frame` `Clebsch` `ColourGlue`
- formulas: `U ?\* ?V ?\* ?U⁻¹`
- where: Dec28/CarriedColour, Dec28/FreeTurns, Dec23/CubeGlue, Dec24/ColourLattice, Dec25/WeakCoupling, Dec27/DefectClimb

### @higgs: Higgs mechanism; symmetry breaking SU(N+1) to SU(N)
- plain: hold one colour still, and what turns against it gets a mass
- names: `ColourMorph` `HeldGap` `gap_held` `HiggsTorus` `Higgs` `held colour`
- where: Dec29/ColourMorph, Dec25/HiggsTorus

### @heckegauge: Class functions on SU(2); Satake parameters as gauge weights
- plain: number theory's angles used as the strong force's links
- names: `hurwitz_loop` `hurwitz_torus` `HeckeAngleLaw` `couplingStar` `matched_uniformGap` `wilson_of_wave` `wilson_of_loeffler` `ClassGaugeBridge` `WilsonBessel` `r1_couplingStar`
- where: Dec25/HurwitzGauge, Dec24/HeckeCoupling, Dec13/ClassGaugeBridge, Dec14/HeckeAngleLaw, Dec14/HeckeGauge, Dec16/WilsonBessel, Dec16/WilsonHecke, Dec18/SethWilsonNotes, Dec29/LoefflerSU3

## One statement for both

### @ramanujan: Ramanujan–Petersson conjecture; Deligne's bound; Hasse–Weil bound; Ramanujan graphs; temperedness
- plain: at each step, everything but the uniform state shrinks as fast as it possibly can
- names: `RamanujanPetersson` `RamanujanAt` `ramanujan_iff` `rp_iff` `every_level_root` `band_iff` `WaveDoors` `SymPowBorn` `symTrivial` `paysHeat` `boundedOrbit` `dilationRamanujan` `StrictRoot` `Deligne.s bound` `Hasse.s bound` `Weil bound` `tempered` `Satake` `OnePrimeDecides` `one_prime_decides` `band_or_vacuum` `adjoint_test` `one place decides`
- in gravity: `no two horizons` `past extremal` `no_bulk_time` `sky_turns` `inner_omega` `inner_horizon` `photonOrbit` `light cone` `no_trapped`
- in gauge theory: `bound_magnon` `imaginary chemical` `cusp_below_wilson` `couplingStar`
- formulas: `\^ ?2 ≤ 4 ?\* ?[qpℓ]` `≤ 2 ?\* ?√` `≤ 2 \* Real.sqrt` `2√[qpℓ]`
- where: Dec23/FltInputs, Dec27/PastExtremal, Dec25/WaveDoors, Dec26/DoublingJulia, Dec26/RootInputs, Dec29/GLnWaves, Dec29/WeilShtuka, Dec31/OnePrimeDecides, Dec31/ThesisCh9, Jan01/TowerStitch, Jan01/CrystalMorph

### @quadratic: Hecke polynomial; characteristic polynomial of Frobenius; Ihara and Euler factors; Chebyshev and Lucas sequences
- plain: two numbers whose product is the prime
- names: `ihPow` `dk\b` `lucasV` `heckeSeq` `kerrDelta` `ihara` `euler_pole_iff_horizon` `horizon_is_hecke` `horizon_iff_root` `companion` `Frobenius root` `Euler factor` `Ihara` `Satake` `Lucas sequence` `Chebyshev` `non.backtracking`
- formulas: `1 - .{1,12} \* u \+ ` `X ?\^ ?2 - ` `X² − λX` `1 − λu`
- where: Dec14/HorizonHecke, Dec14/LucasDiophantine, Dec14/VertexWalks, Dec24/ColourLattice, Dec30/OpenEnd, Dec30/ThesisCh5, Dec25/BoostCyclotomic

### @bruhattits: Bruhat–Tits tree; the (q + 1)-regular tree; tree of PGL₂(ℚ_p); Hecke tree; Serre's tree and its quotients
- plain: the tree of lattices one prime step apart; a level-p Brandt graph is its quotient by a quaternion order's units
- names: `words` `nexts` `card_words` `SphereSums` `sphere_energy` `heckeSet` `heckeSphere` `allCovers` `IsPrim` `card_heckeSet` `SerreRay` `serre_rescale` `ray_zeta` `Vertex` `photon_greens_function` `Bruhat` `regular tree`
- where: Dec26/QUE (HeckeTree, HeckeSpheres), Dec30/OpenEnd (Ray, RayLight, SerreExchange), Nov17/YmGapNewer (PrimeTrees, GoldenTree), Dec14/TreeTrapping; the level-167 quotient at 2 is `B₂(167)` (`Vendor/Nov01/RicciBrandt/BrandtMatrix167`, FLT's `CerednikDrinfeld` class set)

### @step: Hecke operator; Hecke correspondence; Kneser neighbours; isogenies; modifications of a shtuka
- plain: go to each neighbour at a prime and add up
- names: `nbSet` `nbrIso` `LegModification` `coverOp` `heckeOp` `heckeU` `waveStep` `spStep` `kneserCount` `ssHeckeMatrix` `classSetHeckeMatrix` `Step\.Root` `Kneser` `neighbour` `Hecke correspondence` `isogen` `modification` `two legs` `clebschGordan`
- where: Dec24/GravityLaw, Dec24/PlaneJoins, Dec24/D16Rung, Dec24/RungCount, Dec29/HeckeUnfolded, Dec25/TorusJoins, Dec24/HeckeMatchLevelOne

### @propagator: Feynman propagator; Green's function; resolvent; lattice propagator; tadpole
- plain: the wave a kick at one site sends to another, a factor `u` for every step
- names: `lineG` `circG` `line_green` `circ_green` `jacobi` `feynman_real_time` `massless_edge` `greens_function` `photon_greens_function` `spectral_greens_function` `kernel` `resolvent` `rounds_are_rungs` `exists_flow` `network_det` `mode_mass_every_level` `line_reflection_positive` `os_mass` `Osterwalder–Schrader`
- formulas: `u \^ n.natAbs / \(u⁻¹ - u\)` `\(u⁻¹ \+ q \* u\)`
- where: Dec31/OneLoop (Propagator), Nov17/YmGapNewer (GoldenTree, PrimeTrees), Dec30/OpenEnd, Dec24/GravityLaw (Root/Propagator: the continuum unitary evolution)

### @tunnelling: Quantum tunnelling; barrier penetration; transmission coefficient; instanton splitting; lattice WKB
- plain: a wave getting through where it cannot travel, falling off by the same factor at every step of the wall
- names: `unitarity` `barrier_amplitude` `tunnel_bound` `tunnel_rate` `tunnelling` `barrier_is_boost` `tunnel_is_distance` `wall_moves` `wall_line` `turns_iff` `hyperbola_kept` `prime_distance` (translation length, hyperbolic plane) `current_const` `Z1_explicit` `splitting_is_swaps` `clog_floor` `cheapest_one_hand` `loop_action` `evanescent` `transmission` (not `Tunnell`: that is the congruent-number theorem)
- where: Jan01/Barrier, Dec31/OneLoop (Purity, Swaps, ClogBox), Dec29/FractalFabric, Dec29/DiracHands, Dec28/TwistedTime, Dec31/GaugeUniverse

### @boost: Lorentz boost; rapidity; Wick rotation
- plain: half the logarithm of the prime, read as a speed
- names: `rapidity` `rapidity_is_mass` `photon_boost` `mode_mass` `landen_exp` `touch_heat` `photon_temps` `couplingStar` `sech` `boost_` `map_nbrIso` `swap_cosh` `flip_dilation` `complex_surface_gravity` `Lorentz` `Wick` `touch` `ergosphere` `wedge`
- formulas: `½ log [qpℓ]` `Real.log [qpℓ] / 2` `2√q/\(q \+ 1\)`
- where: Dec13/BoostRotation, Dec14/DoubleCopy, Dec24/RapidityFreeze, Dec25/BoostCyclotomic, Dec25/RapidityPause, Dec25/PictureJoins, Dec29/KerrPhase, Dec30/HalfBoost, Dec19/HeckeDimension

### @photon: Perron–Frobenius eigenvector; Eisenstein part; trivial representation; pole of the zeta function
- plain: the one uniform state every step leaves alone: the vacuum, and light
- names: `photonFree` `photonLine` `photonCount` `vacuum_excluded` `PhotonPole` `vacuum_two_horizons` `ssMass` `trivial eigenvalue` `Perron` `constant function` `Eisenstein` `ample class` `uniform state` `all.ones` `photon_is_counterterm` `counterterm_is_photon_pole` `rank_plus_one_photon` `photonL`
- formulas: `\(p : ℝ\) \+ 1`
- where: Dec24/PrimeLayer, Dec14/MassCongruence, Dec14/VertexWalks, Dec27/PastExtremal, Dec28/FreeTurns, Dec28/DensityFabric, Jan01/GasCharge

### @flip: Functional equation; Fricke and Atkin–Lehner involutions; root number; CPT and duality
- plain: swap the two sides; what stays put is the centre line
- names: `fricke` `fricke_split` `norm167_iff_fixed` `sheet_swap|SheetSwap` `kerr_inversion` `turok_swap` `W₂` `uniformiser` `hecke_exchange` `sign_eq_neg_one_pow` `rootNumber|root number` `Atkin.Lehner` `functional equation` `inversion` `CPT` `mirror` `half.?turn` `duality`
- formulas: `1 - s\b` `s ↦ 1 − s` `r ↦ a²/r` `q ?/ ?α`
- where: Dec24/InversionPath, Dec26/HalfTurns, Dec26/EichlerW2, Dec26/LongWaveFricke, Dec27/HalfBalance, Dec14/TwistLadder, Jan01/LevelTheta (FrickeSplit)

### @balance: Product formula; Arakelov degree; Gauss's law; conservation of charge
- plain: change something at a few places, and the changes over all places add to zero
- names: `one_balance` `product formula` `flux_sum` `balance_shear` `HalfBalance` `Arakelov` `Gauss.s law` `cd_ladder_two` `zeros_arakelov` `zeros_arakelov_field` `field_balance` `shtuka_gauss` `zeros_gauss` `divisor_gauss` `one_law` `current_iff` `HeckeNetwork` `kirchhoff` `no_finite_potential` `supersingular_loops` `two_classes` `stepMod` `eleven` `classify` `exhaustive` `classes_are_curves` `fibre_sj` `hecke_entry` `exhaustive3` `classes_are_curves3` `end_eq_O` `diag_one` `end_eq_leftOrder` `leftOrder` `lineDeg` `scalar_balance` `balancedInf_seat` `every_kept_load` `leftOrder_eq_span` `units_iff` `end_1728` `end_0` `two_curves` `end_eq_Lam1` `classify` `isMaximalOrder_mapE` `ss_network` `no_finite_potential` `stepGen` `exists_basis` `closing_steps` `legHeight` `arakelov` `w026558_openai` `alpoge_model_of_openai` `openai_feeds_alpoge` `crossingRule_of_not` `NoCrossing` `w026558`
- where: Dec14/CdBalance, Dec27/HalfBalance, Dec30/FiveProved, Dec23/CubeGlue, Dec31/MeetIntegers, Jan01/ZerosBalance, Jan01/PairWaves (the load of a site)

### @shtuka: Shtukas; Čerednik–Drinfeld uniformisation; Langlands correspondence; global Galois representation
- plain: the one object behind it all: a lattice changed at a prime and balanced at infinity, with Frobenius acting
- names: `AbsShtukaInf` `AbsShtukaEvery` `EveryLeg` `rungAll` `GlobalShtuka` `GlobalHolonomy` `doubling_run` `shtuka` `Čerednik` `Drinfeld` `Langlands` `HolonomyNode` `ShtukaRungs` `Frobenius equation` `d1_is_frobenius_trace` `d1_gauss` `rung_gas` `rung_gas_value` `charge is the Frobenius trace`
- where: Dec14/AbsoluteShtuka, Dec14/CdBalance, Dec14/GaussianShtuka, Dec14/ShtukaThree, Dec14/ShtukaMassLaw, Dec14/MassCongruence, Dec15/CdData, Dec15/FamilyNodes, Dec15/GlobalShtuka, Dec15/HurwitzShtuka, Dec13/ShtukaRungs, Dec13/RhoDelta, Dec16/ShtukaRH, Dec16/OctavianLift, Dec17/GaussianLadder, Dec24/SpectralShtuka, Dec25/IcosianEveryLevel, Dec25/RungPrice, Dec31/EveryLeg, Jan01/GasCharge, Jan01/CrystalMorph

### @chemical: Chemical potential; charged primon gas; Satake angle as an imaginary potential
- plain: a wave's angle at a prime is the price of its charge
- names: `ChemicalPotential` `ramanujan_iff_imaginary` `potential_temps` `primon gas` `PotentialJoin` `chemical potential` `flux_triality` `PrimonAverage` `potential_imaginary` `wave_potential` `satAngle` `satA` `satB` `charge_mean`
- where: Dec23/ChemicalPotential, Dec28/PotentialJoin, Dec14/PrimonAverage, Dec14/FrobeniusCouplings, Dec13/PhaseIndependence, Jan01/GasCharge

### @price: Tensor network cost; mean width; OpenAI's price and Alpöge's flat price
- plain: what it costs to share information between places, the engine of both proofs of RH
- names: `width_eq_w844658` `toFlat` `price_run_le` `CircuitPrice` `TensorPhysics` `bell_needs_length` `cold price` `swap_price` `logical width|mean width` `teleport`
- where: Dec29/CircuitPrice, Dec14/TensorPhysics, Dec25/PictureJoins, Dec12/OpenaiErh, Dec22/HolePlacement

## Networks and the modular surface

### @network: Supersingular isogeny graphs; Brandt matrices; class sets of quaternion algebras
- plain: a finite web of curves, each tied to its neighbours at every prime
- names: `ssPlaces` `ssHeckeMatrix` `B₂\(167\)` `brandt` `HalfStepFamily` `networkVals` `NetworkDense` `ihara_rh` `modular polynomial` `supersingular` `isogeny graph` `quaternion` `Brandt` `treeCount` `matrix_tree` `spanning tree` `Kirchhoff` `cavity_primes` `eichlerSumP`
- where: Dec23/FltInputs, Nov19/FltRamanujan, Dec14/MixedEichlerShimura, Dec23/KroneckerFill, Dec25/KroneckerSupplied, Dec25/GrassmannLevels, Dec26/TwinNode, Dec27/PastExtremal, Dec28/SerreLaw, Dec30/BrandtCommute, Dec30/ThesisCh5, Jan01/NetworkTrees, Jan01/CavityPrimes, Jan01/EichlerTrace

### @eigenform: Jacquet–Langlands correspondence; Eichler–Shimura; newforms of weight two
- plain: one vector that every prime's step agrees on
- names: `eigenform_every_level` `brandt_hecke_exact` `Jacquet.Langlands` `Eichler.Shimura` `frobenius_trace_every_level` `newform` `multiplicity one|MultOne` `Hecke algebra`
- where: Dec30/BrandtCommute, Dec29/RHPhysics, Dec14/MixedEichlerShimura, Dec25/EichlerNew

### @hurwitzwalk: Eichler basis problem; theta correspondence; Hurwitz quaternions; equidistribution on SU(2)
- plain: a walk on rotations by the whole quaternions of a given length
- names: `eichler_link` `HurwitzWalk` `RamanujanAtTwo` `hurwitz_loop` `invDim` `Hurwitz` `FormsRamanujan` `EichlerBasisAt2` `card_S_prime` `uniformiser_is_fricke`
- where: Dec25/HurwitzWalk, Dec25/EichlerHurwitz, Dec25/EichlerLink, Dec25/EichlerNew, Dec25/EichlerTheta, Dec25/SpinCharacters, Dec26/EichlerW2, Dec28/HurwitzWeil, Dec29/WeilWired

### @satotate: Sato–Tate law; Serre's equidistribution; Plancherel measure; Weyl's law
- plain: how the angles are spread out, over primes or over levels
- names: `SatoTateLaw` `serreMoments` `jointLaw` `plancherel` `NetworkDense` `wilson_of_wave` `tiltedMean` `Sato.Tate` `Serre.s law` `equidistribut` `Weyl.s law` `pair correlation` `CurveSatoTate` `curve_law` `frobenius_law` `window_law` `window_square` `second_moment` `symSquarePNT` `SymSquarePNT` `Rotation.Haar` `RankinBound` `QGroup.Full` `logDensity_pWeight` `log window` `AngleGroup` `angleGroup_full` `curve_second_moment_join` `curve_wilson` `wilson_window` `wilsonMean` `cosAngle`
- where: Dec28/SerreLaw, Dec27/PastExtremal, Dec25/SpinCharacters, Dec29/GLnGalois, Dec29/LoefflerSU3, Dec30/OpenEnd, Jan01/CurveSatoTate

### @surface: Eisenstein series; continuous spectrum; scattering matrix; Lax–Phillips theory; Selberg zeta function
- plain: the modular surface rings, and its tones are the zeros of zeta, halved
- names: `surface_isEigen_iff_zeta` `continuous_spectrum` `eisCont_functional` `Lax.Phillips` `even_sector` `maassSelberg` `scattering` `Eisenstein series` `resonance` `Selberg zeta` `Roelcke` `phi_mul`
- formulas: `ρ/2 − ½` `ξ\(2s − 1\)/ξ\(2s\)`
- where: Dec30/WaveSystem, Dec30/LatticeHP, Dec24/GravityLaw

### @openend: Scattering on graphs; Ihara zeta of an open graph; Green's function; secular equation
- plain: cut a network open at one cell and listen to the echo
- names: `echo_ihara` `open_end_every_level` `secular` `every_level_leak_rate` `every_level_cusp_forms` `OpenEnd` `Koster` `bound state` `winding` `SSH`
- where: Dec30/OpenEnd, Dec30/WaveSystem, Dec14/TreeTrapping

### @measurement: Projective measurement; Galois action on a qubit; uncertainty relation; Bell state
- plain: Frobenius as the thing that looks
- names: `MeasurementFrobenius` `Readout` `snap` `snapCoeff` `snap_idem_iff` `snap_of_int` `dirac_snap` `collapse` `snapping` `Uncertainty` `GoldenBell` `golden qubit` `uncertainty` `entangle` `EnergyTime` `half_quantum` `lowest_tone` `Wirtinger` `energy-time uncertainty` `lifetime`
- where: Dec30/MeasurementFrobenius, Dec30/OneRule, Dec31/EnergyTime, Jan01/Snap (measurement as snapping to integer windings)

## Primes and zeta

### @rh: Riemann hypothesis, and its 86 equivalents counted here
- plain: every zero of zeta sits on the middle line
- names: `RiemannHypothesis` `rh_iff` `thesisRH` `photonFree` `widen_core` `weilPositive` `realRooted` `ghost_free` `WeilHodgeIndex` `spectrum_vertical` `isEigenvalue_iff_xiLine` `RankinDivisible` `critical line` `Lee.Yang` `Li.s criterion` `Nyman` `cold hole` `zeros_confined` `RootFill` `TieOutFill` `KerrOfRH`
- formulas: `re = 1 ?/ ?2` `Re s = ½`
- where: Dec12/OpenaiErh, Dec24/TieOutFill, Dec23/RootFill, Dec23/ErhFill, Dec24/SorryFill, Dec13/RhTieOut, Dec24/AlpogePortErh, Dec14/ProofStitch, Dec14/ERHBridge, Dec13/AlpogeStatements, Dec14/AlpogeVerified, Dec29/ThesisCh14, Dec19/SelbergCounterexample, Dec12/ScratchPoincareEm

### @grh: Generalised and extended Riemann hypotheses; Dirichlet, Hecke, Artin and Dedekind L-functions
- plain: the same for every character, every number field, every Galois representation
- names: `generalized_riemann_hypothesis` `AlpogePortErh` `artinHolomorphy` `dedekindConjecture` `completedDedekind` `Artin` `Dedekind zeta` `Dirichlet character` `CyclotomicStitch` `Hecke character` `HeckeRiemannHypothesis` `dedekind_line` `infinite order` `tensor curve`
- where: Dec31/HeckeLine, Dec24/AlpogePortErh, Dec24/AlpogePortTargets, Dec24/CyclotomicStitch, Dec24/HeckeEulerStitch, Dec24/RankCircuitsRH, Dec16/DedekindLine, Dec24/FieldWeilLevels, Dec25/InputJoins, Dec24/FieldLines

### @weil: Weil's explicit formula; Weil positivity; Connes's trace formula
- plain: primes on one side, zeros on the other, and a form that must never go negative
- names: `weilForm` `explicit_formula` `archKernel` `poleMoment` `primeEnergy` `weil_nonneg` `rh_iff_network` `LevinsonStep` `Weil positivity` `Guinand` `Connes` `prolate` `trace formula`
- formulas: `Λ\(n\) ?/ ?√n`
- where: Dec24/FieldWeilLevels, Dec28/SerreLaw, Dec25/InputJoins, Dec17/GaussianLadder, Dec24/SorryFill

### @hilbertpolya: Hilbert–Pólya operator; Berry–Keating Hamiltonian; Jensen polynomials; de Bruijn–Newman constant
- plain: the zeros as the notes of a real instrument
- names: `lattice_hilbert_polya` `zeros_iff_eigenvalue` `ZetaDirac` `jensen_hyperbolic` `deBruijnStrip` `HeatPull` `Hilbert.P[óo]lya` `Berry.Keating` `de ?Bruijn` `Laugesen` `Jensen`
- where: Dec25/ZetaDirac, Dec27/SyntheticRR, Dec30/LatticeHP, Dec24/JensenHyperbolic, Dec24/DeBruijnStrip, Dec30/HeatPull

### @primes: Prime number theorem with square-root error; von Koch; Linnik; Mertens; Mills
- plain: how evenly the primes are spread, as evenly as they can be
- names: `psiAP_bound_uniform` `bombieriVinogradov` `Bombieri.Vinogradov|level of distribution` `psiBoundK_all` `least_prime_AP` `degree_one_primes` `degree-one primes` `vonMangoldtK_prime` `vonMangoldtK_le` `mertens_product` `mertensSqrt` `mills_exists` `von Koch|VonKoch` `Chebyshev` `Lindelöf` `inv_zeta_good_heights` `primes in arithmetic progression` `maynard_tao` `primes_together` `bounded_gaps_class` `polignac_infinite` `polignac_multiple` `thetaBombieriVinogradov` `IsPrimeAdmissible` `admissible tuple` `Maynard.Tao` `Selberg sieve`
- where: Dec26/PrimesInAP, Dec26/NFExplicit, Dec24/PrimeErrors, Dec12/VonKoch, Dec29/FormalConjectures, Dec28/DensityFabric, Jan01/GasCharge

### @twins: Twin prime conjecture; prime k-tuples conjecture (Dickson, Hardy–Littlewood); Chowla's conjecture at two and more points; parity problem; Selberg integral
- plain: pairs of primes, and the sign that hides them
- names: `prime_pairs_almost_every_gap` `almost_every_gap` `pair_iff_two_simple_legs` `frey_legs_almost_every_gap` `nodeSigns_eq_legs` `legs_parity_average` `sign_eq_legs` `TwoSimpleLegs` `offLegs` `Frey shtuka|two simple legs|legs off the gap` `few_exceptional_gaps` `harmonic_eq` `primeWave` `bright_fringe` `faint_background` `singSeries` `twinConst` `psiChi_bound` `circle method|major arcs|almost all gaps|Hardy–Littlewood on average` `prime_tuples_char_two` `dir_good_lines_two` `dir_genus_le_two` `prime_tuples_odd` `dir_good_lines` `dir_line_full` `closure_stabilizers_eq_top_of_unramified` `dir_stabilizer_infty` `dir_genus_le` `dirCover` `dirLine` `prime_tuples_every_degree` `primeTupleCount` `frobenius_class_count` `twisted_weil` `closure_stabilizers_eq_top` `genus_familyCover_le` `line_full` `frobenius_lift` `familyCover` `cycleClass` `Bary-Soroker|Hardy–Littlewood over F_q[t]|Chebotarev over F_q(t)` `degreeFourCount` `mainTermBound` `MainTermBound` `TwinCountEveryDegree` `ClassComparison` `ShortComplete` `ShortDivisors` `LongDivisors` `twinCount_of` `twinCount_of_parts` `shortDivisors_of` `longDivisors_of_shortComplete` `longFromWSum` `wSumFromShortComplete` `pellet_deriv` `pellet_fib` `quadChar_eq_resultant` `sum_degOdd_le` `fibre_local_bound` `uLocal_mul` `twinSum_eq` `Pellet with the derivative|long divisors|short divisors|square classes` `sum_polyLambda_monicOf` `polyTotient_mul` `card_expVecs` `abs_bSum_le` `singSeries_eq_tsum` `multipliable_singFactor` `singular series|Euler product over F_q[t]|prime polynomial theorem|Sawin.Shusterman|Lichtman` `prime_iff_euler_all` `twin_iff_all_fields` `twin_shares_iff` `upper_twin_iff_cycle` `exists_euler_witness` `Solovay.Strassen|Euler pseudoprime|Euler criterion` `degreeFour_exact_holds` `degreeFour_twinFrey_holds` `four_card_normPairs_value` `four_card_normPairs_expand` `sumM₁₂` `sumM₃_reduce` `M3_plane_line` `sumA₃` `χK_e` `four_pow_psi` `degree-4 twin count|quartic twin count|DegreeFourCount` `twin_conj` `twin_character` `split_circle` `card_compact_circle` `twin_seven_fields` `BisectorPoint` `twin_bisector_points` `twin_golden_point` `e8_twin` `twin middle|vacuum circle|compact circle|split circle` `chowla_quadratic` `chowla_two_point` `chowla_many_point` `chowla_three_point` `tripleQuad` `legendreSum` `PhiMany` `prime_tuples_quadratic` `prime_triples_quadratic` `tupleCount` `nonsqCount` `charSum_linear_prod` `gal_card_shift` `gal_card_generic` `galActionHom_bijective_of_perm` `gal_card_prod` `eq_top_of_signs` `isSquare_prod_discr` `not_isSquare_prod_discr` `linearly disjoint|Goursat` `chebotarev_twisted` `twisted Frobenius|Bombieri` `generic polynomial|general polynomial|monodromy` `k-tuple|prime tuple|Hardy.Littlewood|Dickson|Bateman.Horn|Bary.Soroker` `three-point|triple|r-point` `Carmon.Rudnick` `prime_gap_le_246` `bombieriVinogradov` `Bombieri.Vinogradov|bounded gaps|Maynard` `twinParityZ` `LiouvilleLogSaving` `liouville_log_saving` `affineSum` `two-point Chowla` `twin_chain` `TwinPrime` `TwinLink` `moebius_fricke` `Selberg sum` `Kuznetsov` `parity barrier|parity input` `LevelHoles` `PairHole` `Hasse.Davenport` `twinPrimeStatementFq` `TwinPrimeStatementFq` `infinite_isTwinPairFq` `IsTwinPairFq` `tuples_of_odd_prime` `irreducible_X_pow_two_pow_sub_C` `exists_polignac_le_246` `IsPolignac` `Polignac` `twin pairs over a finite field|infinitely many twin` `Hall|Pollack|Kummer tower` `pure_twin_iff_two_twists` `four_card_pure_twin` `twin_step_characters` `tf_zero` `tf_neg_two` `rotation_fixed_iff` `gauss_fibre_fixed` `twin_chain` `two twists|twisting field|node of the twin Frey` `twin_step_frobenius` `twin_frobenius_signs` `twin_pair_walks_fields` `tf_exchange` `tripleQuad_exchange` `three_forms` `splits_and_adds` `trace167` `trace_eq` `twist_trace_eq` `frobenius_root` `Frobenius163` `CM by ℚ\(√−163\)|640320|Frobenius phase|Heegner` `cousin_step` `cousin_places` `twin_step` `twin_places` `sixty_step` `ssCount_prime` `cousin pair|supersingular places across a pair`
- where: Jan01/AlmostEveryGap, Dec30/TwinPrime, Dec30/TwinLink, Dec30/WindowAverage, Dec13/TwinGoldFqt, Dec30/FreyChain, Dec31/SpinningTop, Jan01/ChowlaAll, Jan01/ChowlaMany, Jan01/PrimeTuples, Jan01/BoundedGaps, Jan01/TwinParity, Jan01/TwinFq, Jan01/DegreeFour, Jan01/TwinEveryDegree, Jan01/Frobenius163

### @zetavalues: Values of zeta at integers; Bernoulli numbers; Eisenstein congruences
- plain: the whole-number shadows of zeta: 691, 3617, 1/240
- names: `Lerch` `lerch_formula` `oddLerch` `Chowla-Selberg` `chowla_selberg` `GammaPeriods` `prod_eta` `odd_four` `Kummer` `hurwitzZeta` `regularised determinant` `ZetaLadder` `bernoulli` `SixteenEuler` `f16|F16` `congruence prime` `ζ\(1 − k\)`
- numbers: `\b3617\b` `\b691\b` `43867`
- where: Jan01/Lerch, Jan01/LerchPort, Jan02/GammaPeriods, Dec14/ZetaLadder, Dec24/SixteenEuler, Dec14/Exchange167, Dec13/ExchangeCoupling

## Arithmetic

### @rank: Birch and Swinnerton-Dyer conjecture; Mordell–Weil rank; parity conjecture; Tate–Shafarevich group
- plain: how many independent rational points a curve has, read off its zeta function
- names: `weakBSD` `StrongBSD` `order_curveL` `sign_eq_neg_one_pow_rank` `rank_residue` `twinFrey` `sha_finite|sha_eq` `Mordell` `parity of the rank` `Tate.Shafarevich` `Cassels` `regulator` `canonical height`
- where: Dec24/DensityFunctional, Dec20/BsdRank, Dec29/StrongBSD, Dec19/MordellWeil, Dec26/CurveExplicit, Dec25/CurveZeta, Dec30/FiveProved

### @congruent: Congruent number problem; Tunnell's theorem; quadratic twists
- plain: which whole numbers are the area of a right triangle with fraction sides
- names: `isCongruent` `not_isCongruent` `Tunnell` `congruent number` `GenusRatioFormula` `TwoClassGenus` `right triangle` `EpochTwist` `isCongruent_twentyOne` `(28, 98)` `inert_product` `epochPeriod`
- formulas: `n ?\^ ?2 ?\* ?x` `n²x`
- where: Dec25/CongruentNumbers, Dec25/TwoClassGenus, Dec25/GaussianFrobenius, Jan01/EpochTwist

### @density: Density functional theory; Hohenberg–Kohn and Kohn–Sham; entropy minimisation
- plain: the primes' densities determine the wave, as electron density determines a molecule
- names: `hohenberg_kohn` `first_moment_is_class_numbers` `second_moment_is_class_numbers` `trace_sq_is_class_numbers` `sum_sq_heckeVal` `trace_is_class_numbers` `modes_are_cusp_forms` `hohenberg_kohn_family` `roots_fixed` `first_moment` `shtukaDensity` `pair_interaction` `curve_density_product` `ground_state_at_critical_line` `rank_density_curve` `DensityFabric` `Hohenberg.Kohn` `Kohn.Sham` `DeepRHCentre` `excess of its densities` `wave_density_right` `every_wave_density_right` `curve_density_right` `curveDensity` `curveDensity_centre` `density_eq` `density functional right of the line` `centre_is_photon_over_bsd` `rank_and_photon` `photon's +1`
- where: Dec24/DensityFunctional, Dec28/DensityFabric, Jan01/DensityStitch, Jan01/GasCharge, Jan01/DensityShtuka (Shtuka, Family, Forms, ClassNumbers, SecondMoment), Jan01/EichlerTrace

### @abc: abc conjecture; Szpiro, Hall and Lang; Vojta's height inequality
- plain: if A + B = C, the three cannot all be built from few primes
- names: `abcRow|AbcRow` `szpiro` `radical` `relativeAbc` `uniformImpl` `hall_of_abc` `lang_of_abc` `abc conjecture` `Szpiro` `NFProbes` `AbcEffective`
- where: Dec14/AbcRow, Dec14/AbcEffective, Dec14/AbcFormalConjectures, Dec14/AbcSubspace, Dec25/AlpogeP05Bridge, Dec25/NumberFieldAbc, Dec24/FourRows, Dec29/FormalConjectures

### @frey: Frey curve; Legendre curve and the λ-invariant; Fermat's Last Theorem; Beal; modularity
- plain: the curve you draw from a sum A + B = C
- names: `frey` `Beal` `legendre` `epoch_order` `frey_is_sheet_quotient` `fermatLastTheorem` `semistableModularity` `MazurRibet` `Fermat.Catalan` `level lowering` `Legendre curve`
- formulas: `x ?\* ?\(x ?- ?` `x\(x − `
- where: Dec14/BealBridge, Dec14/FreyCollapse, Dec14/FreyStitch, Dec30/FreyChain, Dec24/InversionPath, Dec25/InputJoins

### @racket: Tennis racket theorem; Dzhanibekov effect; intermediate axis theorem; Euler's equations of a free rigid body; Euler top; Poinsot's motion
- plain: throw a racket spinning about its middle axis and it flips over
- names: `SpinningTop` `Dzhanibekov` `tennis racket` `racket` `intermediate axis` `Euler top` `rigid body` `moment of inertia` `spinning top` `wobble` `half_period` `flip_path` `bounce_is_flip` `tilt_keeps_size` `separatrix` `einstein_row` `flip_is_sign` `null_root` `squares_fill` `bounce_parity` `bounce_nodes` `penrose_j` `FreyRootSign` `EpochRootSign` `inside_era_parity` `era_change_parity` `epoch_model`
- where: Dec31/SpinningTop, Dec14/FreyCollapse, Dec24/GravityLaw/BianchiTwo, Dec26/HalfTurns

### @deuring: Deuring's theory; complex multiplication; Hasse invariant; Ogg's theorem and the Monster's primes
- plain: which curves go supersingular at which primes
- names: `deuring` `oggCurves` `hasse_iff|hasse_eq` `cmEpoch` `exists_cm7_omega` `Ogg` `complex multiplication` `Hasse invariant` `Monster` `inert` `CMCorners`
- numbers: `287496` `16581375` `\b8000\b`
- where: Dec14/OggShtuka, Dec14/CMCorners, Dec23/DeuringBridge, Dec24/OggTheorem, Dec24/EisensteinTorus, Dec24/TwistHasse, Dec24/IcosianStitch, Dec28/SqrtNegSeven, Dec29/DeuringCount, Dec29/DeuringQ, Dec29/SupersingularQ, Nov21/ClosedPolynomial, Jan01/Frobenius163 (`ssCount_corners`, `cousin_corners`, `twin_corners`, `frobenius_equation`, `sqrt_neg_163`, `frobenius_is_pi`, `frobenius_lifts`, `frobenius_fixes_two_torsion`, `frobenius_add_three_kills`)

### @tau: Ramanujan's τ function; Eichler–Selberg trace formula; Hurwitz class numbers; Kuga–Sato varieties; Lehmer's conjecture
- plain: the error term of every count on E₈
- names: `ramanujan_tau` `delta_twisted` `delta_mass` `delta_torus` `delta_universes_gln` `K_sq_lt_four` `lehmer_iff_never_flat` `flat_torus` `never_flat_below` `lehmer` `towerLefschetz` `deligneBound` `Sym10` `tau_level` `eichlerSelberg` `hurwitzH` `no_design` `Eichler.Selberg` `Kronecker.Hurwitz` `class number` `Kuga.Sato` `shell_tau`
- formulas: `p ?\^ ?11` `h₁₀`
- numbers: `4147200` `396156469247999`
- where: Jan01/DeltaUniverse (Δ as a universe), Dec24/LehmerClasses, Dec29/EichlerSelberg, Dec29/EichlerSelbergLevel, Dec29/HurwitzP2, Dec29/TowerShape, Dec29/WeilES, Dec29/RamanujanTau, Dec29/Sym10Weil, Dec29/SymPower, Dec29/TauWeilII, Dec28/TauSheaf, Dec29/DimensionVelocity

### @mahler: Mahler measure; Lehmer's number; Salem numbers; Coxeter element of E₁₀
- plain: the smallest stretch a whole-number matrix can have
- names: `LehmerMahler` `coxStar_charpoly` `Mahler measure` `Salem` `ThresholdJoins` `triangle group` `SmallOpen` `dz_series` `words_series` `En_tail` `Zagier` `DeligneDrinfeldStatement` `commutant` `conductor_rise`
- numbers: `1\.1762` `1\.17628`
- where: Dec29/LehmerMahler, Dec25/ThresholdJoins, Dec24/PlaneJoins, Jan01/SmallOpen

## Hodge, Frobenius, purity

### @hasseweil: Hasse–Weil conjecture; L-function of a variety; motivic L-functions; bad primes
- plain: the function that counts the points of a variety at all primes at once, and where it vanishes
- names: `HasseWeil` `variety_zeros` `zeros_on_line` `AnalyticLaw` `HasseWeilWithTrueFactors` `HasL` `curve_symPow_zeros` `GLnHasseWeil` `bad primes`
- where: Dec31/VarietyZeros, Dec31/GLnHasseWeil

### @weilconj: Weil conjectures; Deligne's Weil II; Lefschetz trace formula; Lang–Weil bound
- plain: counting points on any shape over a finite field, with the best possible error
- names: `weilConjectures` `langWeil` `WeilRH` `HasDeligneConclusions` `Lefschetz` `Weil II` `étale cohomology` `exponential sum` `WeilFamily` `purity|isPure`
- where: Dec28/WeilDischarge, Dec29/WeilRH, Dec29/WeilFamily, Dec29/WeilHodge, Dec29/WeilModel, Dec29/WeilSums, Dec27/WeilCurves, Dec28/WeilRoots, Dec28/PhaseJoin

### @frobenius: Frobenius endomorphism; Tate's theorem; Tate module; point counts
- plain: the prime's own symmetry; its trace is the number of points
- names: `FrobeniusCount` `det_one_sub_frobenius` `trace of Frobenius` `Tate module` `OneFrobenius` `Fr \+ Ver` `MonodromyFrobenius` `unit root`
- formulas: `X² − a_p X \+ p` `d\(1 − π\)`
- where: Dec28/FrobeniusCount, Dec28/OneFrobenius, Dec29/WeilModel, Dec27/WeilCurves, Dec20/BsdRank

### @hodge: Hodge conjecture; Hodge index theorem; Néron–Severi; Riemann forms
- plain: which shapes inside a shape come from algebra
- names: `hodge_classes_generated` `HodgeRing` `HodgeLocus` `Hodge index` `Néron.Severi` `Hodge class` `CMTorus` `Riemann form`
- where: Dec27/CMTorus

### @cohomology: OpenAI's synthetic cohomology H¹; Riemann–Roch; Artin representations
- plain: a space whose length counts the zeros
- names: `SyntheticRR` `h1Vec_flow` `order_eq_alpoge` `riemannRoch` `synthetic cohomology` `Riemann.Roch`
- where: Dec27/SyntheticRR

### @gln: Langlands reciprocity for GL(n); cuspidal automorphic representations; Harris–Taylor
- plain: every wave has a Galois group behind it, in every dimension
- names: `GLnGalois` `GLnWaves` `GLnPolarized` `GLnSatoTate` `wilson_of_law` `GLnRoots` `unitary_root` `PointsFlow` `WavePowers` `wave_powers` `wave_products` `wave_times_wave` `pair_simple` `product of two waves` `Rankin–Selberg` `sym_simple` `usym` `symmetric power of a wave` `GLnLanglands` `reciprocity` `Functoriality` `waves_lift` `waves_independent` `waves_area_law` `DistinctWaves` `apart_of_not_proportional` `area_law_from_the_billiard` `chi_congr` `rat_trivial` `exists_sign` `curve_symPow_automorphic` `LanglandsGroup` `EigenformRepresentation` `RepresentationRamanujan` `MaassCoefficients` `constantterm` `Harris.Taylor` `principal_of_wave` `HeckeLegs` `one_leg` `all_legs` `hecke_poly` `partial Frobenius` `prime_not_network` `vacuum cells` `KummerPhoton` `kummer_order` `Kummer extension` `holo_power_test` `monodromy string` `OpenAILanglands` `GrandRiemannHypothesisStatement` `GlobalLanglandsGroupStatement` `GeneralizedRamanujanStatement` `LanglandsFunctorialityStatement` `StrongArtinStatement` `ramanujan_every_match` `tempered_at_infinity` `Selberg quarter` `OpenAIBlochKato` `BlochKatoStatement` `OpenAIGalois` `WeightMonodromyStatement` `UnramifiedFontaineMazurStatement` `GaloisReciprocityStatement` `CuspBridge` `cusp bridge` `wave_pair` `globalRep` `globalRep_cusp_of` `globalRep_irred` `satakeMatch_of_sat` `satakeMatch_unique` `satakeMatch_of_cells` `cells_eq_gln_hecke` `Gelfand-Piatetski-Shapiro` `gps` `cartan_unique` `Satake generation` `dominance` `Rankin-Selberg of two waves` `adeleEquiv`
- where: Dec29/GLnGalois, Dec29/GLnWaves, Dec27/GLnPolarized, Dec31/GLnSatoTate, Dec31/GLnRoots, Dec31/GLnLanglands, Dec31/WavePowers, Dec31/GLnHasseWeil, Dec31/DistinctWaves, Jan01/HeckeLegs, Jan01/KummerPhoton, Jan01/OpenAILanglands, Jan01/OpenAIBlochKato, Jan01/OpenAIGalois, Jan01/CuspBridge

### @klein: Klein quartic; Picard modular surface; U(3) forms
- plain: the 168-fold curve, which is one elliptic curve three times over
- names: `kleinCount` `KleinCount` `Klein` `Loeffler` `SU3Form` `loeffler_image` `loeffler_wilson` `not_monomial` `SU3Classes` `Feit` `U\(3\)`
- numbers: `\b168\b`
- where: Dec31/SU3Form, Dec29/KleinCount, Dec29/LoefflerSU3

### @meetintegers: The field of integers; closed orbits of the scaling flow; the primes as periodic orbits
- plain: meet the integers: one flow whose loops are the primes and whose notes are the zeros
- names: `MeetIntegers` `closed_iff` `scaling_product` `OrbitSystem.map` `map_unique` `seat` `leg_is_one_turn` `line_to_loop` `all_loops` `line_equidistributed` `zeros_from_returns` `returns` `flow_trace` `one_space` `eigen_iff` `toF_translate` `geometric_side` `one_space_both` `primeSum_eq_returns` `zero_side` `returns_side` `overlap` `mult_eq_zeroMult` `weilDistribution` `translates_dense` `toF` `IsTest` `dense_even` `not_dense` `cyclic` `pair_mem` `norm_sq_toH` `weilForm_definite` `Hilbert space of the zeros` `Hilbert–Pólya` `notes_kill_iff` `lineSum` `note_lineSum_all` `spectral realisation` `absorption spectrum` `note_on_line` `flowLine` `trace formula of the line` `Kronecker` `Weyl equidistribution` `scaling site` `OrbitSystem` `orbit_product` `orbits_and_tones` `primeMeasure` `explicit_primeMeasure` `meetLen_eq_polar` `levyW` `PointsFlow` `fieldOfIntegers` `ClosedOrbits` `surface_isEigen_iff_operator` `DatedLeg` `full_turn` `degree_is_dates` `hasse_is_a_turn` `mass_is_a_turn` `polarization` `ShortCounts` `short_counts` `count_law` `before_the_first_prime` `cyclic count` `short step` `sums of powers` `BoundaryPoisson` `boundary_unique` `assigned_ne_limit` `scattering_limit_half` `edge_card` `height zeta` `poles_on_line` `F4Reflections` `short_swap` `two_adic_roots` `Lerch` `hurwitzZeta_at_zero` `lerch_reflected` `OddLerch` `KummerOdd` `stark_five` `stark_eight` `Stark` `log Gamma` `ChallengeJoins` `exists_absolute_real_zero_gap` `Siegel zero` `Landau-Siegel` `LFunction_ne_zero_of_seven_eighths_lt_re` `EllipticCurveRiemannHypothesis` `NumberFieldBSD` `NumberFieldBSDStatement` `abelian variety BSD` `rank_eq_order` `sha_finite` `L_one_ne_zero_iff` `CurveAbelian` `curve_order` `curve_leading` `PowerFreeValues` `erdos_978_parts_ii` `erdos_978_parts_iii` `Erdos 978` `power-free values` `squarefree values of quartics` `quartic_squarefree` `Powerfree` `TwinSquarefree` `twin_squarefree_count` `twin_nodes_count` `twin_rank_infinite` `squarefree n(n+2)` `density of squarefree twin` `AbcErdos` `erdos_145` `erdos_208_parts_i` `erdos_367_parts_i` `erdos_935_parts_i` `squarefree gaps` `powerful part` `SquarefreeGapMoments` `ExplicitAbcConsequences`
- where: Dec31/MeetIntegers, Dec31/GLnRoots, Dec27/SyntheticRR, Dec30/WaveSystem, Dec31/DatedLeg, Dec31/ShortCounts, Jan01/BoundaryPoisson, Jan01/Lerch, Jan01/ChallengeJoins, Jan01/NumberFieldBSD, Jan01/PowerFreeValues, Jan01/TwinSquarefree, Jan01/AbcErdos

## Lattices and codes

### @unimodular: Even unimodular lattices; Mordell, Witt and Niemeier classifications; Siegel–Weil mass formula
- plain: the perfect grids: one in 8 dimensions, two in 16, twenty-four in 24
- names: `mordellRank8` `wittRank16` `niemeier` `mass formula` `ShtukaMassLaw` `rank_dvd_eight` `photonGenus` `unimodular` `Rank24Ladder` `qr_evenUnimodular`
- where: Dec24/WittEight, Dec24/WittRoots, Dec24/WittSixteen, Dec24/NiemeierClasses, Dec14/Rank24Ladder, Dec14/PrimeLadder, Dec14/DeltaStep, Dec14/ShtukaMassLaw, Jan01/CrystalMorph

### @theta: Theta series; Hecke's and Schoeneberg's theorem; Siegel theta; Jacobi theta
- plain: count a grid's points by distance, and get a modular form
- names: `hecke_every_rank` `ThetaEveryRank` `golayTheta|GolayTheta` `thetaE8` `thetaLeech` `theta series` `Siegel theta` `ThetaFourDiffers` `leechLock|LeechLock`
- where: Dec24/ThetaEveryRank, Dec24/GolayTheta, Dec21/EichlerRelation, Dec27/EichlerProof, Dec27/Rank32Node, Dec24/SixteenEuler

### @e8: E₈ root lattice; octonions, Cayley integers; Coxeter element; McKay correspondence
- plain: the perfect grid in eight dimensions, 240 nearest neighbours
- names: `thetaE8|E8Lattice` `octavian` `e8_shell` `e8_extremal` `H4Fold` `e8_glue` `octonion` `E₈` `Gosset` `Coxeter` `McKay` `triality` `ColourTime` `LisiTriality` `E8Anisotropy` `SeedShell` `sgn` `root signs` `structure constants` `bracket of E₈` `Frenkel–Kac` `cocycle` `ExceptionalSplits` `matter_eq` `neutral_card` `E6 split` `triality` `AffineQ8`
- numbers: `696729600` `\b2160\b` `\b240\b`
- where: Dec14/E8Anisotropy, Dec20/LisiTriality, Dec27/ColourTime, Dec27/SeedShell, Dec29/DimensionVelocity, Dec24/PlaneJoins, Nov18/H4Fold, Dec16/OctavianLift, Dec25/AbcStacking, Dec30/ThesisCh8, Dec18/TurokCmHartnollMp, Dec31/FamilyCoupling (the signs), Jan01/ExceptionalSplits

### @leech: Leech lattice; Golay code; Conway group; moonshine
- plain: the perfect grid in twenty-four dimensions, with no shortest-length bumps at all
- names: `leechMin` `leech_` `thetaLeech` `golay` `isIsoDesign` `Turyn` `Leech` `Golay` `Conway` `moonshine` `leech_from_fivefold_turn`
- numbers: `196560` `196884` `\b759\b`
- where: Dec14/LeechLattice, Dec24/LeechIsometry, Dec14/Turyn, Dec20/SlotCycle, Dec30/LeechDesigns, Dec24/PackingJoins

### @rank16: E₈ ⊕ E₈ and D₁₆⁺; Schottky form; Ikeda lift; Chenevier–Lannes
- plain: the only two perfect grids in sixteen dimensions, and the walk between them
- names: `CountCL` `SchottkyEigen` `genusNbr` `massGap16` `CLSpectrum` `WardBalanced16` `rank16_of_gln` `D16` `Schottky` `Ikeda` `Siegel` `Chenevier` `ChenevierLannesV22` `shtuka_picture_of_published` `ShellInertia` `Rank16Holonomy` `massGap_lattices`
- numbers: `\b691\b` `\b405\b` `18225` `14670`
- where: Dec24/D16Rung, Dec25/Rank16Joins, Dec27/EichlerProof, Dec13/Rank16Holonomy, Dec14/ShellDoor, Dec15/ShellInertia, Dec25/ShellTwoAdic, Dec25/RapidityPause, Dec22/QuaternionRung, Dec21/EichlerRelation

### @barneswall: Barnes–Wall lattices; Reed–Muller codes; Clifford group
- plain: one grid doubled again and again: 2, 4, 8, 16, 32
- names: `doubling_ladder` `DoublingLadder` `BW32` `rm_dual` `L32rm` `Barnes.Wall` `Reed.Muller` `Clifford`
- where: Dec27/DoublingLadder, Dec27/BW32Clifford, Dec27/Rank32Node, Dec14/CodeDescent

### @packing: Sphere packing; Cohn–Elkies linear programming bound; Viazovska's magic function; Hermite's constant; modular bootstrap
- plain: how tightly balls can be stacked, and the one function that proves it
- names: `spherePackingConstant` `kissingNumber` `euler_poisson` `leech_euler` `energy_ge` `hermite_` `CohnElkies` `twinZ` `CKMRV` `magic function` `linear programming` `Poisson summation` `dilation` `universal optimality` `modular bootstrap` `MetricCodes` `kissing_law` `dilation_charge_zero` `quarter_law` `flip_unbiased` `fourier_gauss_S` `fourier_reverses_flow` `packing_modular_dictionary` `kissing law` `zero dilation charge` `d/4 law`
- where: Dec24/PackingJoins, Dec30/HermiteJoin, Dec30/KissingSlope, Dec30/EnergyLP, Nov02/SpherePackingMathinc, Dec24/MetricCodes

### @design: Spherical designs; Venkov's theorem; harmonic polynomials
- plain: a shell of points so round that averages over it are averages over the sphere
- names: `isDesign` `isIsoDesign` `leech_harmonic` `lehmerTau_iff_no_design` `spherical design` `Venkov` `harmonic polynomial`
- where: Dec30/LeechDesigns, Dec29/DimensionVelocity, Dec14/Jitterbug

### @codes: Binary self-dual codes; MacWilliams identity; Construction A; stabiliser and toric codes
- plain: words that check themselves; the same bookkeeping as fluxes
- names: `DoublyEven` `weightEnum` `golay_from_tensor` `faceCode` `Construction A` `CodeDescent` `CodeLadder` `MacWilliams` `self.dual code` `toric code` `stabili[sz]er` `weight enumerator` `TwistLadder` `gaugeSum` `Wegner` `cubeLink` `faceDual` `sum_d2T_eq_sum_d1` `second distance` `Peierls`
- where: Dec14/CodeDescent, Dec14/CodeLadder, Dec14/TwistLadder, Dec25/ToricCode, Dec29/ThroatLattice, Dec29/SymplecticCodes, Dec29/AmplituhedronCodes, Dec29/CodeSeam, Jan01/DensityStitch

### @golden: ℚ(√5); icosians; Fibonacci and Lucas numbers; quasicrystals; H₃ and H₄
- plain: the golden ratio, and everything that turns by a fifth
- names: `goldenRatio` `golden_` `icosian` `count_tp` `pentagon` `fib_isSquare` `PenroseTiles` `Lucas` `Fibonacci` `icosahedr` `quasi.?crystal` `fifth.?turn` `FifthTurn` `GoldenLadder` `RootTriangle` `three_forms` `splits_and_adds` `one_node_tfae` `waves_add_one` `eisenNum` `first_wave_is_light_mod_five` `golden_congruence` `node_five` `node_thirteen` `e8_cyclotomic` `silent_in_ogg` `triality_on_planes` `silent_above_five` `twins_round_twelve` `triC_keeps_charge` `fixed_planes_are_time` `prime_coxeter` `niemeier_silent` `units_three` `turns_match` `units_five` `all_turns` `deuring_five` `deuring_thirteen` `ss_j_zero_two` `deuring_two_j` `casimir_is_zeta` `casimir_is_e8` `WholeCounts` `whole_iff` `spin_half_not_whole` `quantum dimension` `multiplicity`
- formulas: `φ ?\^ ?2|φ² = φ \+ 1` `X² \+ X − 1` `ℤ\[φ\]`
- numbers: `\b167\b` `\b144\b`
- where: Dec30/GoldenLadder, Dec30/IcosianPrimes, Dec30/FibSquares, Dec30/OneRule, Dec29/PentagonFour, Dec24/IcosianStitch, Dec25/IcosianEveryLevel, Dec25/PenroseTiles, Dec31/RootTriangle, Dec31/WholeCounts

### @cuboctahedron: Face-centred cubic lattice; cuboctahedron; jitterbug; octahedral group; Epstein zeta
- plain: twelve neighbours round one ball, and the twist that folds them
- names: `cuboctahedron` `Jitterbug` `jitterbug` `DrumWalls` `D3shell` `face.centred cubic` `Epstein` `octahedral` `ABC stacking|AbcStacking`
- where: Dec14/Jitterbug, Jan02/RestCell, Dec29/DrumWalls, Dec25/AbcStacking, Dec25/TwinObjects, Dec30/ThesisDirac

## Positive geometry

### @amplituhedron: Amplituhedron; positive Grassmannian; positroid cells; Plücker relations; on-shell diagrams
- plain: a shape whose volume is a particle collision
- names: `flips_two|flips_four` `Amplituhedron` `amplituhedron_index` `canonical4` `plucker` `positroid` `grassmannPlucker` `positive Grassmannian` `sign flip` `on.shell diagram` `Morse index` `Arkani.Hamed` `CellDefect`
- where: Dec25/AmplituhedronABL, Dec25/PositiveGeometry, Dec28/ArkaniHamed, Dec28/CellDefect, Dec28/CellGap, Dec29/AmplituhedronParity, Dec29/AmplituhedronCodes, Dec29/PositroidBoundary, Dec29/SymplecticCodes

### @cosmohedron: Cosmohedron; associahedron; cluster algebras; wavefunction of the universe; frieze patterns
- plain: polygons cut into triangles, and the universe's wave function as their sum
- names: `Cosmo` `psi_le_madeAmp` `associahedron` `cosmohedron` `cluster algebra` `GrassmannCluster` `triangulation` `frieze` `Matryoshka` `DefectJoin`
- where: Dec25/PositiveGeometry, Dec26/GrassmannCluster, Dec29/DefectJoin, Dec25/RootIILimit

### @collatz: Collatz conjecture; Terras's theorem; Baker's linear forms in logarithms; Steiner and Simons
- plain: halve it or triple it and add one; does it always come home
- names: `CollatzConjecture` `steiner` `tworun_simons` `collatz_iff` `TwoLogs` `Collatz` `linear forms? in logarithms` `Terras` `continued fraction` `CollatzWindow`
- where: Dec27/Collatz, Dec27/TwoLogs, Dec28/CollatzTable, Dec29/CollatzKnot, Dec29/CollatzWindow

## Matter and light

### @maxwell: Maxwell's equations; Lagrangian and action; Euler–Lagrange equations; Lorentz force; charge conservation; continuity equation; Noether current; minimal coupling
- plain: light, charge and force as one angle on the ways of the lattice
- names: `standing_waves` `coulomb` `force_is_waves` `gauss_units` `Coulomb` `OneLagrangian` `maxwell_of_action` `dirac_of_action` `charge_kept` `feel_limit` `flow_limit` `lorentz` `light_pays` `angle_is_action` `maxwell_div` `maxwell_iff` `triangles_are_maxwell` `current_kept` `phase_load` `hamilton_iff_lorentz` `mass_kept` `lattice_lagrangian` `minimal_coupling` `Maxwell` `Lorentz force` `electromagnet`
- formulas: `∂_ν F_μν = j_μ` `m u' = q F u` `4(p² − p pᵀ)`
- where: Jan01/OneLagrangian, Dec30/ThesisDirac (WayPhases, FccField), Dec26/DiracTwistor (Maxwell), Jan01/ThesisCh12 (Maxwell), Dec31/CascadeBoxes (LorentzForce), Dec31/ThesisCh10 (Action, Spacetime)

### @dirac: Dirac operator; Wilson and staggered fermions; Weyl spinors; chirality
- plain: the electron as a hop between twelve neighbours, with a hand
- names: `rest_spin` `slow_spin` `spinG_fits` `field_energy` `spin of the electron` `spin ½` `hop_is_dirac` `dirac_iff` `minimal_coupling` `QuarkPair` `twistor` `WilsonGap` `GoldenDirac` `goldenDirac` `spinor` `chirality` `Dirac` `Wilson term` `zitterbewegung` `Weyl spinor`
- where: Jan01/TorsionForms (Electron, Field), Dec30/ThesisDirac, Dec26/DiracTwistor, Dec27/DefectClimb, Dec29/DiracHands

### @mass: Fermion masses; mass generation; three generations; quark model
- plain: mass is what comes home turned
- names: `MassRule` `TurnCost` `TurnHand` `crystal_no_mass` `Generations` `ColourMass` `quark` `generation` `QuarkDynkin` `GoldenAngles` `QuarkStaircase` `PairInterference` `HiggsDepth` `TopPair` `pairSum` `top quark` `Higgs` `FamilyCoupling` `one_coupling` `Yukawa` `cubic form of E₆` `27·27·27` `family symmetry` `Kept` `massMatrix` `Koide` `koide_iff` `koide_of_contacts` `Brannen` `circulant` `cross product` `Levi-Civita` `vol_is_spin` `fair part` `three_masses_iff` `family breaking` `phase` `phase_is_j` `second Koide relation` `kappa_iff` `hand_cost` `fair_cost_two_equal` `flow_moves` `lepton phase 2/9` `hand_is_spin` `size of the hand` `every_hole` `weak mixing angle` `Weinberg angle` `3/13`
- where: Dec30/MassRule, Dec30/ThesisCh7, Dec30/ThesisCh8, Dec30/ThesisDirac, Dec31/FamilyCoupling

### @alpha: Fine-structure constant; anomalous magnetic moment; vacuum polarisation; Landau levels
- plain: how strongly light holds on to charge; derived, `1/α = 137.0359991494…` (`light_between`), between the values of 2018 and 2022; the routes by the running of the sea, defect angles and ray counts are speculative
- names: `AlphaEmission` `alpha_emission` `emission` `kicked_light` `energy_taken` `mode_maxwell` `wave_photons` `box_sum` `sky_axis` `one_photon` `alpha_read` `soft photon` `bremsstrahlung` `Bloch–Nordsieck` `coherent state` `chance of a photon` `alpha_cell_is_rest` `rest_iff` `step_is_E8` `step_even_unimodular` `even_quad` `network_walks` `table_is_brandt` `step_scale` `step_ring` `curve_and_roots` `order_on_roots` `turn_roots` `one_number` `alpha_from_laws` `headline_degree` `headline_irrational` `alpha_on_forms` `delta_is_forms` `cuspDet_is_forms` `formsDet` `alpha_chain` `chain_starts` `hopBesideSea` `goesOut` `light_between` `two_deltas` `cusp_coupling` `deltaRule` `delta_is_tower` `saddle_is_tower` `towerDelta` `tower_series` `ihara_tower` `cuspDet_is_modes` `rule_is_sea` `delta_from_roots` `out_or_inside` `ways_and_steps` `not_among_the_ways` `twelve_at_most` `which_network` `cell_and_network` `pass_is_one` `chances_add_to_one` `alpha_most_room` `most_room` `alpha_is_one_photon` `log det` `escape probability` `one photon` `unitarity` `light_137` `dark_seven` `dark_iff` `carried` `walls_carried` `dark pattern` `selection rule` `144 − 7` `alpha_of_waves` `wave_costs` `holds_eq` `cell_is_alpha` `force_is_waves` `standing wave` `wave mechanism` `cavity` `one_unit` `step_costs_alpha` `ringing_137` `standing_blocked` `DrumWalls` `alpha_from_network` `every_coupling` `no_value_follows` `RunningElectron` `SpinSlip` `JitterbugPhase` `AlphaDigits` `LightMass` `GapSurvival` `anomalous magnetic` `fine.structure` `Schwinger` `vacuum polari[sz]ation` `e8_roots_fix_the_level` `twoStep_eq_240_iff` `twoStep_eq_trace` `twoStep_ge` `alpha_level` `the roots of E8 fix the level` `6 tr B2^2 - 4h` `roots_on_both_sides` `network_counts_roots` `ramified_167` `one algebra on both sides of the 240` `plus_one_137_iff` `trace_B5_sq_iff` `trace_B3_sq_iff` `readings_at_167` `sq5_eq_136_iff` `sq3_eq_72_iff` `137 at 167 and 191` `alpha_at_root_level` `tree_has_the_levels_counts` `counts_167` `alpha at the level the roots pick`
- numbers: `137\.03` `1/137`
- where: Jan02/AlphaEmission (Mode, Box, Emission), Jan01/OneLagrangian (Waves, Alpha, Cell, Room, Unit, Hop, Between, Derivation), Dec29/DrumWalls, Jan01/CavityPrimes, Dec31/AlphaNetwork, Jan01/CuspDressing, Jan01/TowerStitch (AlphaTower, Saddle), docs/DERIVATION_CHAIN_CLEAN.md §3.1.4 and appendix I, Dec29/SpinSlip, Dec29/LightMass, Dec26/RunningElectron, Dec26/JitterbugPhase, Dec26/LightCoupling, Dec26/ScratchAlpha, Dec14/AlphaDigits, Dec14/GapSurvival, Jan02/E8Level

### @navierstokes: Navier–Stokes equations; vortex stretching; blow-up
- plain: how a fluid's whirls feed themselves
- names: `NavierStokesA` `NavierStokesC` `stretch_mean_bound` `stretching` `vorticity|vortex` `Navier.Stokes` `VortexStretch` `not_navierStokesA` `UnforcedBreakdown` `breakdown_every_viscosity` `Beltrami` `steady flow` `Lamb` `hand_steady` `light_flow` `SphereFlow` `limits_torus` `limits_circle` `ball_is_factor` `critical power` `locking` `locks` `finite_range_decay` `locked_torus` `vortex_is_area` `curve_return` `prime_torus` `lehmer_iff_never_closes` `Kronecker's theorem` `time_mean` `prime_spacetime` `height_spacetime` `limits_together`
- where: Jan01/LightVortex, Dec31/FluidBreakdown, Dec30/FiveProved, Dec25/IndexFlow, Dec25/PatchGap, Dec25/VortexJoins, Dec25/ColeyProblems
