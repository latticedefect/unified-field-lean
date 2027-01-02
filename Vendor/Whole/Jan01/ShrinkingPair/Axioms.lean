import Vendor.Whole.Jan01.ShrinkingPair.SixFly
import Vendor.Whole.Jan01.ShrinkingPair.QuantumProved
import Vendor.Whole.Jan01.ShrinkingPair.Einstein
import Vendor.Whole.Jan01.ShrinkingPair.VacuumPush
import Vendor.Whole.Jan01.ShrinkingPair.Halting
import Vendor.Whole.Jan01.ShrinkingPair.LightLimit
import Vendor.Whole.Jan01.ShrinkingPair.FlightWaves
import Vendor.Whole.Jan01.ShrinkingPair.LimitEnds
import Vendor.Whole.Jan01.ShrinkingPair.PairFalls
import Vendor.Whole.Jan01.ShrinkingPair.Ring
import Vendor.Whole.Jan01.ShrinkingPair.TwoHoles
import Vendor.Whole.Jan01.ShrinkingPair.ChargedHoles
import Vendor.Whole.Jan01.ShrinkingPair.Balanced
import Vendor.Whole.Jan01.ShrinkingPair.MergeOrPass
import Vendor.Whole.Jan01.ShrinkingPair.PairMaking
import OAI.PortShim2
import OAI.LinearAlgebra.SpectralBooks.Increment

/-!
# Axioms of the folder, in one place

Also the test that OpenAI's Newtonian modules can be imported beside the rest of their port: `OAI.PortShim2`, which the ERH proof reaches, and the modules of this folder.
-/

#print axioms RH.ShrinkingPair.energy_conserved
#print axioms RH.ShrinkingPair.pair_closes
#print axioms RH.ShrinkingPair.every_start
#print axioms RH.ShrinkingPair.horizon_stops_it
#print axioms RH.ShrinkingPair.six_fly_off
#print axioms RH.ShrinkingPair.simon_is_false
#print axioms RH.ShrinkingPair.painleve
#print axioms RH.ShrinkingPair.lasts_iff
#print axioms RH.ShrinkingPair.Quantum.quantum_floor
#print axioms RH.ShrinkingPair.Quantum.semiclassical_escape
#print axioms RH.ShrinkingPair.Quantum.six_entangle
#print axioms RH.ShrinkingPair.einstein_gives_the_pull
#print axioms RH.ShrinkingPair.kepler_third
#print axioms RH.ShrinkingPair.kepler_exact
#print axioms RH.ShrinkingPair.push_needs_the_pair
#print axioms RH.ShrinkingPair.Halting.gaussian_halting_probability
#print axioms RH.ShrinkingPair.Halting.newton_solves_halting
#print axioms RH.ShrinkingPair.Halting.survival_not_computable
#print axioms RH.ShrinkingPair.Halting.survival_irrational
#print axioms RH.ShrinkingPair.Halting.computable_iff_five
#print axioms RH.ShrinkingPair.Halting.known_from_below
#print axioms RH.ShrinkingPair.Halting.end_not_computable_from_start
#print axioms RH.ShrinkingPair.LightLimit.nobody_gets_to_infinity
#print axioms RH.ShrinkingPair.LightLimit.speed_lt_light
#print axioms RH.ShrinkingPair.LightLimit.no_force_gets_to_infinity
#print axioms RH.ShrinkingPair.LightLimit.flight_iff_no_limit
#print axioms RH.ShrinkingPair.LightLimit.slower_than_light
#print axioms RH.ShrinkingPair.LightLimit.starts_with_limit
#print axioms RH.ShrinkingPair.FlightWaves.first_silent
#print axioms RH.ShrinkingPair.FlightWaves.trace_is_energy
#print axioms RH.ShrinkingPair.FlightWaves.source_diverges
#print axioms RH.ShrinkingPair.FlightWaves.six_bodies_source
#print axioms RH.ShrinkingPair.FlightWaves.strain_is_the_well
#print axioms RH.ShrinkingPair.FlightWaves.face_on_speeds
#print axioms RH.ShrinkingPair.FlightWaves.strain_capped
#print axioms RH.ShrinkingPair.FlightWaves.strain_outside_horizon
#print axioms RH.ShrinkingPair.LimitEnds.longest
#print axioms RH.ShrinkingPair.LimitEnds.limit_every_start
#print axioms RH.ShrinkingPair.LimitEnds.limit_ends_iff
#print axioms RH.ShrinkingPair.LimitEnds.limit_lasts
#print axioms RH.ShrinkingPair.PairFalls.pair_falls
#print axioms RH.ShrinkingPair.PairFalls.fall_iff_limit
#print axioms RH.ShrinkingPair.PairFalls.flight_or_fall
#print axioms RH.ShrinkingPair.SideBySide.empty_iff_holomorphic
#print axioms RH.ShrinkingPair.SideBySide.bodies_force
#print axioms RH.ShrinkingPair.SideBySide.bodies_empty
#print axioms RH.ShrinkingPair.SideBySide.push
#print axioms RH.ShrinkingPair.SideBySide.push_zero_iff
#print axioms RH.ShrinkingPair.SideBySide.side_by_side
#print axioms RH.ShrinkingPair.Holonomy.holonomy
#print axioms RH.ShrinkingPair.Holonomy.loop_reads_energy
#print axioms RH.ShrinkingPair.Holonomy.strain_is_holonomy
#print axioms RH.ShrinkingPair.Holonomy.pair_turns
#print axioms RH.ShrinkingPair.Holonomy.ring_turn
#print axioms RH.ShrinkingPair.Holonomy.ring_silent
#print axioms RH.ShrinkingPair.Holonomy.dark_inside
#print axioms RH.ShrinkingPair.Holonomy.dark_count
#print axioms RH.ShrinkingPair.Holonomy.rest_iff_dark
#print axioms RH.ShrinkingPair.Ring.ring_moves
#print axioms RH.ShrinkingPair.Ring.silent_ring
#print axioms RH.ShrinkingPair.Weyl.weyl_vacuum_iff
#print axioms RH.ShrinkingPair.Weyl.still_iff
#print axioms RH.ShrinkingPair.Rods.ends_empty
#print axioms RH.ShrinkingPair.TwoHoles.holes_empty
#print axioms RH.ShrinkingPair.TwoHoles.one_hole
#print axioms RH.ShrinkingPair.TwoHoles.axis_angle
#print axioms RH.ShrinkingPair.TwoHoles.between_open
#print axioms RH.ShrinkingPair.TwoHoles.nobody_rests
#print axioms RH.ShrinkingPair.TwoHoles.two_push
#print axioms RH.ShrinkingPair.TwoHoles.cross_ratio
#print axioms RH.ShrinkingPair.TwoHoles.newton_far
#print axioms RH.ShrinkingPair.TwoHoles.blows_up
#print axioms RH.ShrinkingPair.StaticLight.light_stress
#print axioms RH.ShrinkingPair.StaticLight.electric_iff
#print axioms RH.ShrinkingPair.ChargedHoles.charged_empty
#print axioms RH.ShrinkingPair.ChargedHoles.charged_holes
#print axioms RH.ShrinkingPair.ChargedHoles.one_charged
#print axioms RH.ShrinkingPair.ChargedHoles.charged_angle
#print axioms RH.ShrinkingPair.ChargedHoles.charged_force
#print axioms RH.ShrinkingPair.ChargedHoles.less_with_charge
#print axioms RH.ShrinkingPair.ChargedHoles.force_vanishes
#print axioms RH.ShrinkingPair.Balanced.balanced_iff
#print axioms RH.ShrinkingPair.Balanced.balanced_bodies
#print axioms RH.ShrinkingPair.Balanced.between_regular
#print axioms RH.ShrinkingPair.Balanced.hang_iff
#print axioms RH.ShrinkingPair.Balanced.hang_anywhere
#print axioms RH.ShrinkingPair.SmallMoves.work_kept
#print axioms RH.ShrinkingPair.SmallMoves.speed_law
#print axioms RH.ShrinkingPair.SmallMoves.push_law
#print axioms RH.ShrinkingPair.SmallMoves.path_is_shortest
#print axioms RH.ShrinkingPair.MergeOrPass.merge_or_pass
#print axioms RH.ShrinkingPair.MergeOrPass.small_merges
#print axioms RH.ShrinkingPair.MergeOrPass.slow_small
#print axioms RH.ShrinkingPair.MergeOrPass.two_holes
#print axioms RH.ShrinkingPair.MergeOrPass.equal_holes
#print axioms RH.ShrinkingPair.PairMaking.backward_is_anti
#print axioms RH.ShrinkingPair.PairMaking.energy_kept
#print axioms RH.ShrinkingPair.PairMaking.never_turns
#print axioms RH.ShrinkingPair.PairMaking.two_bands
#print axioms RH.ShrinkingPair.PairMaking.pair_cost
#print axioms RH.ShrinkingPair.PairMaking.pair_mass
#print axioms RH.ShrinkingPair.PairMaking.light_needs_a_partner
#print axioms RH.ShrinkingPair.PairMaking.free_pair_iff
#print axioms RH.ShrinkingPair.PairMaking.partner_stays
#print axioms RH.ShrinkingPair.PairMaking.partner_near
#print axioms RH.ShrinkingPair.PairMaking.edge_potential
#print axioms RH.ShrinkingPair.PairMaking.edge_tanh
#print axioms RH.ShrinkingPair.PairMaking.free_somewhere_iff
#print axioms RH.ShrinkingPair.PairMaking.no_own_kind
#print axioms RH.ShrinkingPair.PairMaking.gas_rests_iff
#print axioms RH.ShrinkingPair.PairMaking.gas_or_pairs
