import Vendor.Whole.Dec26.JitterbugPhase.Resonance
import Vendor.Whole.Dec26.JitterbugPhase.OneCoupling
import Vendor.Whole.Dec26.JitterbugPhase.SelfAdjust
import Vendor.Whole.Dec26.JitterbugPhase.LightRung
import Vendor.Whole.Dec26.JitterbugPhase.ThreeCopies
import Vendor.Whole.Dec26.JitterbugPhase.EdgeOfLight
import Vendor.Whole.Dec26.JitterbugPhase.PrimeSelects

/-! The axioms of `RH.JitterbugPhase`. -/
#print axioms RH.JitterbugPhase.mem_P_iff
#print axioms RH.JitterbugPhase.cell_cell
#print axioms RH.JitterbugPhase.perp_iff
#print axioms RH.JitterbugPhase.golden_perp
#print axioms RH.JitterbugPhase.turn_turn
#print axioms RH.JitterbugPhase.J_sq
#print axioms RH.JitterbugPhase.turn_phase
#print axioms RH.JitterbugPhase.phase_unit
#print axioms RH.JitterbugPhase.all_shear
#print axioms RH.JitterbugPhase.one_frequency
#print axioms RH.JitterbugPhase.quarter_and_half
#print axioms RH.JitterbugPhase.five_stages
#print axioms RH.JitterbugPhase.golden_window
#print axioms RH.JitterbugPhase.four_sizes
#print axioms RH.JitterbugPhase.poles_eq
#print axioms RH.JitterbugPhase.resonance
#print axioms RH.JitterbugPhase.poles_mirror
#print axioms RH.JitterbugPhase.poles_golden
#print axioms RH.JitterbugPhase.golden_sizes
#print axioms RH.JitterbugPhase.never_positive
#print axioms RH.JitterbugPhase.one_free_number
#print axioms RH.JitterbugPhase.every_coupling
#print axioms RH.JitterbugPhase.form_with_coupling
#print axioms RH.JitterbugPhase.golden_never
#print axioms RH.JitterbugPhase.swings
#print axioms RH.JitterbugPhase.shrinks
#print axioms RH.JitterbugPhase.settles
#print axioms RH.JitterbugPhase.gives_less
#print axioms RH.JitterbugPhase.three_is_value
#print axioms RH.JitterbugPhase.steps_near
#print axioms RH.JitterbugPhase.holds
#print axioms RH.JitterbugPhase.breaks
#print axioms RH.JitterbugPhase.overlap
#print axioms RH.JitterbugPhase.glue_is_wilson
#print axioms RH.JitterbugPhase.passes_on
#print axioms RH.JitterbugPhase.ring_is_light
#print axioms RH.JitterbugPhase.turn_is_triality
#print axioms RH.JitterbugPhase.phase_keeps_triality
#print axioms RH.JitterbugPhase.star_of_cell
#print axioms RH.JitterbugPhase.X_of_cell
#print axioms RH.JitterbugPhase.magnets
#print axioms RH.JitterbugPhase.electron_on_rung
#print axioms RH.JitterbugPhase.turn3_turn3
#print axioms RH.JitterbugPhase.axes_add
#print axioms RH.JitterbugPhase.copies_eq
#print axioms RH.JitterbugPhase.copies_mix
#print axioms RH.JitterbugPhase.copies_six
#print axioms RH.JitterbugPhase.no_averaging
#print axioms RH.JitterbugPhase.centre_creased
#print axioms RH.JitterbugPhase.rest_selected
#print axioms RH.JitterbugPhase.hard_six
#print axioms RH.JitterbugPhase.edge_rule
#print axioms RH.JitterbugPhase.breaks_is_edge
#print axioms RH.JitterbugPhase.corners_count
#print axioms RH.JitterbugPhase.corners_even
#print axioms RH.JitterbugPhase.triangles_even
#print axioms RH.JitterbugPhase.oneCopy_eq
#print axioms RH.JitterbugPhase.glued_split
#print axioms RH.JitterbugPhase.spread_pos
#print axioms RH.JitterbugPhase.plaquette_strictMono
#print axioms RH.JitterbugPhase.one_strength
#print axioms RH.JitterbugPhase.prime_fixes_glue
#print axioms RH.JitterbugPhase.band_iff_glue
#print axioms RH.JitterbugPhase.glue_is_spin
#print axioms RH.JitterbugPhase.prime_fixes_alpha
