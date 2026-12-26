import Vendor.Whole.Dec26.ScratchAlpha.RunningElectron
import Vendor.Whole.Dec26.ScratchAlpha.Wobble
import Vendor.Whole.Dec26.ScratchAlpha.WilsonZeta
import Vendor.Whole.Dec26.ScratchAlpha.Heat
import Vendor.Whole.Dec26.ScratchAlpha.Selects
import Vendor.Whole.Dec26.ScratchAlpha.HardLimit
import Vendor.Whole.Dec26.ScratchAlpha.OneCoupling
import Vendor.Whole.Dec26.ScratchAlpha.SelfAdjust
import Vendor.Whole.Dec26.ScratchAlpha.EdgeOfLight

/-! Tom, 2026-12-26: "just put them into scratch". Side work on `α`: textbook loops put in by hand, and side arguments. Nothing in the tree imports it. Its axioms. -/
#print axioms RH.RunningElectron.free_cannot
#print axioms RH.RunningElectron.kick
#print axioms RH.RunningElectron.loop_eq
#print axioms RH.RunningElectron.loop_zero
#print axioms RH.RunningElectron.loop_strictMono
#print axioms RH.RunningElectron.loop_linear
#print axioms RH.RunningElectron.at_rest
#print axioms RH.RunningElectron.runs
#print axioms RH.RunningElectron.rate
#print axioms RH.RunningElectron.ends
#print axioms RH.RunningElectron.dirac_square
#print axioms RH.RunningElectron.answers
#print axioms RH.RunningElectron.rate_is_answer
#print axioms RH.RunningElectron.spin_wins
#print axioms RH.RunningElectron.wob_eq
#print axioms RH.RunningElectron.wobble_at_rest
#print axioms RH.RunningElectron.wobble
#print axioms RH.RunningElectron.wobble_less
#print axioms RH.RunningElectron.modes
#print axioms RH.RunningElectron.zetas
#print axioms RH.RunningElectron.areas
#print axioms RH.RunningElectron.electron_is_torus
#print axioms RH.RunningElectron.areas_total
#print axioms RH.RunningElectron.rate_is_zeta
#print axioms RH.RunningElectron.rate_is_torus
#print axioms RH.RunningElectron.rate_is_primes
#print axioms RH.RunningElectron.across
#print axioms RH.RunningElectron.wobble_is_across
#print axioms RH.RunningElectron.bend_is_torus
#print axioms RH.RunningElectron.loop_is_bend
#print axioms RH.RunningElectron.coth_heat
#print axioms RH.RunningElectron.run_is_heat
#print axioms RH.RunningElectron.heat_settles
#print axioms RH.RunningElectron.wobble_is_heat
#print axioms RH.RunningElectron.falls_with_heat
#print axioms RH.RunningElectron.settles_at_heat
#print axioms RH.RunningElectron.same_heat
#print axioms RH.RunningElectron.smooth_selects_nothing
#print axioms RH.RunningElectron.light_smooth
#print axioms RH.RunningElectron.torus_selects_nothing
#print axioms RH.RunningElectron.pulled_law
#print axioms RH.RunningElectron.three_fates
#print axioms RH.RunningElectron.balance
#print axioms RH.RunningElectron.balance_alpha
#print axioms RH.RunningElectron.whole_eq
#print axioms RH.RunningElectron.share_lt
#print axioms RH.RunningElectron.share_smooth
#print axioms RH.RunningElectron.share_le
#print axioms RH.RunningElectron.hardRate_lt
#print axioms RH.RunningElectron.never_breaks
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
#print axioms RH.JitterbugPhase.edge_rule
#print axioms RH.JitterbugPhase.breaks_is_edge
#print axioms RH.JitterbugPhase.corners_count
#print axioms RH.JitterbugPhase.corners_even
#print axioms RH.JitterbugPhase.triangles_even
#print axioms RH.JitterbugPhase.oneCopy_eq
#print axioms RH.JitterbugPhase.glued_split
