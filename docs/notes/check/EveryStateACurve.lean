import Vendor.Whole.Dec27.CMTorus.HodgeJoins
import Vendor.Whole.Dec27.CMTorus.HodgeNS
import Vendor.Whole.Dec27.CMTorus.HodgeRingGrh
import Vendor.Whole.Dec27.CMTorus.HodgeTate
import Vendor.Whole.Dec27.CMTorus.HodgeTateCurves
import Vendor.Whole.Dec27.CMTorus.HodgeTateJoins
import Vendor.Whole.Dec28.FrobeniusCount.Joins
import Vendor.Whole.Dec28.FrobeniusCount.UnitRoot
import Vendor.Whole.Dec28.FrobeniusCount.HodgeSlope
import Vendor.Whole.Dec28.FrobeniusCount.TateTrace
import Vendor.Whole.Dec28.OneFrobenius.Legs

/-! Prints the axioms of the headline theorems of `docs/notes/07_every_state_a_curve.md`. Not a member of the build: run it
from the repository root with `sh scripts/lean_queue.sh docs/notes/check/EveryStateACurve.lean`. Each line should print
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors
#print axioms RH.CMTorus.HodgeRing.der_mul
#print axioms RH.CMTorus.HodgeRing.der_comm
#print axioms RH.CMTorus.HodgeRing.Fo_Eo
#print axioms RH.CMTorus.HodgeRing.Ho_Eo
#print axioms RH.CMTorus.HodgeRing.Ho_Fo
#print axioms RH.CMTorus.HodgeRing.der_K_Hpq
#print axioms RH.CMTorus.HodgeRing.sl2_kills
#print axioms RH.CMTorus.HodgeRing.neg_weight_zero
#print axioms RH.CMTorus.HodgeRing.dec_exists
#print axioms RH.CMTorus.HodgeRing.dec_eq_zero
#print axioms RH.CMTorus.HodgeRing.pol
#print axioms RH.CMTorus.HodgeRing.fft
#print axioms RH.CMTorus.HodgeRing.hodge_noncm
#print axioms RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all
#print axioms RH.CMTorus.HodgeRing.riemannClass_mem_Hdg_of_isAppellHumbert
#print axioms RH.CMTorus.HodgeRing.Hdg_one_eq_formClasses
#print axioms RH.CMTorus.HodgeRing.hodge_classes_generated_by_line_bundles_all
#print axioms RH.CMTorus.HodgeRing.pointClass_eq_formBasis
#print axioms RH.CMTorus.HodgeRing.Phi_mul
#print axioms RH.CMTorus.HodgeRing.Hdg_one_eq_Phi
#print axioms RH.CMTorus.HodgeRing.Hdg_one_noncm_Phi
#print axioms RH.CMTorus.HodgeRing.ring_hodge_index
#print axioms RH.CMTorus.HodgeRing.band_iff_holeShape_root
#print axioms RH.CMTorus.HodgeRing.strictRoot_hodge
#print axioms RH.CMTorus.HodgeRing.holeShape_nsRank
#print axioms RH.CMTorus.HodgeRing.network_hodge
#print axioms RH.CMTorus.HodgeRing.rp_hodge
#print axioms RH.CMTorus.HodgeRing.strong_coupling_curves_two
#print axioms RH.CMTorus.HodgeRing.strong_coupling_curves
#print axioms RH.CMTorus.HodgeRing.uniformGap_curves
#print axioms RH.CMTorus.HodgeRing.holeShape_eq_attractor
#print axioms RH.CMTorus.HodgeRing.overExtremal_iff_shape
#print axioms RH.CMTorus.HodgeRing.attractor_hodge
#print axioms RH.CMTorus.HodgeRing.gowdy_hodge
#print axioms RH.CMTorus.HodgeRing.turok_three_hodge
#print axioms RH.CMTorus.HodgeRing.su3_corner_hodge
#print axioms RH.CMTorus.HodgeRing.sl2_invariant_rational
#print axioms RH.CMTorus.HodgeRing.frob_e
#print axioms RH.CMTorus.HodgeRing.Fr_Hpq
#print axioms RH.CMTorus.HodgeRing.ext_le_PSum
#print axioms RH.CMTorus.HodgeRing.tate_mem_Hpq
#print axioms RH.CMTorus.HodgeRing.tateCl_eq_Hdg
#print axioms RH.CMTorus.HodgeRing.tate_classes_generated_by_divisors
#print axioms RH.CMTorus.HodgeRing.card_tower_shape
#print axioms RH.CMTorus.HodgeRing.strict_of_coprime
#print axioms RH.CMTorus.HodgeRing.hgen_of_coprime
#print axioms RH.CMTorus.HodgeRing.tate_ordinary
#print axioms RH.CMTorus.HodgeRing.tate_ordinary_eq_Hdg
#print axioms RH.CMTorus.HodgeRing.frey_corner
#print axioms RH.CMTorus.HodgeRing.frey_card_shape
#print axioms RH.CMTorus.HodgeRing.frey_tate
#print axioms RH.CMTorus.HodgeRing.frey_tate_of_ne_zero
#print axioms RH.CMTorus.HodgeRing.frey_isElliptic_iff
#print axioms RH.CMTorus.HodgeRing.frey_tate_deuring
#print axioms RH.CMTorus.HodgeRing.abc_frey_corners
#print axioms RH.CMTorus.HodgeRing.root_mem_endSet
#print axioms RH.CMTorus.HodgeRing.frob_pullback
#print axioms RH.CMTorus.HodgeRing.tate_two_eq_NS
#print axioms RH.CMTorus.HodgeRing.deg_eq_normSq
#print axioms RH.CMTorus.HodgeRing.galois_corner
#print axioms RH.CMTorus.HodgeRing.galois_companion
#print axioms RH.CMTorus.HodgeRing.frobenius_quadratic_tate
#print axioms RH.CMTorus.HodgeRing.galois_tate
#print axioms RH.CMTorus.HodgeRing.hgen_iff_angle
#print axioms RH.CMTorus.HodgeRing.ordinary_angle
#print axioms RH.CMTorus.HodgeRing.network_frobenius
#print axioms RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius
#print axioms RH.FrobeniusCount.card_fixed_eq_deg
#print axioms RH.FrobeniusCount.card_ker_le_of_xRep
#print axioms RH.FrobeniusCount.frobenius_charPoly_ap
#print axioms RH.FrobeniusCount.galois_companion_ap
#print axioms RH.FrobeniusCount.unit_root
#print axioms RH.FrobeniusCount.ordinary_iff_unit_root
#print axioms RH.FrobeniusCount.supersingular_slope
#print axioms RH.FrobeniusCount.frey_tateParameter
#print axioms RH.FrobeniusCount.universal_F1
#print axioms RH.FrobeniusCount.complex_F1
#print axioms RH.FrobeniusCount.hodge_unique
#print axioms RH.FrobeniusCount.slope_one_unique
#print axioms RH.FrobeniusCount.frobenius_F1_divisible
#print axioms RH.FrobeniusCount.frobenius_gr0_unit
#print axioms RH.FrobeniusCount.frobenius_Hpq_slope
#print axioms RH.FrobeniusCount.tate_frobenius_quadratic
#print axioms RH.FrobeniusCount.trace_frobenius_tateModule
#print axioms RH.OneFrobenius.vacuum_kerrDelta
#print axioms RH.OneFrobenius.step_vacuum_kerrDelta
#print axioms RH.OneFrobenius.vacuum_frobenius
#print axioms RH.OneFrobenius.hole_kerrDelta_complex
#print axioms RH.OneFrobenius.state_frobenius
#print axioms RH.OneFrobenius.trace_sq_lt
#print axioms RH.OneFrobenius.curve_strictRoot
#print axioms RH.OneFrobenius.curve_root_pow
#print axioms RH.OneFrobenius.supersingular_edge
#print axioms RH.OneFrobenius.count_eq_mass_deficit
#print axioms RH.OneFrobenius.lefschetz_tate_pow
#print axioms RH.OneFrobenius.symTrace_add_two
#print axioms RH.OneFrobenius.trace_pow_eq_powerSum
#print axioms RH.OneFrobenius.symStalk_tate
#print axioms RH.OneFrobenius.sym10_counts
#print axioms RH.OneFrobenius.Fr_ksClass
#print axioms RH.OneFrobenius.ksClass_ne_zero
#print axioms RH.OneFrobenius.kugaSato_trace
#print axioms RH.OneFrobenius.kugaSato_pure
#print axioms RH.OneFrobenius.sym10_model
#print axioms RH.OneFrobenius.local_legs
#print axioms RH.OneFrobenius.frey_local_legs
#print axioms RH.OneFrobenius.leg_degree
#print axioms RH.OneFrobenius.one_degree
#print axioms RH.OneFrobenius.freyHasGaloisRep_iff
