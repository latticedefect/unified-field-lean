import Vendor.Whole.Dec27.CMTorus.HodgeJoins
import Vendor.Whole.Dec27.CMTorus.HodgeNS
import Vendor.Whole.Dec27.CMTorus.HodgeRingGrh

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
