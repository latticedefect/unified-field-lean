import Vendor.Whole.Dec24.OpenaiLawBridge.Group
import Vendor.Whole.Dec24.OpenaiLawBridge.Lattice
import Vendor.Whole.Dec24.OpenaiLawBridge.Slice
import Vendor.Whole.Dec24.OpenaiLawBridge.Letter

/-! The axioms of every theorem of `Vendor/Whole/Dec24/OpenaiLawBridge/`. Run: `lake env lean intake/raw/plans_2026-12-24/ym_openai_law/Axioms.lean`. -/

-- Group
#print axioms RH.OpenaiLawBridge.suEquiv_apply
#print axioms RH.OpenaiLawBridge.suEquiv_symm_apply
#print axioms RH.OpenaiLawBridge.suEquiv_mat
#print axioms RH.OpenaiLawBridge.suMeas_apply
#print axioms RH.OpenaiLawBridge.suMeas_symm_apply
#print axioms RH.OpenaiLawBridge.map_sunHaar
#print axioms RH.OpenaiLawBridge.measurePreserving_suEquiv
#print axioms RH.OpenaiLawBridge.measurePreserving_suMeas
#print axioms RH.OpenaiLawBridge.price_suEquiv
#print axioms RH.OpenaiLawBridge.price_suEquiv_eq_plaq

-- Lattice
#print axioms RH.OpenaiLawBridge.sum_pairs_lt
#print axioms RH.OpenaiLawBridge.configEquiv_apply
#print axioms RH.OpenaiLawBridge.configEquiv_symm_apply
#print axioms RH.OpenaiLawBridge.measurePreserving_configEquiv
#print axioms RH.OpenaiLawBridge.travel_square_configEquiv
#print axioms RH.OpenaiLawBridge.energy_configEquiv
#print axioms RH.OpenaiLawBridge.wilsonAction_eq
#print axioms RH.OpenaiLawBridge.exp_wilsonAction_eq
#print axioms RH.OpenaiLawBridge.wilsonPartitionFunction_eq
#print axioms RH.OpenaiLawBridge.wilsonExpectation_eq_of_bounded
#print axioms RH.OpenaiLawBridge.wilsonExpectation_eq
#print axioms RH.OpenaiLawBridge.configEquiv_gauge
#print axioms RH.OpenaiLawBridge.wilsonAction_gaugeTransform_of_energy_gauge
#print axioms RH.OpenaiLawBridge.gaugeInvariant_of_gaugeTransform
#print axioms RH.OpenaiLawBridge.measurePreserving_pubEquiv
#print axioms RH.OpenaiLawBridge.wilsonEnergy_eq_energy
#print axioms RH.OpenaiLawBridge.wilsonEnergy_pubEquiv
#print axioms RH.OpenaiLawBridge.gibbs_preserving_law
#print axioms RH.OpenaiLawBridge.gibbs_preserving
#print axioms RH.OpenaiLawBridge.wilsonExpectation_eq_public

-- Slice
#print axioms RH.OpenaiLawBridge.rowEquiv_symm_apply
#print axioms RH.OpenaiLawBridge.rowEquiv_symm_forward
#print axioms RH.OpenaiLawBridge.leafEquiv_apply
#print axioms RH.OpenaiLawBridge.threadEquiv_apply
#print axioms RH.OpenaiLawBridge.measurePreserving_leafEquiv
#print axioms RH.OpenaiLawBridge.measurePreserving_threadEquiv
#print axioms RH.OpenaiLawBridge.smallLoop_leafEquiv
#print axioms RH.OpenaiLawBridge.connect_leafEquiv
#print axioms RH.OpenaiLawBridge.potential_leafEquiv
#print axioms RH.OpenaiLawBridge.transition_leafEquiv
#print axioms RH.OpenaiLawBridge.weight_leafEquiv
#print axioms RH.OpenaiLawBridge.heat_leafEquiv
#print axioms RH.OpenaiLawBridge.kin_leafEquiv
#print axioms RH.OpenaiLawBridge.leafEquiv_sliceRotate
#print axioms RH.OpenaiLawBridge.heat_repaint
#print axioms RH.OpenaiLawBridge.transferKernel_nnKernel
#print axioms RH.OpenaiLawBridge.integral_cycle_congr
#print axioms RH.OpenaiLawBridge.closed_replicate
#print axioms RH.OpenaiLawBridge.periodZ_eq_cyclic
#print axioms RH.OpenaiLawBridge.periodZ_eq_boxZ
#print axioms RH.OpenaiLawBridge.boxZ_eq_partition
#print axioms RH.OpenaiLawBridge.boxZ_eq_partition_of_seen
#print axioms RH.OpenaiLawBridge.card_flat
#print axioms RH.OpenaiLawBridge.card_tile
#print axioms RH.OpenaiLawBridge.linkKernel_plaquette
#print axioms RH.OpenaiLawBridge.interior_of
#print axioms RH.OpenaiLawBridge.wilsonExpectation_reflection_nonneg'
#print axioms RH.OpenaiLawBridge.wilsonExpectation_reflection_nonneg

-- Letter
#print axioms RH.OpenaiLawBridge.integral_su2
#print axioms RH.OpenaiLawBridge.ret_su2
#print axioms RH.OpenaiLawBridge.linkWeight_su2
#print axioms RH.OpenaiLawBridge.linkZ_su2
#print axioms RH.OpenaiLawBridge.letter_su2_haar
#print axioms RH.OpenaiLawBridge.letter_su2
#print axioms RH.OpenaiLawBridge.letter_su2_eq_kappa
#print axioms RH.OpenaiLawBridge.letter_su2_eq_mR
#print axioms RH.OpenaiLawBridge.letter_su2_strictMono
#print axioms RH.OpenaiLawBridge.existsUnique_letter_su2
#print axioms RH.OpenaiLawBridge.letter_su2_couplingStar
#print axioms RH.OpenaiLawBridge.brandt167_cusp_letter
#print axioms RH.OpenaiLawBridge.linkKernel_plaquette_su2

