-- The light layer of the strong-BSD joins: Mathlib, `Statement.lean`, the Leech-lattice port's `IsotropicBound` and OpenAI's `Double`
-- (ported, Mathlib only) beneath it. `AxiomsCurve.lean` prints the specializations to `curveL` (heavy: the weakBSD cone).
import Vendor.Whole.Dec29.StrongBSD.ResidualEntropy
import Vendor.Whole.Dec29.StrongBSD.CasselsTateAlternating

#print axioms RH.StrongBSD.tendsto_div_pow_of_order
#print axioms RH.StrongBSD.exists_continues
#print axioms RH.StrongBSD.order_of_continues
#print axioms RH.StrongBSD.leading_of_continues
#print axioms RH.StrongBSD.div_pow_tendsto_of_continues
#print axioms RH.StrongBSD.zetaShift_residue
#print axioms RH.StrongBSD.densityL_leading
#print axioms RH.StrongBSD.leading_ne_zero_of_continues
#print axioms RH.StrongBSD.bsdQuotient_ne_zero
#print axioms RH.StrongBSD.bsdQuotient_factors_ne_zero
#print axioms RH.StrongBSD.omega_ne_zero
#print axioms RH.StrongBSD.regulator_ne_zero
#print axioms RH.StrongBSD.sha_card_ne_zero
#print axioms RH.StrongBSD.sha_eq_quotient
#print axioms RH.StrongBSD.sha_eq_of_continues
#print axioms RH.StrongBSD.continuation_eq_of_lseries
#print axioms RH.StrongBSD.sha_from_lseries
#print axioms RH.StrongBSD.bsdQuotient_eq_of_lseries
#print axioms RH.StrongBSD.log_norm_two_bsd
#print axioms RH.StrongBSD.residual_entropy_of
#print axioms RH.StrongBSD.bf_partition
#print axioms RH.StrongBSD.BFTheory.partition_eq
#print axioms RH.StrongBSD.sha_topological_of
#print axioms RH.StrongBSD.CasselsTate.skew
#print axioms RH.StrongBSD.CasselsTate.le_orth_comm
#print axioms RH.StrongBSD.CasselsTate.card_orth
#print axioms RH.StrongBSD.CasselsTate.exists_lagrangian
#print axioms RH.StrongBSD.CasselsTate.card_eq_sq
#print axioms RH.StrongBSD.CasselsTate.isSquare_card
#print axioms RH.StrongBSD.sha_card_eq_sq
#print axioms RH.StrongBSD.sha_isSquare
#print axioms RH.StrongBSD.analytic_sha_square_of
#print axioms RH.StrongBSD.bf_partition_square
#print axioms RH.StrongBSD.OAIDouble.QModZ.order_generator
#print axioms RH.StrongBSD.OAIDouble.QModZ.torsion_eq
#print axioms RH.StrongBSD.OAIDouble.QModZ.card_torsion
#print axioms RH.StrongBSD.OAIDouble.KilledBy.card
#print axioms RH.StrongBSD.OAIDouble.Double.card_square
#print axioms RH.StrongBSD.OAIDouble.Double.alternating
#print axioms RH.StrongBSD.qToR_injective
#print axioms RH.StrongBSD.sha_double
#print axioms RH.StrongBSD.sector_sizes
#print axioms RH.StrongBSD.analytic_sha_double_of
#print axioms RH.StrongBSD.sha_double_all
#print axioms RH.StrongBSD.sha_isSquare_all
#print axioms RH.StrongBSD.analytic_sha_double_all_of
#print axioms RH.StrongBSD.bf_partition_square_all
