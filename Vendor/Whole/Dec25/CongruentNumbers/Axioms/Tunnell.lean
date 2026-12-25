import Vendor.Whole.Dec25.CongruentNumbers.Tunnell
import Vendor.Whole.Dec25.CongruentNumbers.TunnellClasses
import Vendor.Whole.Dec25.CongruentNumbers.TunnellGenus
import Vendor.Whole.Dec25.CongruentNumbers.TunnellOrders
import Vendor.Whole.Dec25.CongruentNumbers.TernaryEichler

/-! The axioms of Tunnell's criterion and its pieces: congruent ⟺ `L(E_n, 1) = 0`, the torsion of `y² = x³ − n²x`, the counts and
the theta product, Jacobi's triple product for `η(8z)η(16z)`, and the criterion from the vanishing half of Tunnell's formula. -/

#print axioms RH.CongruentNumber.isCongruent_iff_tunnellCondition
#print axioms RH.CongruentNumber.isCongruent_iff_tunnellCondition_of_vanishing
#print axioms RH.CongruentNumber.tunnellVanishing_iff
#print axioms RH.CongruentNumber.TunnellCentralValue.vanishing
#print axioms RH.CongruentNumber.isCongruent_iff_tunnellCondition_of_mod_eight
#print axioms RH.CongruentNumber.isCongruent_iff_curveL_eq_zero
#print axioms RH.CongruentNumber.curveL_eq_zero_of_mod_eight
#print axioms RH.CongruentNumber.curveL_ne_zero_of_prime
#print axioms RH.CongruentNumber.curveL_ne_zero_of_two_mul_prime
#print axioms RH.CongruentNumber.curveL_ne_zero_of_mul_primes
#print axioms RH.CongruentNumber.isCongruent_iff_exists_not_isOfFinAddOrder
#print axioms RH.CongruentNumber.isOfFinAddOrder_iff_two_nsmul_eq_zero
#print axioms RH.CongruentNumber.not_isOfFinAddOrder_some
#print axioms RH.CongruentNumber.card_curveMod
#print axioms RH.CongruentNumber.coeff_theta_product
#print axioms RH.CongruentNumber.two_mul_coeff_tunnellSeries
#print axioms RH.CongruentNumber.coeff_etaPartial_stable
#print axioms RH.CongruentNumber.signedCount_eq
#print axioms RH.CongruentNumber.repCount_eq_ncard
#print axioms RH.CongruentNumber.tunnellCondition_of_mod_eight
#print axioms RH.CongruentNumber.not_tunnellCondition_one
#print axioms RH.CongruentNumber.not_tunnellCondition_two
#print axioms RH.CongruentNumber.not_tunnellCondition_three
#print axioms RH.CongruentNumber.etaThetaIdentity
#print axioms RH.CongruentNumber.two_mul_coeff_tunnellSeries'
#print axioms RH.CongruentNumber.prod_add_mul_pow
#print axioms RH.CongruentNumber.gaussBinom_mul_qPoch
#print axioms RH.CongruentNumber.phi_identity
#print axioms RH.CongruentNumber.psi_identity
#print axioms RH.CongruentNumber.modX_gaussBinom
#print axioms RH.CongruentNumber.modX_euler
#print axioms RH.CongruentNumber.tunnellVanishing_iff_classes
#print axioms RH.CongruentNumber.isCongruent_iff_tunnellCondition_of_prime
#print axioms RH.CongruentNumber.curveL_eq_zero_iff_coeff_of_prime
#print axioms RH.CongruentNumber.not_tunnellCondition_prime
#print axioms RH.CongruentNumber.signedCount_prime_emod
#print axioms RH.CongruentNumber.exists_sq_add_two_sq
#print axioms RH.CongruentNumber.sq_add_two_sq_unique
#print axioms RH.CongruentNumber.two_mul_coeff_tunnellSeries_genus
#print axioms RH.CongruentNumber.repCount_eight_eq_add
#print axioms RH.CongruentNumber.repCount'_eq_ncard
#print axioms RH.CongruentNumber.coeff_tunnellSeries_one
#print axioms RH.CongruentNumber.TunnellCentralValue.genusRatio
#print axioms RH.CongruentNumber.GenusRatioFormula.vanishing
#print axioms RH.CongruentNumber.isCongruent_iff_tunnellCondition_of_genusRatio
#print axioms RH.CongruentNumber.tunnellOrder
#print axioms RH.CongruentNumber.tunnellOrder'
#print axioms RH.CongruentNumber.tunnellOrder_le_base
#print axioms RH.CongruentNumber.tunnellOrder'_le_base
#print axioms RH.CongruentNumber.normSq_tunnellOrder
#print axioms RH.CongruentNumber.normSq_tunnellOrder'
#print axioms RH.CongruentNumber.tunnellOrder_generators
#print axioms RH.CongruentNumber.sum_nbrCount
#print axioms RH.CongruentNumber.card_ternary_plane_zero
#print axioms RH.CongruentNumber.card_ternary_zero
#print axioms RH.CongruentNumber.card_binary_zero
#print axioms RH.CongruentNumber.sum_quadraticChar_sq_add
