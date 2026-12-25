import Vendor.Whole.Dec25.CongruentNumbers.Tunnell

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
