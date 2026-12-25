import Vendor.Whole.Dec25.CongruentNumbers.SevenModEight
import Vendor.Whole.Dec25.CongruentNumbers.FiveModEight
import Vendor.Whole.Dec25.CongruentNumbers.SixModEight
import Vendor.Whole.Dec25.CongruentNumbers.Genocchi

/-! The axioms of the theorems of `RH.CongruentNumber`: every squarefree `n ≡ 5`, `6` or `7 mod 8` is congruent, and the pieces it
is built from (Fermat for `x⁴ − y⁴ = z²` and `x⁴ + y⁴ = z²`, `1, 2, 3, 10` not congruent, the `2`-adic minimality of
`y² = x³ − 4d²x`, the twist of a cusp form and its Fricke sign, the local factors of `y² = x³ − d²x`). -/

#print axioms RH.CongruentNumber.isCongruent_of_mod_eight
#print axioms RH.CongruentNumber.isCongruent_of_mod_eight_eq_seven
#print axioms RH.CongruentNumber.isCongruent_of_mod_eight_eq_five
#print axioms RH.CongruentNumber.isCongruent_of_mod_eight_eq_six
#print axioms RH.CongruentNumber.not_isCongruent_prime
#print axioms RH.CongruentNumber.not_isCongruent_two_mul_prime
#print axioms RH.CongruentNumber.not_isCongruent_mul_primes
#print axioms RH.CongruentNumber.not_isCongruent_two
#print axioms RH.CongruentNumber.not_isCongruent_ten
#print axioms RH.CongruentNumber.finrank_cn_two
#print axioms RH.CongruentNumber.finrank_cn_ten
#print axioms RH.CongruentNumber.economical_cn_two
#print axioms RH.CongruentNumber.localPolynomial_cn2_bad
#print axioms RH.CongruentNumber.twistAtlas_poly2
#print axioms RH.CongruentNumber.twist_completion2
#print axioms RH.CongruentNumber.not_isCongruent_three
#print axioms RH.CongruentNumber.twist_completion
#print axioms RH.CongruentNumber.fermat_minus
#print axioms RH.CongruentNumber.not_isCongruent_one
#print axioms RH.CongruentNumber.finrank_cn_one
#print axioms RH.CongruentNumber.isCongruent_of_not_isOfFinAddOrder
#print axioms RH.CongruentNumber.twistF_fricke
#print axioms RH.CongruentNumber.score_twistF
#print axioms RH.CongruentNumber.isCompletion_twist
#print axioms RH.CongruentNumber.jacobiChar_isPrimitive
#print axioms RH.CongruentNumber.gaussSum_ne_zero_of_isPrimitive
#print axioms RH.CongruentNumber.trace_twist
#print axioms RH.CongruentNumber.localPolynomial_cn_good
#print axioms RH.CongruentNumber.localPolynomial_cn_bad
#print axioms RH.CongruentNumber.twistAtlas_poly
#print axioms RH.CongruentNumber.coeff_twist
