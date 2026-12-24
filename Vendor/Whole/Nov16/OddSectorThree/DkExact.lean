import Vendor.Whole.Nov16.DkExact

/-!
# The diagonal entries of the door's form, exactly

The `k`-th diagonal entry of the door's form in the Fourier basis of period `2L` (`form_two_ge`, `form_three_ge`) has the
archimedean part `c_L + W_k/2`. With the Lévy weight's series `w(y) = 2 Σ_m e^{−a_m y}`, `a_m = 2m + ½` (`levyW_hasSum`), each
term integrates in closed form (`integral_exp_one_sub_cos`), and its leading part is the `m`-th term of the archimedean kernel's
series (`hasSum_termK`). So, with `ω = πk/L`,

    c_L + W_k/2 − k(ω)/2 = Σ_m (−1)^k e^{−a_m L} a_m / (a_m² + ω²)          (`diag_exact`),

a series in `e^{−2L}`: the entry is half the archimedean kernel at the mode's frequency plus a fast boundary correction.
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.DkExact` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.integral_exp_one_sub_cos
#print axioms RH.OddThree.hasSum_levyCos
#print axioms RH.OddThree.hasSum_levyW_Ioi
#print axioms RH.OddThree.diag_exact
