import Vendor.Whole.Nov16.DiagLemmas

/-!
# The diagonal entries of the door's form at level 3: the pieces

`dEntry k = c_L + W_k/2 + p_k − (log 2/√2) cos(πk log 2/L)` at `L = log 3` is the `k`-th diagonal entry of the door's form
(`form_three_ge`). By `diag_exact` it is `k(ω)/2 + V_k + p_k − S cos θ_k`, `ω = πk/L`, `V_k = Σ_m (−1)^k e^{−a_m L} a_m/(a_m² + ω²)`,
`e^{−a_m L} = 9^{−m}/√3` (`exp_aE_log3`), `p_k = (4/√3)(−1)^k/(1 + 4ω²)` (`poleCos_three`). Lower bounds of each piece from
rational enclosures of `ω²`, `1/√3`, `S` and the cosine: `series_ge_even`, `series_ge_odd`, `pole_ge_even`, `pole_ge_odd`,
`cos_mode_le`.
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.DiagLemmas` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.series_ge_even
#print axioms RH.OddThree.series_ge_odd
#print axioms RH.OddThree.pole_ge_even'
#print axioms RH.OddThree.pole_ge_odd'
#print axioms RH.OddThree.cos_mode_le
