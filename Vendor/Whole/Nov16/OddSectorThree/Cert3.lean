import Vendor.Whole.Nov16.Cert3

/-!
# The low modes of the odd sector at level 3: a Bessel certificate

For an odd vector `u`, `h = hOdd (log 3) u` and `a_k = ∫₀ᴸ h ψ_k`: `Σ_{k=1}^{8} m_k a_k² ≤ L λ u·u` (`low_modes3`), with
`λ = lam3` and weights `m_k = m3 (k−1)` of both signs. The proof: Bessel's inequality `∫ h² ≥ 2 c·a − cᵀΓc` for any `c`
(`bessel_ge`) at `c = C a/L`, `Γ = L(½I + B/π)` (`gram`), and the certificate `λ(2C − C(½I + tB)C) − diag(m) ⪰ 0` for
`t ∈ [1/π⁺, 1/π⁻]` (`cert3_quad`: affine in `t`, an exact `LDLᵀ` at both ends). On the path: the level-2 bound `cs_bound` needs
positive weights; at level 3 the weights of the modes 5, 7, 8 are negative and the margin needs them.
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.Cert3` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.bessel_ge
#print axioms RH.OddThree.cert3_quad
#print axioms RH.OddThree.low_modes3
