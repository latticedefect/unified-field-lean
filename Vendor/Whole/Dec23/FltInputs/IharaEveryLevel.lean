import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Nov01.Ruelle.Ising167

namespace RH.FltInputs

/-- Ihara's Riemann hypothesis for the supersingular 2-isogeny graph at every odd prime level. For an odd prime `p`, a
valuation ring `A` of `ℚ̄` over `p`, and an eigenvector `v ≠ 0`, of weighted sum zero for the place widths, of the transposed
supersingular Hecke matrix `B(2)` of level 1 mod `p` with eigenvalue `λ`: every root `u` of the Ihara factor `2u² − λu + 1`
has `|u|² = 1/2`. It is `RH.ConnectRuelle.ihara_rh_of_leeYang_site` (a root of `2u² − λu + 1` with `λ² ≤ 8` lies on
`|u|² = 1/2`, through the Lee–Yang site) applied to the bound `(λ/√2)² ≤ 4` of `RH.FltInputs.Levels.flt_site_sq_le_four`,
which holds with no FLT hypothesis, by `RH.ConnectRuelle.ramanujan_iff_site_vendored`. On the proof path: the Ruelle route's
Ihara circle theorem, which the record had at level 167 only (`RH.ConnectRuelle.brandt167_ihara_rh_via_site`), at every odd
prime level. -/
theorem ihara_rh_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2
      (modularCurve_heckeAlphaCIntegral_unconditional _ 1 2) (modularCurve_heckeBetaCIntegral_unconditional _ 1 2) b a : ℝ) *
        v b = lam * v a)
    (hperp : ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    (u : ℂ) (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 :=
  RH.ConnectRuelle.ihara_rh_of_leeYang_site lam
    ((RH.ConnectRuelle.ramanujan_iff_site_vendored lam).2
      (Levels.flt_site_sq_le_four p hp hp2 A hA v lam hv hperp hne)) u hu

end RH.FltInputs
