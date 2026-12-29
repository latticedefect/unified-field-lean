import Vendor.Whole.Dec29.JacobiThroat.JacobiThroat
import Vendor.Nov02.BKPlancherel

/-!
# The Jacobi tower converges to the transform of the Meixner–Pollaczek weight

Tom, 2026-12-29: "Close jacobi_throat". `JacobiThroat.jacobi_throat_closed` with the tree's spectral side of the throat,
`RH.BerryKeating.Plancherel.throat_spectral_gamma_vendored`: `1/√cosh x = (√2/(4π√π)) ∫ ‖Γ(¼ + it/2)‖² cos(xt) dt`.

* **`jacobi_throat_gamma`**: `⟨e₀, e^{iuJ_N} e₀⟩ → (√2/(4π√π)) ∫ ‖Γ(¼ + it/2)‖² cos(ut) dt`. The ground coefficient of the
  Jacobi tower built from `b_n = √(n(n − ½))` alone tends to the cosine transform of the weight `(2π)^{−3/2}|Γ(¼ + it/2)|²`
  whose Jacobi matrix the tower is: the limit the bridge file called Gauss quadrature of the throat measure.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JacobiThroat

open scoped InnerProductSpace
open Filter Topology

/-- **The Jacobi tower's ground coefficient tends to the transform of `|Γ(¼ + it/2)|²`.** -/
theorem jacobi_throat_gamma (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 (((√2 / (4 * Real.pi * √Real.pi)) *
        ∫ t : ℝ, ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 * Real.cos (u * t) : ℝ) : ℂ)) := by
  rw [← RH.BerryKeating.Plancherel.throat_spectral_gamma_vendored]
  exact jacobi_throat_closed u

end RH.JacobiThroat

#print axioms RH.JacobiThroat.jacobi_throat_gamma
