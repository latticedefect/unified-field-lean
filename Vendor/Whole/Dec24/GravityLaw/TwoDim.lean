import Vendor.Whole.Dec24.GravityLaw.TwoDim.Area
import Vendor.Whole.Dec24.GravityLaw.TwoDim.BilliardWave

/-!
# Dimension 2 and the half-plane

The files of `TwoDim/`: `Ricci` (`R_{kj} = K g_{kj}`), `Conformal` (Liouville's formula, the wave operator of
`λ(dx² + dy²)`), `HalfPlane` (`Ric = −κ g`, the Gowdy target), `Geodesic`, `Laplace`, `BilliardWave`, `Area`.

`billiard_space` puts the statements on the one metric `(dx² + dy²)/y²` together.

On the proof path: the billiard's space, free motion, volume, operator and waves all belong to one Einstein metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open LadderGap MeasureTheory
open RH.BilliardBound (HeckeWave tile)

/-- **The billiard's space is one metric.** For `g = (dx² + dy²)/y²` on `{y > 0}`: `Ric = −g`; its twice differentiable
geodesics are the vertical lines and the half-circles centred on the boundary; the tile has area `π/6`; and infinitely many
odd Hecke waves, pairwise orthogonal on the tile, solve `□ψ = −(¼ + (Im s)²)ψ`. -/
theorem billiard_space :
    IsEinstein (halfPlane 1) (-1) upperHalf ∧
    (∀ γ : ℝ → Coord 2, ((∀ t, γ t ∈ upperHalf) ∧ (∀ k, Differentiable ℝ fun t => γ t k) ∧
        (∀ k, Differentiable ℝ (deriv fun t => γ t k)) ∧ IsGeodesic (halfPlane 1) γ) ↔
      (∃ x a b, ∀ t, γ t = toCoord (verticalPoint x (a * t + b))) ∨
        ∃ (c r : ℝ) (hr : 0 < r) (a b : ℝ), a ≠ 0 ∧ ∀ t, γ t = toCoord (circlePoint c r hr (a * t + b))) ∧
    metricArea (halfPlane 1) (toCoord '' tile) = ENNReal.ofReal (Real.pi / 6) ∧
    ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
      (∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0) ∧
      ∀ j, ∀ p ∈ upperHalf, waveOpC (halfPlane 1) (fun q => ψ j (cpt q)) p =
        -((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ) * ψ j (cpt p) :=
  ⟨isEinstein_halfPlane one_pos, isGeodesic_iff one_ne_zero, metricArea_tile, exists_waves_of_metric⟩

end RH.GravityLaw.TwoDim
