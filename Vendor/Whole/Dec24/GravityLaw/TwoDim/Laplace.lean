import Vendor.Whole.Dec24.GravityLaw.TwoDim.HalfPlane
import Definitions.Def_RH_Triangle_Scattering

/-!
# The billiard's operator is the wave operator of the half-plane metric

* `waveOp_halfPlane`, `waveOp_halfPlane_one`: `□Φ = κ y²(∂_x²Φ + ∂_y²Φ)`; at `κ = 1` it is `y²(∂_x² + ∂_y²)`.
* `waveOpC_halfPlane_eq_neg_hypLap`: on complex functions it is `−RH.Paths.Scattering.hypLap`.
* `waveOp_re_eq_neg_hypLap`, `waveOp_im_eq_neg_hypLap`: the same on real and imaginary parts.

On the proof path: a statement of the tree on `hypLap` (Eisenstein series, the waves on Hartnoll–Yang's table) is one on the
wave operator `RH.GravityLaw.waveOp` of a metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology Complex
open RH.Paths.Scattering (hypLap)

/-- **`□ = κ y²(∂_x² + ∂_y²)`** for the metric `(dx² + dy²)/(κ y²)`, off the boundary. -/
theorem waveOp_halfPlane {κ : ℝ} (hκ : κ ≠ 0) {p : Coord 2} (hp : p 1 ≠ 0) (Φ : Coord 2 → ℝ) :
    waveOp (halfPlane κ) Φ p =
      κ * p 1 ^ 2 * (coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  rw [halfPlane, waveOp_conformal (onCoord_factor_ne hκ hp), onCoord_factor, one_div, inv_inv]

/-- **The wave operator of `(dx² + dy²)/y²` is `y²(∂_x² + ∂_y²)`.** -/
theorem waveOp_halfPlane_one {p : Coord 2} (hp : p ∈ upperHalf) (Φ : Coord 2 → ℝ) :
    waveOp (halfPlane 1) Φ p =
      p 1 ^ 2 * (coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  rw [waveOp_halfPlane one_ne_zero (ne_of_gt hp), one_mul]

theorem waveOpC_halfPlane_one {p : Coord 2} (hp : p ∈ upperHalf) (Φ : Coord 2 → ℂ) :
    waveOpC (halfPlane 1) Φ p =
      (p 1 : ℂ) ^ 2 * (coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  have h : p 1 ≠ 0 := ne_of_gt hp
  rw [halfPlane, waveOpC_conformal (onCoord_factor_ne one_ne_zero h), onCoord_factor]
  push_cast
  rw [one_mul, one_div, inv_inv]

/-- The point `x + iy` of coordinates `(x, y)`. -/
def cpt (p : Coord 2) : ℂ := p 0 + p 1 * I

theorem contDiff_cpt : ContDiff ℝ 2 cpt := by
  have h : ∀ i : Fin 2, ContDiff ℝ 2 fun p : Coord 2 => ((p i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  exact (h 0).add ((h 1).mul contDiff_const)

/-- **The wave operator of `(dx² + dy²)/y²` is minus the tree's hyperbolic Laplacian.** -/
theorem waveOpC_halfPlane_eq_neg_hypLap {F : ℂ → ℂ} {p : Coord 2} (hp : p ∈ upperHalf)
    (hF : ContDiffAt ℝ 2 F (cpt p)) :
    waveOpC (halfPlane 1) (fun q => F (cpt q)) p = -hypLap F (cpt p) := by
  have hs : ContDiffAt ℝ 2 (fun q => F (cpt q)) ![p 0, p 1] := by
    rw [eta2]; exact hF.comp p contDiff_cpt.contDiffAt
  have e0 := coordPartial00_eq_deriv (p 0) (p 1) hs
  have e1 := coordPartial11_eq_deriv (p 0) (p 1) hs
  rw [eta2] at e0 e1
  have hre : (cpt p).re = p 0 := by simp [cpt]
  have him : (cpt p).im = p 1 := by simp [cpt]
  rw [waveOpC_halfPlane_one hp, e0, e1, hypLap, hre, him, neg_mul, neg_neg]
  rfl

theorem coordPartial_clm (L : ℂ →L[ℝ] ℝ) {f : Coord 2 → ℂ} {p : Coord 2} (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    coordPartial i (fun q => L (f q)) p = L (coordPartial i f p) :=
  congrArg (fun M : Coord 2 →L[ℝ] ℝ => M (Pi.single i 1)) (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

theorem coordPartial_coordPartial_clm (L : ℂ →L[ℝ] ℝ) {f : Coord 2 → ℂ} {p : Coord 2} (hf : ContDiffAt ℝ 2 f p)
    (i : Fin 2) :
    coordPartial i (coordPartial i fun q => L (f q)) p = L (coordPartial i (coordPartial i f) p) := by
  rw [coordPartial_congr ((eventually_differentiableAt hf).mono fun q hq => coordPartial_clm L hq i) i]
  exact coordPartial_clm L ((contDiffAt_coordPartial hf i).differentiableAt (by norm_num)) i

theorem waveOp_clm (L : ℂ →L[ℝ] ℝ) {F : ℂ → ℂ} {p : Coord 2} (hp : p ∈ upperHalf) (hF : ContDiffAt ℝ 2 F (cpt p)) :
    waveOp (halfPlane 1) (fun q => L (F (cpt q))) p = L (-hypLap F (cpt p)) := by
  have hs : ContDiffAt ℝ 2 (fun q => F (cpt q)) p := hF.comp p contDiff_cpt.contDiffAt
  rw [← waveOpC_halfPlane_eq_neg_hypLap hp hF, waveOp_halfPlane_one hp, waveOpC_halfPlane_one hp,
    coordPartial_coordPartial_clm L hs, coordPartial_coordPartial_clm L hs, ← map_add, ← Complex.ofReal_pow,
    ← Complex.real_smul, map_smul, smul_eq_mul]

/-- **On real parts**: `□(Re F) = −Re(ΔF)`, `Δ` the tree's hyperbolic Laplacian. -/
theorem waveOp_re_eq_neg_hypLap {F : ℂ → ℂ} {p : Coord 2} (hp : p ∈ upperHalf) (hF : ContDiffAt ℝ 2 F (cpt p)) :
    waveOp (halfPlane 1) (fun q => (F (cpt q)).re) p = -(hypLap F (cpt p)).re := by
  have := waveOp_clm Complex.reCLM hp hF
  simpa using this

/-- **On imaginary parts**: `□(Im F) = −Im(ΔF)`. -/
theorem waveOp_im_eq_neg_hypLap {F : ℂ → ℂ} {p : Coord 2} (hp : p ∈ upperHalf) (hF : ContDiffAt ℝ 2 F (cpt p)) :
    waveOp (halfPlane 1) (fun q => (F (cpt q)).im) p = -(hypLap F (cpt p)).im := by
  have := waveOp_clm Complex.imCLM hp hF
  simpa using this

end RH.GravityLaw.TwoDim
