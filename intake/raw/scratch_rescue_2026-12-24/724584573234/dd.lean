import Vendor.Whole.Dec23.QueensKerr.MyersPerryErgo
import Vendor.Whole.Dec22.HartnollAdelic.ThermoHalf
open Real RH.QueensKerr RH.KerrComplexTime Filter Topology
/-- extremal spin of k+1 planes = the rung D = 2k+2: a² = (D−1) R², and the rung's inner horizon has the same ratio -/
theorem inner_ratio {k : ℕ} (hk : 1 ≤ k) :
    (√(((2 * k + 2 : ℕ) : ℝ) - 1) / 2) ^ 2 = (2 * k + 1) * rm (((2 * k + 2 : ℕ) : ℝ) / 4) (√(((2 * k + 2 : ℕ) : ℝ) - 1) / 2) ^ 2 := by
  have h2 : (2 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
    have : 2 < 2 * k + 2 := by omega
    exact_mod_cast this
  rw [(foldKerr_horizons h2).2, div_pow, Real.sq_sqrt (by linarith)]
  push_cast; ring
/-- the polar curvature of the extremal ergosurface in D = 2k+2: −(D−1)/(D R²) -/
theorem pole_D {k : ℕ} {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    Tendsto (gaussK (mpErgoE k R a) (mpErgoG k R a)) (𝓝[>] 0)
      (𝓝 (-((((2 * k + 2 : ℕ) : ℝ) - 1) / ((2 * k + 2 : ℕ) : ℝ) / R ^ 2))) := by
  have h := tendsto_gaussK_mpErgo_extremal hR ha hext
  rw [hext] at h
  convert h using 2
  push_cast
  have : (0:ℝ) < 2 * k + 1 := by positivity
  field_simp
  ring
/-- planes: spacetime dimension d = 2k+4 = D+2 has k+1 = D/2 planes -/
theorem planes (k : ℕ) : RH.GluedGenus.rotationPlanes (2 * k + 4) = k + 1 := by unfold RH.GluedGenus.rotationPlanes; omega
#print axioms inner_ratio
#print axioms pole_D
