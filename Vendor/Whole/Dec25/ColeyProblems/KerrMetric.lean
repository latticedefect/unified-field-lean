import Vendor.Whole.Dec25.ColeyProblems.Families
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.KretschmannChart
import Vendor.Whole.Dec24.GravityLaw.Identities.Riemann
import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw
import Vendor.Whole.Dec25.HoleComplexTime.PenroseMean
import Vendor.Whole.Dec25.RootIILimit.ThermoTortKomar
import Vendor.Whole.Dec25.ColeyProblems.HorizonArea

/-!
# One metric carries its invariant, its Weyl scalar, its mass and its area (Coley's PF1 and P3, on Kerr)

Joins from the searches of the tree of 2026-12-25 (the analysis of general relativity).

* `kretschmann_invariant`: the Kretschmann scalar `R_{lkij}R^{lkij}` is unchanged by every change of coordinates, for every metric,
  with no hypothesis: the hypothesis of `RH.GravityLaw.KerrVacuum.kretschmann_pullback` is the antisymmetry
  `RH.GravityLaw.Identities.riemannLow_antisymm_left`.
* `kerr_kretschmann_weyl`: on Kerr's domain the Kretschmann scalar of the metric `kerrBL M a` is `48 Re(Ψ₂²)`, with
  `Ψ₂ = −M/(r − i a cos θ)³` Newman and Penrose's Weyl scalar (`RH.HoleComplexTime.weyl`, until now a definition beside the metric).
* `penrose_kerr_komar`: for `0 ≤ a < M`, whatever number `c` is the Komar integral of the time translation over the outer horizon
  (`RH.GravityLaw.RootIILimit.HoleEnd.komar_mass`, unique by `IsHorizonCharge.unique`), and with `horizonArea` the integral of the
  root of the determinant of the horizon's induced metric (`RH.GravityLaw.Horizon.area_eq_integral_kerrBL`): `8πc² ≤ A ≤ 16πc²`,
  with `A = 16πc²` exactly when `a = 0`. The Penrose inequality on Kerr with its mass and its area read off the metric.

Triviality check: `kretschmann_invariant` removes a hypothesis by a proved identity; `kerr_kretschmann_weyl` is the expansion
`Re (r + i c)⁶ = r⁶ − 15r⁴c² + 15r²c⁴ − c⁶` once `Ψ₂² = M²(r + ic)⁶/(r² + c²)⁶` is written; `penrose_kerr_komar` composes four theorems.
What it shows: the curvature invariant, the Weyl scalar, the mass and the area of Kerr's hole are now all read from the one metric field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Real Filter Set MeasureTheory

/-! ## PF1: the Kretschmann scalar is an invariant -/

open RH.GravityLaw RH.GravityLaw.Covariance in
/-- **The Kretschmann scalar is an invariant of every metric**, with no hypothesis. -/
theorem kretschmann_invariant {n : ℕ} {φ : Coord n → Coord n} {U V : Set (Coord n)} {g : MetricField n} {p : Coord n}
    (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) (hp : p ∈ U) :
    KerrVacuum.kretschmann (pullback φ g) p = KerrVacuum.kretschmann g (φ p) := by
  refine KerrVacuum.kretschmann_pullback hφ hg hp fun a b => ?_
  ext l k
  have h := Identities.riemannLow_antisymm_left hφ.isOpen_target hg (hφ.mapsTo hp) k l a b
  rw [Identities.riemannLow_eq, Identities.riemannLow_eq] at h
  simpa [Matrix.transpose_apply, KerrVacuum.riemPlane, riemM] using h

/-! ## Kerr's Kretschmann scalar is `48 Re Ψ₂²` -/

theorem weyl_sq_re (M a r θ : ℝ) :
    48 * ((RH.HoleComplexTime.weyl M a r θ) ^ 2).re = 48 * M ^ 2 *
      (r ^ 6 - 15 * r ^ 4 * a ^ 2 * cos θ ^ 2 + 15 * r ^ 2 * a ^ 4 * cos θ ^ 4 - a ^ 6 * cos θ ^ 6) /
        (r ^ 2 + a ^ 2 * cos θ ^ 2) ^ 6 := by
  set c := a * cos θ with hc
  have hS : r ^ 2 + a ^ 2 * cos θ ^ 2 = r ^ 2 + c ^ 2 := by rw [hc]; ring
  have hN : r ^ 6 - 15 * r ^ 4 * a ^ 2 * cos θ ^ 2 + 15 * r ^ 2 * a ^ 4 * cos θ ^ 4 - a ^ 6 * cos θ ^ 6 =
      r ^ 6 - 15 * r ^ 4 * c ^ 2 + 15 * r ^ 2 * c ^ 4 - c ^ 6 := by rw [hc]; ring
  rw [hS, hN]
  by_cases h0 : r ^ 2 + c ^ 2 = 0
  · have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg r, sq_nonneg c]
    simp [RH.HoleComplexTime.weyl, ← hc, hr, hc0]
  · have hz : ((r : ℂ) - Complex.I * (c : ℝ)) * ((r : ℂ) + Complex.I * (c : ℝ)) = ((r ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hz0 : ((r : ℂ) - Complex.I * (c : ℝ)) ≠ 0 := by
      intro h; rw [h, zero_mul] at hz
      exact h0 (by exact_mod_cast hz.symm)
    have e : (RH.HoleComplexTime.weyl M a r θ) ^ 2 =
        ((M : ℂ) ^ 2 * ((r : ℂ) + Complex.I * (c : ℝ)) ^ 6) / (((r ^ 2 + c ^ 2) ^ 6 : ℝ) : ℂ) := by
      unfold RH.HoleComplexTime.weyl
      rw [← hc]
      have hS0 : (((r ^ 2 + c ^ 2) ^ 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 6 h0
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hz0)) hS0]
      push_cast
      have : ((r : ℂ) ^ 2 + (c : ℂ) ^ 2) = ((r : ℂ) - Complex.I * c) * ((r : ℂ) + Complex.I * c) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this]; ring
    rw [e, Complex.div_ofReal_re]
    have hre : (((M : ℂ) ^ 2 * ((r : ℂ) + Complex.I * (c : ℝ)) ^ 6)).re =
        M ^ 2 * (r ^ 6 - 15 * r ^ 4 * c ^ 2 + 15 * r ^ 2 * c ^ 4 - c ^ 6) := by
      have : ((r : ℂ) + Complex.I * (c : ℝ)) = ⟨r, c⟩ := by apply Complex.ext <;> simp
      rw [this]
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]; ring

open RH.GravityLaw in
/-- **Kerr's Kretschmann scalar is `48 Re Ψ₂²`**: the invariant of the metric `kerrBL M a` and Newman and Penrose's Weyl scalar
`Ψ₂ = −M/(r − i a cos θ)³` are one object. -/
theorem kerr_kretschmann_weyl (M a : ℝ) {p : Coord 4} (hp : p ∈ Horizon.kerrDomain M a) :
    KerrVacuum.kretschmann (Horizon.kerrBL M a) p = 48 * ((RH.HoleComplexTime.weyl M a (p 1) (p 2)) ^ 2).re := by
  rw [KerrVacuum.kretschmann_kerrBL M a hp, weyl_sq_re]

/-! ## P3 on Kerr with the Komar mass and the integrated area -/

open RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.GravityLaw.RootIILimit in
/-- **The Penrose inequality on Kerr, mass and area read off the metric**: the Komar integral `c` over the outer horizon and the
integral `A` of the horizon's induced area element satisfy `8πc² ≤ A ≤ 16πc²`, with `A = 16πc²` exactly when `a = 0`. -/
theorem penrose_kerr_komar {M a k c : ℝ} (ha : 0 ≤ a) (h : a < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (σ δ t : ℝ)
    (hc : IsHorizonCharge k (fun q => 1 / (8 * π) * (2 * π * komarDensity (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k))
      ![0, 0, 0, 1] ![q 0, q 1, σ, δ])) c) :
    8 * π * c ^ 2 ≤ horizonArea M a t ∧ horizonArea M a t ≤ 16 * π * c ^ 2 ∧
      (horizonArea M a t = 16 * π * c ^ 2 ↔ a = 0) := by
  have hM : 0 < M := ha.trans_lt h
  have hcM : c = M := IsHorizonCharge.unique hk hc ((HoleEnd.outer hM hk hkM).komar_mass σ δ)
  have hA : horizonArea M a t = RH.FabricEntropy.area M a := horizonArea_eq ha h.le hM t
  rw [hA, hcM]
  exact ⟨(penrose_kerr ha h.le hM).1, (penrose_kerr ha h.le hM).2, penrose_kerr_eq_iff ha h.le hM⟩

end RH.ColeyProblems
