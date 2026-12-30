import Vendor.Whole.Dec30.WaveSystem.Profile
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Symmetry
import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Laplacian

/-!
# Layer 2c, Track E2: `Δ` is local, and `Δ h(Im z) = (P.lap).h(Im z)`

**Tree hits used by name** (the found table is in `TrackE2/Transform.lean`).
* `RH.Paths.Scattering.hypLap` (`Definitions/Def_RH_Triangle_Scattering.lean`): `Δ F = −y²(∂ₓ² + ∂ᵧ²) F` along real lines.
* `RH.GravityLaw.ManyPoints.lap1`, `C2`, `hypLap_congr` (`Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean`): `Δ` of a
  function on `ℍ`, the class `C²`, and the congruence for functions equal on all of the upper half plane.
* `RH.BilliardBound.upper`, `isOpen_upper` (`Vendor/Whole/Dec21/BilliardBound/Table.lean`).
* `RH.WaveSystem.Profile`, `Profile.h`, `Profile.lap` (`WaveSystem/Profile.lean`).
* `hypLap_constantTerm_vendored` (`Vendor/Nov01/Scattering.lean`) is the pattern for `lap1_h`: functions of `y` alone.
* Mathlib: `Filter.EventuallyEq.deriv`, `IsOpenEmbedding.map_nhds_eq`, `UpperHalfPlane.isOpenEmbedding_coe`,
  `ContDiffAt.congr_of_eventuallyEq`, `Real.contDiffOn_log`, `Real.hasDerivAt_log`, `hasDerivAt_inv`.

**Here.**
* **`hypLap_congr_nhds`**, **`lap1_congr_nhds`**: `Δ F (z)` depends only on `F` near `z` (the tree's `hypLap_congr` asks for
  equality on all of the half plane).
* `eventuallyEq_comp_ofComplex`, **`C2_of_locally`**: a function on `ℍ` that near every point agrees with a `C²` function is
  `C²`.
* **`C2_h`**, **`lap1_h`**: `z ↦ h(Im z)` is `C²` and `Δ h(Im z) = −y² d²/dy² k(log y) = (k′ − k″)(log y) = (P.lap).h(Im z)`.
* `lap_window`: `P.lap` vanishes wherever `P` vanishes on a neighbourhood, so a window of `P` is a window of `P.lap`.

**What is not here.** The pseudo-Eisenstein series (`Lattice.lean`) and its Laplacian (`Smooth.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE2

open Complex Filter Set
open UpperHalfPlane hiding I
open RH.GravityLaw.ManyPoints (lap1 C2)
open RH.Paths.Scattering (hypLap)
open RH.BilliardBound (upper isOpen_upper)
open scoped Topology

/-! ## 1. Locality of the Laplacian -/

/-- **`Δ F (z)` depends only on `F` near `z`.** -/
theorem hypLap_congr_nhds {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) : hypLap F z = hypLap G z := by
  have hx : (fun x' : ℝ => F (x' + z.im * I)) =ᶠ[𝓝 z.re] fun x' : ℝ => G (x' + z.im * I) := by
    have hc : Tendsto (fun x' : ℝ => (x' : ℂ) + z.im * I) (𝓝 z.re) (𝓝 z) := by
      have h2 := (by fun_prop : Continuous fun x' : ℝ => (x' : ℂ) + z.im * I).tendsto z.re
      rwa [Complex.re_add_im] at h2
    exact hc.eventually h
  have hy : (fun y' : ℝ => F (z.re + y' * I)) =ᶠ[𝓝 z.im] fun y' : ℝ => G (z.re + y' * I) := by
    have hc : Tendsto (fun y' : ℝ => (z.re : ℂ) + y' * I) (𝓝 z.im) (𝓝 z) := by
      have h2 := (by fun_prop : Continuous fun y' : ℝ => (z.re : ℂ) + y' * I).tendsto z.im
      rwa [Complex.re_add_im] at h2
    exact hc.eventually h
  unfold hypLap
  rw [hx.deriv.deriv_eq, hy.deriv.deriv_eq]

/-- A function on `ℍ` near `z`, pulled back to `ℂ` by `ofComplex`, near `z`. -/
theorem eventuallyEq_comp_ofComplex {φ ψ : ℍ → ℂ} {z : ℍ} (h : φ =ᶠ[𝓝 z] ψ) :
    (fun w : ℂ => φ (ofComplex w)) =ᶠ[𝓝 (z : ℂ)] fun w : ℂ => ψ (ofComplex w) := by
  rw [← isOpenEmbedding_coe.map_nhds_eq z, Filter.EventuallyEq, Filter.eventually_map]
  filter_upwards [h] with v hv
  simp only [ofComplex_apply, hv]

/-- **`Δ φ (z)` depends only on `φ` near `z`**, for functions on `ℍ`. -/
theorem lap1_congr_nhds {φ ψ : ℍ → ℂ} {z : ℍ} (h : φ =ᶠ[𝓝 z] ψ) : lap1 φ z = lap1 ψ z :=
  hypLap_congr_nhds (eventuallyEq_comp_ofComplex h)

/-- **`C²` is local**: a function on `ℍ` that agrees near every point with a `C²` function is `C²`. -/
theorem C2_of_locally {φ : ℍ → ℂ} (h : ∀ z : ℍ, ∃ ψ : ℍ → ℂ, C2 ψ ∧ φ =ᶠ[𝓝 z] ψ) : C2 φ := by
  intro w hw
  obtain ⟨ψ, hψ, he⟩ := h ⟨w, hw⟩
  have hev := eventuallyEq_comp_ofComplex he
  have hat : ContDiffAt ℝ 2 (fun w : ℂ => ψ (ofComplex w)) w := hψ.contDiffAt (isOpen_upper.mem_nhds hw)
  exact (hat.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ## 2. Functions of the height -/

theorem two_le_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top

/-- **`z ↦ h(Im z)` is `C²`.** -/
theorem C2_h (P : Profile) : C2 fun w : ℍ => P.h w.im := by
  have hk : ContDiff ℝ 2 P.k := P.smooth.of_le two_le_top
  have hlog : ContDiffOn ℝ 2 (fun w : ℂ => Real.log (Complex.imCLM w)) upper :=
    Real.contDiffOn_log.comp Complex.imCLM.contDiff.contDiffOn fun w hw => by
      simp only [Complex.imCLM_apply, mem_compl_iff, mem_singleton_iff]
      exact ne_of_gt hw
  refine (hk.comp_contDiffOn hlog).congr fun w hw => ?_
  simp only [Function.comp_apply, Complex.imCLM_apply, Profile.h, ofComplex_apply_of_im_pos hw]
  rfl

/-- **The Laplacian of a function of the height**: `Δ h(Im z) = (P.lap).h(Im z)`, i.e.
`−y² d²/dy² k(log y) = (k′ − k″)(log y)`. -/
theorem lap1_h (P : Profile) (z : ℍ) : lap1 (fun w => P.h w.im) z = P.lap.h z.im := by
  have hy : 0 < (z : ℂ).im := z.im_pos
  have e : EqOn (fun w : ℂ => P.h (ofComplex w).im) (fun w : ℂ => P.k (Real.log w.im)) upper := fun w hw => by
    simp only [Profile.h, ofComplex_apply_of_im_pos hw]
    rfl
  rw [lap1, RH.GravityLaw.ManyPoints.hypLap_congr e z]
  obtain ⟨hd1, hk1⟩ := contDiff_infty_iff_deriv.mp P.smooth
  obtain ⟨hd2, -⟩ := contDiff_infty_iff_deriv.mp hk1
  have d1 : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y' : ℝ => P.k (Real.log y')) (y⁻¹ • deriv P.k (Real.log y)) y := fun y hy' =>
    (hd1 (Real.log y)).hasDerivAt.scomp y (Real.hasDerivAt_log hy'.ne')
  have d1' : deriv (fun y' : ℝ => P.k (Real.log y')) =ᶠ[𝓝 (z : ℂ).im]
      fun y => y⁻¹ • deriv P.k (Real.log y) := by
    filter_upwards [lt_mem_nhds hy] with y hy' using (d1 y hy').deriv
  have d2 : HasDerivAt (fun y : ℝ => y⁻¹ • deriv P.k (Real.log y))
      ((z : ℂ).im⁻¹ • ((z : ℂ).im⁻¹ • deriv (deriv P.k) (Real.log (z : ℂ).im)) +
        (-((z : ℂ).im ^ 2)⁻¹) • deriv P.k (Real.log (z : ℂ).im)) (z : ℂ).im := by
    have hf : HasDerivAt (fun y => deriv P.k (Real.log y))
        ((z : ℂ).im⁻¹ • deriv (deriv P.k) (Real.log (z : ℂ).im)) (z : ℂ).im :=
      (hd2 (Real.log (z : ℂ).im)).hasDerivAt.scomp (z : ℂ).im (Real.hasDerivAt_log hy.ne')
    exact (hasDerivAt_inv hy.ne').smul hf
  have hx : (fun x : ℝ => deriv (fun x' : ℝ => P.k (Real.log ((x' : ℂ) + ((z : ℂ).im : ℂ) * I).im)) x) =
      fun _ => 0 := by
    funext x
    simp
  have hyf : (fun y' : ℝ => P.k (Real.log (((z : ℂ).re : ℂ) + (y' : ℂ) * I).im)) =
      fun y' : ℝ => P.k (Real.log y') := by
    funext y'
    simp
  unfold hypLap
  rw [hx, hyf, d1'.deriv_eq, d2.deriv, deriv_const]
  simp only [Profile.lap, Profile.h, Pi.sub_apply, Complex.real_smul, UpperHalfPlane.coe_im]
  have hy0 : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

/-! ## 3. A window of `P` is a window of `P.lap` -/

/-- If `k = 0` for `|u| > R`, then `k′ − k″ = 0` there too. -/
theorem lap_window (P : Profile) {R : ℝ} (hR : ∀ u : ℝ, R < |u| → P.k u = 0) :
    ∀ u : ℝ, R < |u| → P.lap.k u = 0 := by
  have hopen : IsOpen {u : ℝ | R < |u|} := isOpen_lt continuous_const continuous_abs
  have h0 : ∀ u : ℝ, R < |u| → P.k =ᶠ[𝓝 u] fun _ => (0 : ℂ) := fun u hu => by
    filter_upwards [hopen.mem_nhds hu] with v hv using hR v hv
  have h1 : ∀ u : ℝ, R < |u| → deriv P.k u = 0 := fun u hu => by
    rw [(h0 u hu).deriv_eq, deriv_const]
  have h1' : ∀ u : ℝ, R < |u| → deriv P.k =ᶠ[𝓝 u] fun _ => (0 : ℂ) := fun u hu => by
    filter_upwards [hopen.mem_nhds hu] with v hv using h1 v hv
  intro u hu
  show deriv P.k u - deriv (deriv P.k) u = 0
  rw [h1 u hu, (h1' u hu).deriv_eq, deriv_const, sub_zero]

end RH.WaveSystem.TrackE2
