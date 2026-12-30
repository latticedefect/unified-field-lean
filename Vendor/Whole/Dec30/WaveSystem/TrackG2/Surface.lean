import Vendor.Whole.Dec30.WaveSystem.TrackG2.DenseIn
import Vendor.Whole.Dec30.WaveSystem.TrackG1.Orth

/-!
# Wave system, layer L5, Track G2, module 6: the Lax–Phillips system of the surface, with Track G1's `scat_orth`

**Hits used by name.**
* Track G1 (`WaveSystem/TrackG1/`, parallel): `TrackG1.expFun`, **`TrackG1.expL`** (`ExpL.lean`, the same body as `expL` here),
  **`TrackG1.scat_orth`** (`Orth.lean`: `f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫ = 0 → ⟪f, scat g⟫ = 0`, proved there through
  `scat_mem_DmL2`: `scat` maps `L²(−∞, 0] ∩ expLᗮ` into `L²(−∞, 0]`).
* Modules 1–5: `ScatOrth`, `surfaceLP`, `K`, `Z`, `mem_K_iff`, `Z_add`, `norm_Z_le`, `eigen_re_nonpos`, `rh_iff_vertical`,
  `rh_iff_decay`, `closure_span_outData`, `closure_span_inData`, `Dp_ne_bot`, `Dm_ne_bot`.
* `Definitions/Def_RH_Triangle_Scattering.lean`: `LaxPhillips`, `IsEigen`, `ModularSpectrum`.

## Here

* `expL_eq_trackG1`: `TrackG1.expL = expL` (by unfolding); **`scatOrth : ScatOrth`**, G1's theorem in this module's form.
* **`surface : LaxPhillips En`** `= surfaceLP scatOrth`: the Lax–Phillips system of the modular surface's continuous part,
  with no hypothesis. `surface_U`, `surface_Dp`, `surface_Dm`; **`surface_Dp_closure`**, **`surface_Dm_closure`** (the cusp
  data span `D±`), `surface_Dp_ne_bot`, `surface_Dm_ne_bot`, **`surface_mem_K_iff`**; the tree's general facts:
  **`surface_Z_add`**, **`surface_norm_Z_le`**, **`surface_eigen_re_nonpos`**, and, given the Lax–Phillips identification
  `ModularSpectrum` of this system, **`surface_rh_iff_vertical`**, **`surface_rh_iff_decay`**.

## What is not here

`surface.ModularSpectrum` (eigenvalues of `Z` = `s − ½` at the poles of `φ` in `0 < Re s < ½`): the inner-function / model-space
identification of `K` (LPMargin's `Θ`), layer L4. `K ≠ 0` (G1's stretch, resonance vectors in `K`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology

open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat)

/-- Track G1's constraint vector is the one here. -/
theorem expL_eq_trackG1 : TrackG1.expL = expL := rfl

/-- **`ScatOrth` holds**: Track G1's `scat_orth`. -/
theorem scatOrth : ScatOrth := fun _ _ hf hg h0 =>
  TrackG1.scat_orth hf hg (by rw [expL_eq_trackG1]; exact h0)

/-- **The Lax–Phillips system of the modular surface** (continuous part), unconditional. -/
def surface : RH.Paths.Scattering.LaxPhillips En := surfaceLP scatOrth

theorem surface_U : surface.U = wave := rfl

theorem surface_Dp : surface.Dp = Dp := rfl

theorem surface_Dm : surface.Dm = Dm := rfl

/-- **`D₊` of the surface is the closed span of the outgoing cusp data.** -/
theorem surface_Dp_closure : (Submodule.span ℂ outSet).topologicalClosure = surface.Dp := closure_span_outData

/-- **`D₋` of the surface is the closed span of the incoming cusp data of mean zero.** -/
theorem surface_Dm_closure : (Submodule.span ℂ inSet).topologicalClosure = surface.Dm := closure_span_inData

theorem surface_Dp_ne_bot : surface.Dp ≠ ⊥ := Dp_ne_bot

theorem surface_Dm_ne_bot : surface.Dm ≠ ⊥ := Dm_ne_bot

/-- **`K` of the surface**: `outRep x` supported in `(−∞, 0]` and `inRep x ⊥ L²(−∞, 0] ∩ expLᗮ`. -/
theorem surface_mem_K_iff {x : En} :
    x ∈ surface.K ↔ outRep x ∈ DmL2 ∧ inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ :=
  mem_K_iff scatOrth

/-- **The semigroup law** on `K` for the surface. -/
theorem surface_Z_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : En} (hx : x ∈ surface.K) :
    surface.Z (t + s) x = surface.Z t (surface.Z s x) :=
  Z_add scatOrth hs ht hx

theorem surface_norm_Z_le (t : ℝ) (x : En) : ‖surface.Z t x‖ ≤ ‖x‖ := norm_Z_le scatOrth t x

/-- **Every eigenvalue of the surface's semigroup has `Re μ ≤ 0`.** -/
theorem surface_eigen_re_nonpos {μ : ℂ} (hμ : surface.IsEigen μ) : μ.re ≤ 0 := eigen_re_nonpos scatOrth hμ

/-- **Given the Lax–Phillips identification of the surface, RH ⟺ its spectrum lies on `Re μ = −¼`.** -/
theorem surface_rh_iff_vertical (hL : surface.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ μ : ℂ, surface.IsEigen μ → μ.re = -1 / 4 :=
  rh_iff_vertical scatOrth hL

/-- **Given the identification, RH ⟺ every eigenmode of the surface decays like `e^{−t/4}`.** -/
theorem surface_rh_iff_decay (hL : surface.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : En), x ∈ surface.K → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → surface.Z t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖surface.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖ :=
  rh_iff_decay scatOrth hL

end RH.WaveSystem.TrackG2
