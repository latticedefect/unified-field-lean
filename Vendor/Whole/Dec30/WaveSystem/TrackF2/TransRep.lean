import Vendor.Whole.Dec30.WaveSystem.TrackF2.Energy

/-!
# Wave system, layer L3, Track F2, module 5: the translation representation, incoming and outgoing

**Tree hits used by name** (found-table in module 1).
* Track B: `L2R`, **`transl`**. Track E1: `FT`, `uL` (`uL s = φ(½ − is)`, continuous), `continuous_uL`, `norm_uL`,
  `uL_mul_uL_neg` (`uL s · uL(−s) = 1`), `uL_neg_eq` (`uL(−s) = φ(½ + is)` for `s ≠ 0`).
* Modules 1–4: `mulU`, `coeFn_mulU`, `mulU_mul`, `modL2`, `coeFn_modL2`, **`fourier_modL2`**, `dil`, **`dil_modL2`**, `En`,
  **`gluE`**, **`wave`**, **`gluE_wave`**.

**Here.**
* `Rf = FT ∘ dil 2π : L²(ℝ) ≃ₗᵢ L²(ℝ)`, i.e. `(Rf G)(u) = (2π)^{−½} ∫ G(t) e^{−iut} dt`; **`Rf_modL2`**:
  `Rf (e^{iτ·} G) = (Rf G)(· − τ)`: the `2π` of Mathlib's normalisation is absorbed by the dilation, the shift is exactly `τ`.
* **`transRep = Rf ∘ gluE : En ≃ₗᵢ L²(ℝ)`** and **`transRep_wave`**: `transRep (wave τ x) = transl τ (transRep x)`: the free
  wave group on the spectral energy space is unitarily equivalent to the translation group of `L²(ℝ)`.
* The scattering multipliers: `mIn s = 1` (`s > 0`), `−φ(½ − is)` (`s ≤ 0`); `mOut = φ(½ + is) · mIn`, which is `φ(½ + is)`
  on `s > 0` and `−1` on `s ≤ 0` (`mOut_pos`, `mOut_nonpos`); both unimodular.
* **`inRep`, `outRep : En ≃ₗᵢ L²(ℝ)`** (`Rf ∘ (multiplication by mIn / mOut) ∘ gluE`), each a translation representation
  (**`inRep_wave`**, **`outRep_wave`**).
* **`scat = Rf ∘ φ(½ + i·) ∘ Rf⁻¹`** and **`outRep_eq_scat`**: `outRep = scat ∘ inRep`; **`scat_transl`**: `scat` commutes
  with every translation. The scattering operator of the plan's L5, `𝓕⁻¹ φ(½ + i·) 𝓕`, is here as an operator identity
  between the two translation representations.

Module 7 shows which representation earns which name: cusp data moving up the cusp (`v(r, τ) = κ(r − τ)`) has `outRep`
equal to `−i κ_{P₁}` with no phase (and so supported where the profile is), and that is the role of the factor `φ(½ + is)` on
`s > 0` in `mOut`.

**What is not here.** The automorphic energy data (module 6); `D±` as closed subspaces of `En` (modules 7 and 8 give the
outgoing and incoming cusp data and their phase-free representations).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real

open RH.WaveSystem.TrackB (L2R transl)
open RH.WaveSystem.TrackE1 (FT uL)

/-! ## 1. The rescaled Fourier transform -/

/-- **`(Rf G)(u) = (2π)^{−½} ∫ G(t) e^{−iut} dt`**, as `FT ∘ dil 2π`. -/
def Rf : L2R ≃ₗᵢ[ℂ] L2R := (dil (2 * π) Real.two_pi_pos).trans FT

theorem Rf_apply (G : L2R) : Rf G = FT (dil (2 * π) Real.two_pi_pos G) := rfl

/-- **`Rf` turns the modulation `e^{iτt}` into the translation by `τ`.** -/
theorem Rf_modL2 (τ : ℝ) (G : L2R) : Rf (modL2 τ G) = transl τ (Rf G) := by
  rw [Rf_apply, Rf_apply, dil_modL2, fourier_modL2, show 2 * π * τ / (2 * π) = τ by field_simp]

/-! ## 2. The translation representation -/

/-- **The translation representation** of the spectral energy space: `transRep = Rf ∘ gluE`. -/
def transRep : En ≃ₗᵢ[ℂ] L2R := gluE.trans Rf

theorem transRep_apply (x : En) : transRep x = Rf (gluE x) := rfl

/-- **The wave group becomes translation**: `transRep (wave τ x) = transl τ (transRep x)`. -/
theorem transRep_wave (τ : ℝ) (x : En) : transRep (wave τ x) = transl τ (transRep x) := by
  rw [transRep_apply, transRep_apply, gluE_wave, Rf_modL2]

theorem transRep_symm_transl (τ : ℝ) (f : L2R) : transRep.symm (transl τ f) = wave τ (transRep.symm f) := by
  apply transRep.injective
  rw [transRep_wave, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-! ## 3. Multiplication commutes with modulation -/

theorem mulU_modL2 (g : ℝ → ℂ) (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (τ : ℝ) (G : L2R) :
    mulU volume g hg h1 (modL2 τ G) = modL2 τ (mulU volume g hg h1 G) := by
  apply Lp.ext
  filter_upwards [coeFn_mulU g hg h1 (modL2 τ G), coeFn_modL2 τ G, coeFn_modL2 τ (mulU volume g hg h1 G),
    coeFn_mulU g hg h1 G] with s h1' h2 h3 h4
  rw [h1', h2, h3, h4]
  ring

/-! ## 4. The scattering multipliers -/

/-- The incoming multiplier: `1` on `s > 0`, `−φ(½ − is)` on `s ≤ 0`. -/
def mIn (s : ℝ) : ℂ := if 0 < s then 1 else -uL s

/-- The scattering multiplier `φ(½ + is)` (`= uL(−s)`, `uL_neg_eq`). -/
def mSc (s : ℝ) : ℂ := uL (-s)

/-- The outgoing multiplier: `φ(½ + is) · mIn s`. -/
def mOut (s : ℝ) : ℂ := mSc s * mIn s

theorem measurable_mIn : Measurable mIn :=
  Measurable.ite measurableSet_Ioi measurable_const TrackE1.continuous_uL.measurable.neg

theorem measurable_mSc : Measurable mSc := (TrackE1.continuous_uL.comp continuous_neg).measurable

theorem measurable_mOut : Measurable mOut := measurable_mSc.mul measurable_mIn

theorem norm_mIn (s : ℝ) : ‖mIn s‖ = 1 := by
  unfold mIn
  split_ifs
  · exact norm_one
  · rw [norm_neg, TrackE1.norm_uL]

theorem norm_mSc (s : ℝ) : ‖mSc s‖ = 1 := TrackE1.norm_uL _

theorem norm_mOut (s : ℝ) : ‖mOut s‖ = 1 := norm_mul_one norm_mSc norm_mIn s

theorem mOut_pos {s : ℝ} (hs : 0 < s) : mOut s = RH.Paths.Scattering.phi (1 / 2 + s * I) := by
  rw [mOut, mIn, if_pos hs, mul_one, mSc, TrackE1.uL_neg_eq hs.ne']

theorem mOut_nonpos {s : ℝ} (hs : s ≤ 0) : mOut s = -1 := by
  rw [mOut, mIn, if_neg (not_lt.2 hs), mSc, mul_neg, mul_comm, TrackE1.uL_mul_uL_neg]

theorem mIn_nonpos {s : ℝ} (hs : s < 0) : mIn s = -RH.Paths.Scattering.phi (1 / 2 - s * I) := by
  rw [mIn, if_neg (not_lt.2 hs.le), TrackE1.uL_eq hs.ne]

/-! ## 5. Incoming and outgoing translation representations -/

/-- Multiplication by `mIn`. -/
def MIn : L2R ≃ₗᵢ[ℂ] L2R := mulU volume mIn measurable_mIn norm_mIn

/-- Multiplication by `mOut`. -/
def MOut : L2R ≃ₗᵢ[ℂ] L2R := mulU volume mOut measurable_mOut norm_mOut

/-- Multiplication by `φ(½ + is)`. -/
def MSc : L2R ≃ₗᵢ[ℂ] L2R := mulU volume mSc measurable_mSc norm_mSc

/-- **The incoming translation representation.** -/
def inRep : En ≃ₗᵢ[ℂ] L2R := (gluE.trans MIn).trans Rf

/-- **The outgoing translation representation.** -/
def outRep : En ≃ₗᵢ[ℂ] L2R := (gluE.trans MOut).trans Rf

theorem inRep_apply (x : En) : inRep x = Rf (MIn (gluE x)) := rfl

theorem outRep_apply (x : En) : outRep x = Rf (MOut (gluE x)) := rfl

theorem inRep_wave (τ : ℝ) (x : En) : inRep (wave τ x) = transl τ (inRep x) := by
  rw [inRep_apply, inRep_apply, gluE_wave, MIn, mulU_modL2, Rf_modL2]

theorem outRep_wave (τ : ℝ) (x : En) : outRep (wave τ x) = transl τ (outRep x) := by
  rw [outRep_apply, outRep_apply, gluE_wave, MOut, mulU_modL2, Rf_modL2]

/-- **The scattering operator** on the translation side: `Rf ∘ φ(½ + i·) ∘ Rf⁻¹`. -/
def scat : L2R ≃ₗᵢ[ℂ] L2R := (Rf.symm.trans MSc).trans Rf

theorem scat_apply (f : L2R) : scat f = Rf (MSc (Rf.symm f)) := rfl

/-- **The outgoing representation is the scattering operator applied to the incoming one.** -/
theorem outRep_eq_scat (x : En) : outRep x = scat (inRep x) := by
  rw [outRep_apply, scat_apply, inRep_apply, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  exact mulU_mul measurable_mSc norm_mSc measurable_mIn norm_mIn (gluE x)

/-- **The scattering operator commutes with translations.** -/
theorem scat_transl (τ : ℝ) (f : L2R) : scat (transl τ f) = transl τ (scat f) := by
  obtain ⟨G, rfl⟩ := Rf.surjective f
  rw [← Rf_modL2, scat_apply, scat_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, MSc, mulU_modL2, Rf_modL2]

end RH.WaveSystem.TrackF2
