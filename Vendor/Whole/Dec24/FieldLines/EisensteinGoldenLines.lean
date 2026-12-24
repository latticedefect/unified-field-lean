import New.Main
import Theorems.Thm_RH_generalized_riemann_hypothesis
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_EisChain_riemannHypothesis_of_Leta0_ne_zero
import Theorems.Thm_RH_PhotonSector_chiNeg3_ne_one
import Theorems.Thm_RH_PhotonSector_chiNeg3_two
import Theorems.Thm_RH_PhotonSector_Leta0_differentiableAt
import Theorems.Thm_RH_Golden_golden_ne_zero_of_one_le_re
import Theorems.Thm_RH_WCK_chiC_ne_one
import Vendor.Whole.Nov15.GoldenDoor
import Vendor.Whole.Nov16.TwelveFold
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import Vendor.Whole.Dec22.YangMillsTheta.EisensteinCount

/-!
# The Eisenstein field ℚ(√−3), the golden field ℚ(√5) and the order-12 count

For `χ₋₃` and `χ₅`, GRH in the strip from grh-compact's `New.grh` (`grhChi3`, `grhChi5`) and, separately, from OpenAI's
ERH at the field: `L(η₀) = ζ · L(χ₋₃)` is a continuation of `ζ_{ℚ(ζ₃)}` (`leta0_isDedekindZeta`, from
`RH.EisensteinCount.dedekindZeta_eq_leta0`), so `RH.ERHBridge.fc_of_openai` puts its strip zeros on the line
(`grhChi3_openai`); OpenAI's entire `(s − 1) ζ_{ℚ(√5)}` is the golden door's `goldenReg` (`grhChi5_openai`). The record's
statements that took these as hypotheses are theorems: `L(η₀) ≠ 0` right of `½` (`leta0_ne_zero`,
`leta0_ne_zero_openai`, the photon-sector door's input), `GoldenRH` from `ℚ(√5)` alone (`goldenRH_openai`), the triangle
state's zero-free continuation (`triangle_state`), and the order-12 count `Z12 ≠ 0` right of `½` (`z12_ne_zero`).
-/

set_option autoImplicit false

namespace RH.FieldLines.Eisenstein

open RH.PhotonSector

/-! ## ℚ(√−3): `χ₋₃` and `L(η₀) = ζ · L(χ₋₃)` -/

/-- GRH for `χ₋₃` in the strip: every zero of `L(s, χ₋₃)` with `0 < Re s < 1` has `Re s = ½`. On the path it is
grh-compact's `New.grh` at modulus 3, the `L`-factor of the photon target `L(η₀)`. -/
theorem grhChi3 : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiNeg3 ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ h0 h1 hz => New.zeros_on_line New.grh 3 chiNeg3 ρ h0 h1 hz

/-- `L(η₀, s) = ζ(s) L(s, χ₋₃)` has no zero with `Re s > ½`. On the path it is the open input of the photon-sector door
`RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` and the right side of `RH.JitterbugStates.triangle_state_iff`, from the
leaf `RH.zeta_ne_zero_of_half_lt_re` and the GRH root at modulus 3. -/
theorem leta0_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) : Leta0 s ≠ 0 :=
  mul_ne_zero (RH.zeta_ne_zero_of_half_lt_re s hs)
    (RH.generalized_riemann_hypothesis 3 chiNeg3 s hs (Or.inl chiNeg3_ne_one))

/-- Mathlib's `RiemannHypothesis` through the photon-sector door, with its input `leta0_ne_zero`. -/
theorem riemannHypothesis_photon : _root_.RiemannHypothesis :=
  RH.EisChain.riemannHypothesis_of_Leta0_ne_zero leta0_ne_zero

/-- `L(η₀)` is a Dedekind zeta function of `ℚ(ζ₃) = CyclotomicField 3 ℚ` in the Formal Conjectures sense: holomorphic
off `1` and equal to `ζ_{ℚ(ζ₃)}` on `Re s > 1`. On the path it joins the Eisenstein count's
`RH.EisensteinCount.dedekindZeta_eq_leta0` to the ERH bridge, so OpenAI's ERH applies to `L(η₀)`. -/
theorem leta0_isDedekindZeta : RH.ERHBridge.FC.ERH.IsDedekindZeta (CyclotomicField 3 ℚ) Leta0 :=
  ⟨fun _ hs => (Leta0_differentiableAt hs).differentiableWithinAt,
    fun s hs => (@RH.EisensteinCount.dedekindZeta_eq_leta0 (CyclotomicField 3 ℚ) _ _
      RH.EisensteinCount.isCyclotomicExtension_three s hs).symm⟩

/-- Every zero of `L(η₀)` in `0 < Re s < 1` has `Re s = ½`, by OpenAI's ERH at `ℚ(ζ₃)`
(`RH.ERHBridge.fc_of_openai` on `leta0_isDedekindZeta`). On the path it is the photon target's strip zeros from OpenAI,
independently of `New.grh`. -/
theorem leta0_zero_strip_openai {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : Leta0 s = 0) : s.re = 1 / 2 :=
  RH.ERHBridge.fc_of_openai (CyclotomicField 3 ℚ) Leta0 leta0_isDedekindZeta s h0 h1 hz

/-- GRH for `χ₋₃` in the strip, from OpenAI's ERH at `ℚ(ζ₃)`: a zero of `L(s, χ₋₃)` is a zero of `L(η₀)`. On the path it
is `grhChi3` again through `leta0_zero_strip_openai`, not through `New.grh`. -/
theorem grhChi3_openai :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiNeg3 ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ h0 h1 hz => leta0_zero_strip_openai h0 h1 (show Leta0 ρ = 0 from mul_eq_zero.2 (Or.inr hz))

/-- `L(η₀, s) ≠ 0` for `Re s > ½`, from OpenAI's ERH at `ℚ(ζ₃)` in the strip, `RH.DedekindLine` on `Re s ≥ 1` away
from `1`, and `RH.JitterbugStates.Leta0_one_ne_zero` at `1`. On the path it is the photon-sector door's input from
OpenAI's theorem, independently of `New.grh` and of the GRH root. -/
theorem leta0_ne_zero_openai (s : ℂ) (hs : 1 / 2 < s.re) : Leta0 s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro hz
    have := leta0_zero_strip_openai (by linarith) h1 hz
    linarith
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact RH.JitterbugStates.Leta0_one_ne_zero
    · exact RH.DedekindLine.isDedekindZeta_ne_zero_of_one_le_re (CyclotomicField 3 ℚ) Leta0 leta0_isDedekindZeta
        h1 hs1

/-- Mathlib's `RiemannHypothesis` through the photon-sector door, with its input from OpenAI's ERH at `ℚ(ζ₃)`
(`leta0_ne_zero_openai`). -/
theorem riemannHypothesis_photon_openai : _root_.RiemannHypothesis :=
  RH.EisChain.riemannHypothesis_of_Leta0_ne_zero leta0_ne_zero_openai

/-- The triangle state of the jitterbug: some `F`, differentiable on `Re s > ½` away from `1`, equals the triangle
spectrum `triSpectrum` on `Re s > 1` and has no zero on `Re s > ½` away from `1`. On the path it is the left side of
`RH.JitterbugStates.triangle_state_iff`, the triangle door's open input, from `leta0_ne_zero`. -/
theorem triangle_state : ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s) ∧
    (∀ s : ℂ, 1 < s.re → F s = RH.JitterbugStates.triSpectrum s) ∧ (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F s ≠ 0) :=
  RH.JitterbugStates.triangle_state_iff.2 leta0_ne_zero

/-! ## The order-12 count `Z12 = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)` -/

/-- The character `χ₁₂ = χ₋₄ · χ₋₃` of `RH.TwelveFold` is not trivial: `χ₁₂(5) = χ₋₄(5) χ₋₃(5) = −1`. On the path it
lets the GRH root apply to `L(χ₁₂)` at every `s`, `s = 1` included. -/
theorem chi12C_ne_one : RH.TwelveFold.chi12C ≠ 1 := by
  have hc : IsCoprime (5 : ℤ) ((12 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have h5 : RH.TwelveFold.chi12C ((5 : ℤ) : ZMod 12) = -1 := by
    rw [RH.TwelveFold.chi12C, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc]
    have h3 : ((5 : ℤ) : ZMod 3) = 2 := rfl
    have h4 : RH.Plans.DedekindGaussian.chiC ((5 : ℤ) : ZMod 4) = 1 := by
      rw [RH.Plans.DedekindGaussian.chiC, MulChar.ringHomComp_apply, ZMod.χ₄_int_one_mod_four (by norm_num)]
      simp
    rw [h3, h4, chiNeg3_two, one_mul]
  intro h
  have hu : IsUnit ((5 : ℤ) : ZMod 12) := (ZMod.unitOfIsCoprime 5 (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)).isUnit
  rw [h, MulChar.one_apply hu] at h5
  norm_num at h5

/-- `Z12 s ≠ 0` for `Re s > ½`: none of `ζ`, `L(χ₋₄)`, `L(χ₋₃)`, `L(χ₁₂)` vanishes there. On the path it is the open
input of `RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero`, from the leaf and the GRH root. -/
theorem z12_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) : RH.TwelveFold.Z12 s ≠ 0 := by
  have hL : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0 :=
    fun N _ χ hχ => RH.generalized_riemann_hypothesis N χ s hs (Or.inl hχ)
  unfold RH.TwelveFold.Z12
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (RH.zeta_ne_zero_of_half_lt_re s hs) (hL 4 _ RH.WCK.chiC_ne_one))
    (hL 3 _ chiNeg3_ne_one)) (hL 12 _ chi12C_ne_one)

/-- Mathlib's `RiemannHypothesis` through the order-12 door `RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero`, with its
input `z12_ne_zero`. -/
theorem riemannHypothesis_twelve : _root_.RiemannHypothesis :=
  RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero z12_ne_zero

end RH.FieldLines.Eisenstein

namespace RH.FieldLines.Golden

open RH.Golden

/-- GRH for `χ₅` in the strip: every zero of `L(s, χ₅)` with `0 < Re s < 1` has `Re s = ½`. On the path it is
grh-compact's `New.grh` at modulus 5, the `L`-factor of `ζ_{ℚ(√5)} = ζ · L(χ₅)`. -/
theorem grhChi5 : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chi5 ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ h0 h1 hz => New.zeros_on_line New.grh 5 chi5 ρ h0 h1 hz

/-- `GoldenRH`: `ζ(s) L(s, χ₅)` has no zero with `Re s > ½`, from OpenAI's ERH at `ℚ(√5) = RH.GoldenResidue.K`, not from
GRH at modulus 5. OpenAI's continuation `g` of `(s − 1) ζ_K` is the golden door's `goldenReg` on `Re s > ½`
(`RH.GoldenResidue.goldenReg_unique`); in the strip its zeros are on the line, on `Re s ≥ 1` Mathlib's nonvanishing applies,
and `goldenReg 1 ≠ 0`. On the path it is the golden door's input from the field itself. -/
theorem goldenRH_openai : GoldenRH := by
  obtain ⟨g, hg, -, hgz, hzero⟩ := RH.OpenAIERH.dedekindZeta_criticalLine RH.GoldenResidue.K
  refine RH.GoldenResidue.goldenRH_iff_dedekind.2 ⟨g, hg.differentiableOn, hgz, fun s hs => ?_⟩
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro h
    have := hzero s (by linarith) h1 h
    linarith
  · rw [RH.GoldenResidue.goldenReg_unique hg.differentiableOn hgz hs]
    rcases eq_or_ne s 1 with rfl | hs1
    · exact RH.GoldenResidue.goldenReg_one_ne_zero
    · rw [RH.GoldenResidue.goldenReg_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (golden_ne_zero_of_one_le_re s h1)

/-- Mathlib's `RiemannHypothesis` through the golden door `RH.GoldenResidue.riemannHypothesis_of_dedekindGolden`, with its
input from `goldenRH_openai`. -/
theorem riemannHypothesis_golden_openai : _root_.RiemannHypothesis :=
  RH.GoldenResidue.riemannHypothesis_of_dedekindGolden (RH.GoldenResidue.goldenRH_iff_dedekind.1 goldenRH_openai)

/-- GRH for `χ₅` in the strip, from OpenAI's ERH at `ℚ(√5)`: OpenAI's entire `g = (s − 1) ζ_K` is `goldenReg` on all of
`ℂ` (both entire, equal on `Re s > 1`), and a zero of `L(s, χ₅)` with `s ≠ 1` is a zero of `goldenReg`. On the path it is
`grhChi5` again, from OpenAI's theorem instead of `New.grh`. -/
theorem grhChi5_openai :
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chi5 ρ = 0 → ρ.re = 1 / 2 := by
  obtain ⟨g, hg, -, hgz, hzero⟩ := RH.OpenAIERH.dedekindZeta_criticalLine RH.GoldenResidue.K
  have heq : Set.EqOn g RH.GoldenResidue.goldenReg Set.univ := by
    have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    refine (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (RH.GoldenResidue.differentiable_goldenReg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
      (Set.mem_univ 2) ?_
    filter_upwards [hU] with s hs
    rw [hgz s hs, RH.GoldenResidue.goldenReg_eq_dedekind hs]
  intro ρ h0 h1 hz
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    simp at h1
  apply hzero ρ h0 h1
  rw [heq (Set.mem_univ ρ), RH.GoldenResidue.goldenReg_of_ne hρ1, hz, mul_zero, mul_zero]

end RH.FieldLines.Golden
