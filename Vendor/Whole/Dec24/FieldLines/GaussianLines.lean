import New.Main
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_DimensionCollapse_d2Lines_iff
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH

/-!
# The Gaussian field ℚ(i): GRH for `χ₋₄` from both proofs, and the statements that carried it

`L(s, χ₋₄)` has every zero of the strip `0 < Re s < 1` on `Re s = ½`, from grh-compact's `New.grh` (`grhChi4`) and,
separately, from OpenAI's ERH at `ℚ(i)` through `ζ_{ℚ(i)} = ζ · L(χ₋₄)` (`grhChi4_openai`). With it the record's
statements that took GRH for `χ₋₄` as a hypothesis are theorems: the `ℤ²` rung of the D-ladder (`d2Lines`), the
square colour state of the jitterbug (`cuboct_lines`), the zero-free `ζ · L(χ₋₄)` right of `½` (`gauss_ne_zero`, the
input of the `ℚ(i)` door) and the door's conclusion (`riemannHypothesis_gaussian`). For `ℚ(i)` itself, ERH in the
Formal Conjectures form and in the totally real / CM form follows from grh-compact with no ERH theorem of OpenAI
(`fc_gaussian_grhCompact`, `cm_gaussian_grhCompact`).
-/

set_option autoImplicit false

namespace RH.FieldLines.Gaussian

open RH.DimensionCollapse

/-- GRH for `χ₋₄` in the strip (`RH.DimensionCollapse.GRHchi4`): every zero of `L(s, χ₋₄)` with `0 < Re s < 1` has
`Re s = ½`. On the path it is grh-compact's `New.grh` at modulus 4, the hypothesis `hL` of the `ℤ²` rung and of the
square colour state. -/
theorem grhChi4 : GRHchi4 := fun ρ h0 h1 hz =>
  New.zeros_on_line New.grh 4 RH.DLadder.Low.chiC ρ h0 h1 hz

/-- GRH for `χ₋₄` in the strip, a second time: a zero of `L(s, χ₋₄)` is a zero of `ζ · L(χ₋₄)`, which is a
continuation of `ζ_{ℚ(i)}`, so OpenAI's ERH at `ℚ(i)` puts it on `Re s = ½`. On the path it joins OpenAI's
`dedekindZeta_criticalLine` (through `RH.ShtukaRH.gaussLFun_zero_strip_dedekind`) to the D-ladder's `GRHchi4`,
independently of `New.grh`. -/
theorem grhChi4_openai : GRHchi4 := fun ρ h0 h1 hz =>
  RH.ShtukaRH.gaussLFun_zero_strip_dedekind h0 h1
    (show RH.ShtukaRH.gaussLFun ρ = 0 from mul_eq_zero.2 (Or.inr hz))

/-- The `ℤ²` rung (`RH.DimensionCollapse.D2Lines`): every zero of the Mellin transform of the regularised `ℤ²` theta
function in `0 < Re s < 2` has `Re s = 1`. On the path it is `d2Lines_iff` with RH and `grhChi4` supplied. -/
theorem d2Lines : D2Lines := d2Lines_iff.2 ⟨RH.riemann_hypothesis, grhChi4⟩

/-- The square colour state of the jitterbug: every zero of the Mellin transform of `colourSpectrum 1 1` in
`0 < Re s < 2` has `Re s = 1`. On the path it is `RH.JitterbugStates.cuboct_lines_of_rh` with both hypotheses, RH and
GRH for `χ₋₄`, supplied. -/
theorem cuboct_lines : ∀ s : ℂ, 0 < s.re → s.re < 2 →
    mellin (fun u => ((RH.JitterbugStates.colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1 :=
  RH.JitterbugStates.cuboct_lines_of_rh RH.riemann_hypothesis grhChi4

/-- `ζ(s) · L(s, χ₋₄)` has no zero with `Re s > ½`. On the path it is the open input of the `ℚ(i)` door
`riemannHypothesis_of_dedekindGaussian_ne_zero`, from OpenAI's ERH at `ℚ(i)` in the strip, `RH.DedekindLine` on
`Re s ≥ 1` away from `1`, and `ζ(1) L(1, χ₋₄) ≠ 0` at `1`. -/
theorem gauss_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction RH.Plans.DedekindGaussian.chiC s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro hz
    have := RH.ShtukaRH.gaussLFun_zero_strip_dedekind (by linarith) h1 hz
    linarith
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact mul_ne_zero riemannZeta_one_ne_zero RH.Plans.DedekindGaussian.LFunction_chiC_one_ne_zero
    · exact RH.ShtukaRH.gaussLFun_ne_zero_dedekind h1 hs1

/-- Mathlib's `RiemannHypothesis`, through the `ℚ(i)` door. On the path it is a proof of RH that runs through
`ζ_{ℚ(i)} = ζ · L(χ₋₄)` and OpenAI's ERH at `ℚ(i)`, not through `ζ` alone. -/
theorem riemannHypothesis_gaussian : _root_.RiemannHypothesis :=
  RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero gauss_ne_zero

/-- Every zero of `ζ(s) · L(s, χ₋₄)` in `0 < Re s < 1` has `Re s = ½`, both factors from grh-compact: `ζ` by
`New.zeta_zeros_on_line New.grh`, `L(χ₋₄)` by `New.zeros_on_line New.grh`. On the path it is the strip statement of
`RH.ShtukaRH.gaussLFun_zero_strip` with its `ζ` factor taken from grh-compact instead of OpenAI. -/
theorem gaussLFun_zero_strip_grhCompact {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : RH.ShtukaRH.gaussLFun s = 0) : s.re = 1 / 2 := by
  rcases mul_eq_zero.1 hz with h | h
  · refine New.zeta_zeros_on_line New.grh s h ?_ ?_
    · rintro ⟨k, rfl⟩
      simp at h0
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    · rintro rfl
      simp at h1
  · exact New.zeros_on_line New.grh 4 RH.Plans.DedekindGaussian.chiC s h0 h1 h

/-- ERH for `ℚ(i) = CyclotomicField 4 ℚ` in the totally real / CM proof's form (`RH.ERHBridge.CM.DedekindZetaZerosOnLine`):
`ζ · L(χ₋₄)` continues `ζ_{ℚ(i)}` to `ℂ ∖ {1}`, and its every zero `s ≠ 1` with `Re s > 0` is on `Re s = ½`. On the
path it joins `RH.ShtukaRH.dedekindZeta_cyclotomicField_four` to grh-compact's zeros
(`gaussLFun_zero_strip_grhCompact`), with Mathlib's nonvanishing on `Re s ≥ 1`. -/
theorem cm_gaussian_grhCompact : RH.ERHBridge.CM.DedekindZetaZerosOnLine (CyclotomicField 4 ℚ) := by
  refine ⟨RH.ShtukaRH.gaussLFun, RH.ShtukaRH.gaussLFun_differentiableOn,
    fun s hs => (RH.ShtukaRH.dedekindZeta_cyclotomicField_four hs).symm, fun s h0 hs1 hz => ?_⟩
  rcases lt_or_ge s.re 1 with h1 | h1
  · exact gaussLFun_zero_strip_grhCompact h0 h1 hz
  · exact absurd hz (RH.ShtukaRH.gaussLFun_ne_zero h1 hs1)

/-- ERH for `ℚ(i) = CyclotomicField 4 ℚ` in the Formal Conjectures form (`RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis`):
every continuation of `ζ_{ℚ(i)}` to `ℂ ∖ {1}` has its strip zeros on `Re s = ½`. On the path it is the bridge's
`fc_of_cm` applied to `cm_gaussian_grhCompact`, beside `RH.ERHBridge.fc_of_openai` at the same field. -/
theorem fc_gaussian_grhCompact : RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField 4 ℚ) :=
  RH.ERHBridge.ERHBridge.fc_of_cm _ cm_gaussian_grhCompact

end RH.FieldLines.Gaussian
