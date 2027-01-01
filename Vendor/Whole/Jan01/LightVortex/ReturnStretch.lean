import Vendor.Whole.Dec25.VortexJoins.VortexStretch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# What comes home larger has been stretched

Tom, 2027-01-01: "did you read the math and the lean", "and see how it applies the new stuff". From the proof of Proposition 9.4 of OpenAI's *Robust blowup in unforced 3D Navier–Stokes V*: the square of the vorticity of a returning profile comes back larger by `e^D` after the return `D`, and it grows at most by the stretching; so over one return the largest stretching has a mean above `¼`. The tree's `RH.VortexJoins.not_above_of_stretch` is the same fact from the other side: what is stretched less than a threshold grows never passes it.

* **`return_needs_growth`**: if `J > 0` has `J' ≤ g J` and `J(s + D) = e^{cD} J(s)`, then the mean of `g` over the return is at least `c`.
* **`vorticity_mean`**: OpenAI's case: with `J' ≤ 4 M J` and `c = 1`, the mean of `M` is at least `¼`. (They have `>`, from the friction that is dropped here.)
* **`line_return`**: for the tree's material lines, `F' = G F`: a line that comes home longer by `e^{cD}` has been strained along itself at a mean rate of at least `c`. **`no_strain_no_return`**: a flow without strain brings no line home longer.

**What it says with the rest.** A steady flow of light (`RH.LightVortex.hand_steady`) keeps the size of its vorticity, so it is no returning collapse. And a collapse cannot be made of parts that all stay under the threshold of the tree's count.

**Not here.** That the vorticity of a solution obeys `J' ≤ 4 M J` in the clock of the collapse: in their proof, from the equation. That the shape changes in a return, the second half of their proposition.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Set Filter Topology MeasureTheory intervalIntegral
open scoped InnerProductSpace

/-- **What comes home larger has grown at that mean rate.** -/
theorem return_needs_growth {J J' g : ℝ → ℝ} {c D a : ℝ} (hD : 0 < D) (hJ : ∀ s, 0 < J s) (hd : ∀ s, HasDerivAt J (J' s) s) (hg : Continuous g) (hle : ∀ s, J' s ≤ g s * J s)
    (hr : J (a + D) = Real.exp (c * D) * J a) : c ≤ (∫ s in a..a + D, g s) / D := by
  have hl : ∀ s, HasDerivAt (fun s => Real.log (J s)) (J' s / J s) s := fun s => (hd s).log (hJ s).ne'
  have h := sub_le_integral_of_hasDeriv_right_of_le (by linarith : a ≤ a + D) (fun s _ => (hl s).continuousAt.continuousWithinAt) (fun s _ => (hl s).hasDerivWithinAt)
    (hg.integrableOn_Icc) (fun s _ => (div_le_iff₀ (hJ s)).2 (hle s))
  rw [hr, Real.log_mul (Real.exp_pos _).ne' (hJ a).ne', Real.log_exp] at h
  rw [le_div_iff₀ hD]; linarith

/-- **The vorticity of a returning collapse**: a mean of at least `¼`, in the units of the collapse. -/
theorem vorticity_mean {J J' M : ℝ → ℝ} {D a : ℝ} (hD : 0 < D) (hJ : ∀ s, 0 < J s) (hd : ∀ s, HasDerivAt J (J' s) s) (hM : Continuous M) (hle : ∀ s, J' s ≤ 4 * M s * J s)
    (hr : J (a + D) = Real.exp D * J a) : 1 / 4 ≤ (∫ s in a..a + D, M s) / D := by
  have h := return_needs_growth (c := 1) hD hJ hd (hM.const_mul 4) hle (by rw [hr, one_mul])
  rw [intervalIntegral.integral_const_mul, mul_div_assoc] at h
  linarith

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A material line that comes home longer has been strained along itself.** `r s` bounds the strain of the line, `⟪F v, G F v⟫ ≤ r ‖F v‖²`. -/
theorem line_return {F G : ℝ → E →L[ℝ] E} {r : ℝ → ℝ} {c D a : ℝ} (hD : 0 < D) (hF : ∀ s, HasDerivAt F (G s * F s) s) (hr : Continuous r) {v : E} (hv : ∀ s, F s v ≠ 0)
    (hs : ∀ s, ⟪F s v, G s (F s v)⟫_ℝ ≤ r s * ‖F s v‖ ^ 2) (hh : ‖F (a + D) v‖ = Real.exp (c * D) * ‖F a v‖) : c ≤ (∫ s in a..a + D, r s) / D := by
  have hd : ∀ s, HasDerivAt (fun s => ‖F s v‖ ^ 2) (2 * ⟪F s v, G s (F s v)⟫_ℝ) s := fun s => by
    have h1 : HasDerivAt (fun s => F s v) (G s (F s v)) s := by
      have := (hF s).clm_apply (hasDerivAt_const s v)
      simpa using this
    exact h1.norm_sq
  have h := return_needs_growth (c := 2 * c) (g := fun s => 2 * r s) hD (fun s => pow_pos (norm_pos_iff.2 (hv s)) 2) hd (hr.const_mul 2) (fun s => by nlinarith [hs s])
    (by rw [hh, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  rw [intervalIntegral.integral_const_mul, mul_div_assoc] at h
  linarith

/-- **Without strain no line comes home longer**: the tree's `norm_eq_of_antisymm`, for a return. -/
theorem no_strain_no_return {F G : ℝ → E →L[ℝ] E} {c D a : ℝ} (hD : 0 < D) (hF : ∀ s, HasDerivAt F (G s * F s) s) (hG : ∀ s u, ⟪u, G s u⟫_ℝ = 0) {v : E} (hv : F a v ≠ 0)
    (hh : ‖F (a + D) v‖ = Real.exp (c * D) * ‖F a v‖) : c = 0 := by
  have h := RH.VortexJoins.norm_eq_of_antisymm (F := F) (G := G) (by linarith : a ≤ a + D) (fun s _ => (hF s).continuousAt.continuousWithinAt) (fun s _ => (hF s).hasDerivWithinAt) (fun s _ => hG s) v
  rw [h] at hh
  have h1 : Real.exp (c * D) = 1 := by
    have := norm_pos_iff.2 hv
    exact mul_right_cancel₀ this.ne' (by rw [one_mul]; exact hh.symm)
  exact (mul_eq_zero.1 (Real.exp_eq_one_iff _ |>.1 h1)).resolve_right hD.ne'

end Lines

end RH.LightVortex

end

#print axioms RH.LightVortex.return_needs_growth
#print axioms RH.LightVortex.vorticity_mean
#print axioms RH.LightVortex.line_return
#print axioms RH.LightVortex.no_strain_no_return
