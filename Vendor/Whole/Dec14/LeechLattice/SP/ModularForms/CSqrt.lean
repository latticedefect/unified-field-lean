-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/CSqrt.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Calculus.Deriv.Basic  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Basic`
import Mathlib.Analysis.Calculus.FDeriv.Defs  -- PORT: was `public import Mathlib.Analysis.Calculus.FDeriv.Defs`
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic`
import Mathlib.Analysis.SpecialFunctions.Complex.Log  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Complex.Log`
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FunProp

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Complex square root

This file defines `csqrt z = exp (log z / 2)` and proves basic calculus and power identities used
in modular-form computations.
-/

open UpperHalfPlane Complex _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The complex square root defined as `exp (log z / 2)`.

This is a convenient explicit choice of a square root on the slit plane.
-/
noncomputable def csqrt : ℂ → ℂ := fun a ↦ cexp ((1 / (2 : ℂ)) * log a)  -- PORT: dropped `@[expose]`, dropped `public`

private lemma coe_mem_slitPlane (z : ℍ) : (z : ℂ) ∈ slitPlane := by
  simpa [mem_slitPlane_iff] using
    (Or.inr (Ne.symm (ne_of_lt z.2)) : (0 < (z : ℂ).re) ∨ (z : ℂ).im ≠ 0)

/-- The derivative of the map `a ↦ exp (log a / 2)` on the upper half-plane. -/
lemma csqrt_deriv (z : ℍ) : deriv (fun a : ℂ => cexp ((1 / (2 : ℂ))* (log a))) z =  -- PORT: dropped `public`
    (2 : ℂ)⁻¹ • (fun a : ℂ => cexp (-(1 / (2 : ℂ)) * (log a))) z := by
  have : (fun a ↦ cexp (1 / 2 * Complex.log a)) = cexp ∘ fun a ↦ (1 / 2 * Complex.log a) := rfl
  have hzz : (z : ℂ) ∈ slitPlane := coe_mem_slitPlane z
  rw [this, deriv_comp]
  · simp only [one_div, Complex.deriv_exp, deriv_const_mul_field', neg_mul, smul_eq_mul]
    rw [Complex.exp_neg]
    field_simp
    have hsq : cexp (Complex.log (z : ℂ) / 2) ^ 2 = cexp (Complex.log (z : ℂ)) := by
      rw [← Complex.exp_nat_mul]; grind
    simpa [hsq, (Complex.hasDerivAt_log hzz).deriv, Complex.exp_log <| ne_zero z]
      using Complex.mul_inv_cancel <| ne_zero z
  · fun_prop
  · apply DifferentiableAt.const_mul
    refine Complex.differentiableAt_log hzz

/-- The function `csqrt` is complex differentiable at points of the upper half-plane. -/
lemma csqrt_differentiableAt (z : ℍ) : DifferentiableAt ℂ csqrt z := by  -- PORT: dropped `public`
  unfold csqrt
  simpa using
    ((Complex.differentiableAt_log (coe_mem_slitPlane z)).const_mul (1 / (2 : ℂ))).cexp

/-- The identity `(csqrt z)^24 = z^12` for `z ≠ 0`. -/
lemma csqrt_pow_24 (z : ℂ) (hz : z ≠ 0) : (csqrt z) ^ 24 = z ^ 12 := by  -- PORT: dropped `public`
  unfold csqrt
  rw [← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  have hmul : (24 : ℂ) * ((1 / (2 : ℂ)) * Complex.log z) = (12 : ℂ) * Complex.log z := by
    ring
  rw [hmul]
  simpa [Complex.exp_log hz] using (Complex.exp_nat_mul (Complex.log z) 12)

/-- The special value `(csqrt I)^24 = 1`. -/
lemma csqrt_I : (csqrt (Complex.I)) ^ 24 = 1 := by  -- PORT: dropped `public`
  have hI12 : (Complex.I : ℂ) ^ 12 = 1 := by
    simpa [Complex.I_pow_four] using (pow_mul (Complex.I : ℂ) 4 3)
  simpa [hI12] using csqrt_pow_24 (z := Complex.I) I_ne_zero

end SPPort  -- PORT: see the namespace line
