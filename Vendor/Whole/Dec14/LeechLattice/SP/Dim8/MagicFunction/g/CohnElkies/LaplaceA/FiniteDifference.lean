-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/LaplaceA/FiniteDifference.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.LaplaceA.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.Basic`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.SpecialValues  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.SpecialValues`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ExpPiIMulMulI  -- PORT: was `import SpherePacking.ForMathlib.ExpPiIMulMulI`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Finite-difference identities for `a'`

This file isolates the imaginary-axis specializations used by `StripBounds` and
`TailDeformation`. The heavy modular-form input is the finite-difference identity for `φ₀`
proved in `SpherePacking.Dim8.MagicFunction.a.SpecialValues`.
-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane ModularGroup _root_.UpperHalfPlane _root_.ModularGroup  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open MagicFunction.a.ComplexIntegrands

/-- Shift `Φ₁'` by `-1` and rewrite it in terms of `Φ₅'` at the point `it`. -/
lemma Φ₁'_shift_left (u t : ℝ) :  -- PORT: dropped `public`
    Φ₁' u ((-1 : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (-(((Real.pi * u : ℝ) : ℂ) * Complex.I)) * Φ₅' u ((t : ℂ) * Complex.I) := by
  simp [Φ₁', Φ₅', mul_add, div_eq_mul_inv, Complex.exp_add, mul_assoc, mul_left_comm, mul_comm]

/-- Shift `Φ₃'` by `+1` and rewrite it in terms of `Φ₅'` at the point `it`. -/
lemma Φ₃'_shift_right (u t : ℝ) :  -- PORT: dropped `public`
    Φ₃' u ((1 : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) * Φ₅' u ((t : ℂ) * Complex.I) := by
  simp [Φ₃', Φ₅', mul_add, add_assoc, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg,
    div_eq_mul_inv, Complex.exp_add]

/-- Identify `Φ₅'` on the imaginary axis with `-aLaplaceIntegrand`. -/
lemma Φ₅'_imag_axis_eq_neg_aLaplaceIntegrand (u t : ℝ) :  -- PORT: dropped `public`
    Φ₅' u ((t : ℂ) * Complex.I) = -aLaplaceIntegrand u t := by
  have harg : (-1 : ℂ) / ((t : ℂ) * Complex.I) = (Complex.I : ℂ) / (t : ℂ) := by
    simp [div_eq_mul_inv]
  have hpow : ((t : ℂ) * Complex.I) ^ (2 : ℕ) = -((t ^ (2 : ℕ) : ℝ) : ℂ) := by
    calc
      ((t : ℂ) * Complex.I) ^ (2 : ℕ) = (t : ℂ) ^ (2 : ℕ) * (Complex.I : ℂ) ^ (2 : ℕ) := by
        simp [mul_pow]
      _ = (t : ℂ) ^ (2 : ℕ) * (-1 : ℂ) := by simp [pow_two, Complex.I_mul_I]
      _ = -((t : ℂ) ^ (2 : ℕ)) := by ring
      _ = -((t ^ (2 : ℕ) : ℝ) : ℂ) := by simp
  -- Unfold `Φ₅'` and match it with `aLaplaceIntegrand`.
  -- We keep the rearrangement explicit to avoid `simp` trying to commute factors eagerly.
  dsimp [MagicFunction.a.ComplexIntegrands.Φ₅', aLaplaceIntegrand]
  -- Rewrite the argument, square, and exponential weight.
  rw [harg, hpow]
  rw [SpherePacking.ForMathlib.exp_pi_I_mul_mul_I_eq_real_exp (u := u) (t := t)]
  -- Finish with commutativity/associativity in `ℂ`.
  ring_nf

/-- Imaginary-axis specialization of the finite-difference identity for `φ₀`. -/
lemma Φ_finite_difference_imag_axis {u t : ℝ} (ht : 0 < t) :  -- PORT: dropped `public`
    Φ₂' u ((t : ℂ) * Complex.I) - 2 * Φ₅' u ((t : ℂ) * Complex.I) + Φ₄' u ((t : ℂ) * Complex.I) =
      2 * Φ₆' u ((t : ℂ) * Complex.I) := by
  -- Work with the upper-half-plane point `z = i t`.
  let zH : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simp [ht])
  -- Core finite-difference identity for `φ₀''` (no exponential weight).
  have hfd := MagicFunction.a.SpecialValues.φ₀_finite_difference (z := zH)
  have hcore :
      φ₀'' ((-1 : ℂ) / (((1 : ℝ) +ᵥ zH : ℍ) : ℂ)) * (((1 : ℝ) +ᵥ zH : ℍ) : ℂ) ^ (2 : ℕ)
          - 2 * (φ₀'' ((-1 : ℂ) / (zH : ℂ)) * ((zH : ℂ) ^ (2 : ℕ)))
          + φ₀'' ((-1 : ℂ) / (((-1 : ℝ) +ᵥ zH : ℍ) : ℂ)) * (((-1 : ℝ) +ᵥ zH : ℍ) : ℂ) ^ (2 : ℕ)
        = (2 : ℂ) * φ₀'' (zH : ℂ) := by
    -- Rewrite the `S`-action input as `(-1) / w` on `ℂ`.
    have hS (w : ℍ) : φ₀ (ModularGroup.S • w) = φ₀'' ((-1 : ℂ) / (w : ℂ)) := by
      have hcoe : ((ModularGroup.S • w : ℍ) : ℂ) = (-1 : ℂ) / (w : ℂ) := by
        simpa using (ModularGroup.coe_S_smul (z := w))
      -- Convert `φ₀` to `φ₀''` and then use `hcoe` to rewrite the argument.
      calc
        φ₀ (ModularGroup.S • w) = φ₀'' ((ModularGroup.S • w : ℍ) : ℂ) :=
          (φ₀''_coe_upperHalfPlane (z := ModularGroup.S • w)).symm
        _ = φ₀'' ((-1 : ℂ) / (w : ℂ)) := by rw [hcoe]
    have hz : φ₀ zH = φ₀'' (zH : ℂ) :=
      (φ₀''_coe_upperHalfPlane (z := zH)).symm
    -- Rewrite `hfd` using `hS` and `hz`.
    have hfd' := hfd
    -- LHS: rewrite the three `S`-terms; RHS: rewrite `φ₀ zH`.
    -- (We keep `rw` explicit to avoid a large `simp` call.)
    rw [hS ((1 : ℝ) +ᵥ zH), hS zH, hS ((-1 : ℝ) +ᵥ zH), hz] at hfd'
    simpa [mul_assoc] using hfd'
  -- Multiply by the common exponential weight and unfold the `Φⱼ'`.
  have hzH : (zH : ℂ) = (t : ℂ) * Complex.I := by
    simp [zH, mul_comm]
  set e : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (zH : ℂ))
  -- Name the core expression so we can reuse it after unfolding the `Φⱼ'`.
  set core : ℂ :=
      φ₀'' ((-1 : ℂ) / (((1 : ℝ) +ᵥ zH : ℍ) : ℂ)) * (((1 : ℝ) +ᵥ zH : ℍ) : ℂ) ^ (2 : ℕ)
          - 2 * (φ₀'' ((-1 : ℂ) / (zH : ℂ)) * ((zH : ℂ) ^ (2 : ℕ)))
          + φ₀'' ((-1 : ℂ) / (((-1 : ℝ) +ᵥ zH : ℍ) : ℂ)) * (((-1 : ℝ) +ᵥ zH : ℍ) : ℂ) ^ (2 : ℕ)
    with hcore_def
  have hcore_eq : core = (2 : ℂ) * φ₀'' (zH : ℂ) := by
    simpa [core, hcore_def] using hcore
  have hL :
      Φ₂' u ((t : ℂ) * Complex.I) - 2 * Φ₅' u ((t : ℂ) * Complex.I) + Φ₄' u ((t : ℂ) * Complex.I) =
        core * e := by
    rw [hcore_def]
    -- `simp` unfolds `Φ₂'`/`Φ₄'` to `Φ₁'`/`Φ₃'` and specializes at `z = i t`;
    -- `ring_nf` handles the distributivity to factor out the common exponential weight.
    simp [MagicFunction.a.ComplexIntegrands.Φ₂', MagicFunction.a.ComplexIntegrands.Φ₁',
      MagicFunction.a.ComplexIntegrands.Φ₄', MagicFunction.a.ComplexIntegrands.Φ₃',
      MagicFunction.a.ComplexIntegrands.Φ₅', hzH, e, sub_eq_add_neg]
    ring_nf
  have hR : 2 * Φ₆' u ((t : ℂ) * Complex.I) = ((2 : ℂ) * φ₀'' (zH : ℂ)) * e := by
    simp [MagicFunction.a.ComplexIntegrands.Φ₆', hzH, e, mul_assoc, mul_left_comm, mul_comm]
  -- Conclude by rewriting the goal to `hcore_mul`.
  simpa [hL, hR] using congrArg (fun w : ℂ => w * e) hcore_eq

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
