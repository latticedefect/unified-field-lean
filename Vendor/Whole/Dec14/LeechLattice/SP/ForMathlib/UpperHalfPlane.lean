-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/UpperHalfPlane.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Upper half-plane

This file proves results such as `ModularGroup.modular_S_sq`.
-/

open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open _root_.ModularGroup in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Coercion of the `S`-action on `ℍ`: `(S • z : ℂ) = -1 / z`. -/
theorem ModularGroup.coe_S_smul (z : UpperHalfPlane) :  -- PORT: dropped `public`
    (↑(S • z) : ℂ) = (-1 : ℂ) / (z : ℂ) := by
  simpa [div_eq_mul_inv] using congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul (z := z))

open _root_.ModularGroup in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- The `S` matrix squares to `-1` in `SL(2, ℤ)`. -/
@[simp] theorem ModularGroup.modular_S_sq : S * S = -1 := by  -- PORT: dropped `public`
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open _root_.ModularGroup in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Explicit matrix for `S * T` in `SL(2, ℤ)`. -/
@[simp] theorem ModularGroup.S_mul_T :  -- PORT: dropped `public`
    S * T = ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open _root_.ModularGroup in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Coercion of the `(S * T)`-action on `ℍ`: `((S * T) • z : ℂ) = -1 / (z + 1)`. -/
theorem ModularGroup.coe_ST_smul (z : UpperHalfPlane) :  -- PORT: dropped `public`
    (↑((S * T) • z) : ℂ) = (-1 : ℂ) / ((z : ℂ) + 1) := by
  simpa [ModularGroup.S_mul_T] using coe_specialLinearGroup_apply (g := S * T) (z := z)

end SPPort  -- PORT: see the namespace line

namespace ModularGroup  -- PORT: aliases for dot notation on the port's extensions of `ModularGroup`
export SPPort.ModularGroup (coe_S_smul modular_S_sq S_mul_T coe_ST_smul)
end ModularGroup
