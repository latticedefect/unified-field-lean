-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/SlashActions.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.NumberTheory.ModularForms.SlashActions  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.SlashActions`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Slash actions

This file proves results such as `ModularForm.slash_neg_one`, `ModularForm.slash_neg`.
-/

open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
open ModularForm  -- PORT: and the port's own `ModularForm`
open scoped MatrixGroups

open _root_.ModularForm in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Slash action by `-1` agrees with slash action by `1` for even weight.

This is the version for the `GL (Fin 2) ℝ` slash action.
-/
@[simp] theorem ModularForm.slash_neg_one {k : ℤ} (f : ℍ → ℂ) (hk : Even k) :  -- PORT: dropped `public`
    f ∣[k] (-1 : GL (Fin 2) ℝ) =
    f ∣[k] (1 : GL (Fin 2) ℝ) := by
  simp [slash_def, denom, hk.neg_one_zpow, Matrix.det_neg, σ]

open _root_.ModularForm in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Slash action by `-1` agrees with slash action by `1` for even weight.

The prime indicates this is the `SL(2, ℤ)` version.
-/
@[simp] theorem ModularForm.slash_neg_one' {k : ℤ} (f : ℍ → ℂ) (hk : Even k) :  -- PORT: dropped `public`
    f ∣[k] (-1 : SL(2, ℤ)) = f ∣[k] (1 : SL(2, ℤ)) := by
  simp [SL_slash_def, denom, hk.neg_one_zpow]

open _root_.ModularForm in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Negating a matrix does not change the slash action for even weight (`GL (Fin 2) ℝ` version). -/
@[simp] theorem ModularForm.slash_neg {k : ℤ} (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) (hk : Even k) :  -- PORT: dropped `public`
    f ∣[k] (-g) = f ∣[k] g := by
  rw [← neg_one_mul, SlashAction.slash_mul, slash_neg_one f hk, SlashAction.slash_one]

open _root_.ModularForm in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Negating a matrix does not change the slash action for even weight (`SL(2, ℤ)` version).

The prime indicates this is the `SL(2, ℤ)` version.
-/
@[simp] theorem ModularForm.slash_neg' {k : ℤ} (g : SL(2, ℤ)) (f : ℍ → ℂ) (hk : Even k) :  -- PORT: dropped `public`
    f ∣[k] (-g) = f ∣[k] g := by
  simpa [SL_slash] using! (ModularForm.slash_neg (k := k) (g := (g : GL (Fin 2) ℝ)) f hk)

end SPPort  -- PORT: see the namespace line

namespace ModularForm  -- PORT: aliases for dot notation on the port's extensions of `ModularForm`
export SPPort.ModularForm (slash_neg_one slash_neg_one' slash_neg slash_neg')
end ModularForm
