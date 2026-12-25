-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/Cusps.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Cusps

This file proves results such as `zero_at_cusps_of_zero_at_infty`
and `bounded_at_cusps_of_bounded_at_infty`.
-/

open scoped MatrixGroups ModularForm UpperHalfPlane _root_.ModularForm _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/--
If `f` vanishes at `i∞` after slashing by all elements of `𝒮ℒ`, then `f` vanishes at every cusp.
-/
theorem zero_at_cusps_of_zero_at_infty {f : ℍ → ℂ} {c : OnePoint ℝ} {k : ℤ}  -- PORT: dropped `public`
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] (hc : IsCusp c 𝒢)
    (hb : ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsZeroAtImInfty (f ∣[k] A)) : c.IsZeroAt f k := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun A _ ↦ hb A ⟨A, rfl⟩

/--
If `f` is bounded at `i∞` after slashing by all elements of `𝒮ℒ`, then `f` is bounded at every
cusp.
-/
theorem bounded_at_cusps_of_bounded_at_infty {f : ℍ → ℂ} {c : OnePoint ℝ} {k : ℤ}  -- PORT: dropped `public`
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] (hc : IsCusp c 𝒢)
    (hb : ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsBoundedAtImInfty (f ∣[k] A)) : c.IsBoundedAt f k := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2 fun A _ ↦ hb A ⟨A, rfl⟩

/--
If `f ∣[k] A = f` for all `A ∈ SL(2,ℤ)`, then boundedness of `f` at `i∞` implies boundedness of
`f ∣[k] A` at `i∞` for all `A ∈ 𝒮ℒ`.
-/
theorem isBoundedAtImInfty_slash_of_slash_eq {f : ℍ → ℂ} {k : ℤ}  -- PORT: dropped `public`
    (hslash : ∀ A' : SL(2, ℤ), f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ A') = f)
    (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsBoundedAtImInfty (f ∣[k] (A : GL (Fin 2) ℝ)) := by
  rintro A ⟨A', rfl⟩
  simpa [hslash A'] using hbdd

end SPPort  -- PORT: see the namespace line
