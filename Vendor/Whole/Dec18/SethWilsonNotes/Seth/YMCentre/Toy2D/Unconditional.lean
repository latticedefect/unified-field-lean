import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.Gap
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SchurJunction

/-!
# The 2D `SU(2)` toy, unconditionally (`YMCentre/Toy2D/Unconditional.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B3. `openSU2CharacterStatements` proves the literature Prop
`OpenSU2CharacterStatements` (`CharStatements.lean:43`) natively from `weyl_class_native`
(`WeylClass.lean`) and `schur_junction_native` (`SchurJunction.lean`). The corollaries below
instantiate the section hypothesis `H` of `Gap.lean`; their statements are those of
`toy2D_oneSided`, `toy2D_vacuum_gap` and `toy2D_mass_lower` with `H` dropped.
(`toy2D_mass_lower` was already stated without `H` (`omit H in`); its corollary restates it.)
Scope: the 2D toy only; no 4D or Clay seam is affected.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

/-- **The two `SU(2)` character facts, proved natively** (no hypothesis). -/
theorem openSU2CharacterStatements : OpenSU2CharacterStatements :=
  ⟨weyl_class_native, schur_junction_native⟩

/-- `toy2D_oneSided` without hypotheses. -/
theorem toy2D_oneSided_unconditional {β : ℝ} (hβ : 0 < β) :
    Toy2DOneSidedGramDecay β (fun L => -((L : ℝ) * Real.log (cHat β 2))) :=
  toy2D_oneSided openSU2CharacterStatements hβ

/-- `toy2D_vacuum_gap` without hypotheses. -/
theorem toy2D_vacuum_gap_unconditional {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] :
    ∀ (n : ℕ) (φ : Ell2), inner ℝ vacuum φ = 0 →
      ‖(toyS L hβ)^[n] φ‖ ≤ Real.exp (-(-((L : ℝ) * Real.log (cHat β 2))) * n) * ‖φ‖ :=
  toy2D_vacuum_gap openSU2CharacterStatements hβ L

/-- `toy2D_vacuum_gap_one` without hypotheses. -/
theorem toy2D_vacuum_gap_one_unconditional {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] (φ : Ell2)
    (hφ : inner ℝ vacuum φ = 0) : ‖toyS L hβ φ‖ ≤ cHat β 2 ^ L * ‖φ‖ :=
  toy2D_vacuum_gap_one openSU2CharacterStatements hβ L φ hφ

/-- `toy2D_mass_lower` (already hypothesis-free) restated in the unconditional family. -/
theorem toy2D_mass_lower_unconditional {β : ℝ} (hβ : 0 < β) (L : ℕ) :
    (L : ℝ) * ((4 / β) * (1 - 2 / β)) ≤ -((L : ℝ) * Real.log (cHat β 2)) :=
  toy2D_mass_lower hβ L

end YMCentre.Toy2D
