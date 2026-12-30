import Vendor.Whole.Dec30.TwinLink.CoxeterThirty

/-!
# E8's Coxeter turn: its sixth power is a fifth turn, and the golden element splits `ℝ⁸` at `1/φ` and `−φ`

The facts about `E₈`'s Coxeter element that `CoxeterChain.lean` wires into the twin chain, kept with `E8Fold.lean`'s instances.

**What was there**, used by name: `RH.Connect.E8Fold.c6_pow_five_vendored` (`(C⁶)⁵ = 1`), `coxeter_thirty` (`C⁶ ≠ 1`), the real golden
element `fG` (`G = C⁶ + C²⁴` on `ℝ⁸`), `fG_golden_vendored` (`G² = 1 − G`), `golden_split_vendored` (the eigenspaces of `G` at `1/φ` and `−φ`
have dimension 4 and are complementary).

* `CoxeterGolden`, **`coxeter_golden`**: `C⁶` is a turn of order 5; `G` has exactly the two eigenvalues `1/φ` and `−φ`, the roots of
  `X² + X − 1`, each on a 4-dimensional eigenspace, and `ℝ⁸` is their sum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open RH.Connect.E8Fold

/-- `E₈`'s Coxeter turn: `C⁶` has order 5, and its golden element `G = C⁶ + C²⁴` has exactly the eigenvalues `1/φ` and `−φ`, each on a
4-dimensional eigenspace, complementary. -/
def CoxeterGolden : Prop :=
  (coxE8 ^ 6) ^ 5 = 1 ∧ coxE8 ^ 6 ≠ 1 ∧
  Module.finrank ℝ (Module.End.eigenspace fG Real.goldenRatio⁻¹) = 4 ∧
  Module.finrank ℝ (Module.End.eigenspace fG (-Real.goldenRatio)) = 4 ∧
  IsCompl (Module.End.eigenspace fG Real.goldenRatio⁻¹) (Module.End.eigenspace fG (-Real.goldenRatio)) ∧
  ∀ (μ : ℝ) (v : Fin 8 → ℝ), v ≠ 0 → fG v = μ • v → μ = Real.goldenRatio⁻¹ ∨ μ = -Real.goldenRatio

theorem coxeter_golden : CoxeterGolden := by
  obtain ⟨-, -, -, h6, -, -⟩ := coxeter_thirty
  obtain ⟨g1, g2, g3⟩ := golden_split_vendored
  refine ⟨c6_pow_five_vendored, h6, g1, g2, g3, fun μ v hv hμ => ?_⟩
  have h2 : fG (fG v) = v - fG v := by
    have := LinearMap.congr_fun fG_golden_vendored v
    simpa using this
  rw [hμ, map_smul, hμ, smul_smul] at h2
  have h3 : (μ * μ + μ - 1) • v = 0 := by
    rw [sub_smul, add_smul, h2, one_smul]; abel
  have h4 : μ * μ + μ - 1 = 0 := (smul_eq_zero.1 h3).resolve_right hv
  have hφ : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
  have h5 : (μ - Real.goldenRatio⁻¹) * (μ + Real.goldenRatio) = 0 := by
    rw [hφ]; linear_combination h4 - Real.goldenRatio_sq
  rcases mul_eq_zero.1 h5 with h | h
  · left; linarith
  · right; linarith

end RH.TwinLink
