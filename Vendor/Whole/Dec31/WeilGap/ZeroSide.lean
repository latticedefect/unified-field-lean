import Vendor.Whole.Dec31.WeilGap.Statements
import Vendor.Whole.Nov18.GroundStateExists
import Vendor.Whole.Dec24.SorryFill.AtomicZeroSide

/-!
# ZeroSide: with RH no state lies below the vacuum, and the bottom does not rise with the box

`PROOF.md` §1. The explicit formula on windows (`RiemannHypothesis.Assembly.explicit_formula_windows_weighted`) writes
`W_x(g)` as `Σ'_ρ m_ρ Re ĝ(ρ)`; with RH each term is `m_ρ ĝ(γ)² ≥ 0` (`RH.SorryFill.TowerLimitClosed.term_eq`).

* `term_le_weilForm`: one ordinate's term bounds the form, `ĝ(γ)² ≤ W_x(g)`;
* `weilForm_nonneg`: `W_x(g) ≥ 0` on every window;
* `bottom_nonneg`: the bottom over unit windows is `≥ 0` at every level `x > 1`;
* `bottom_antitone`: the bottom does not increase with the level.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis

namespace RH.WeilGap

/-- The thesis layout's copy of the window condition (`Vendor/Nov08/Lvl3WeilForm.lean`) is the tree's. -/
theorem layoutWindow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : RiemannHypothesis.IsWindow x g :=
  ⟨hg.smooth, hg.even, hg.support⟩

/-- The layout's Weil form is the tree's, term for term. -/
theorem layout_weilForm (x : ℝ) (g : ℝ → ℝ) : RiemannHypothesis.weilForm x g = weilForm x g := rfl

/-- The layout's cosine transform is the tree's. -/
theorem layout_cosTransform (g : ℝ → ℝ) (τ : ℝ) : RiemannHypothesis.cosTransform g τ = cosTransform g τ := rfl

/-- The point `½ + iγ` of an ordinate is a zero of the layout's `ξ`. -/
theorem xi_half_add_eq_zero {γ : ℝ} (hγ : riemannZeta (1 / 2 + (γ : ℂ) * Complex.I) = 0) :
    RiemannHypothesis.Xi.xi (1 / 2 + (γ : ℂ) * Complex.I) = 0 :=
  (RiemannHypothesis.Xi.xi_zero_iff _).mpr ⟨hγ, by simp, by norm_num⟩

/-- **One ordinate bounds the form.** With RH, for a window `g` of level `x > 1` and an ordinate `γ`,
`ĝ(γ)² ≤ W_x(g)`: the term of `½ + iγ` in the explicit formula is `m ĝ(γ)²` with `m ≥ 1`, and every other term is
`≥ 0`. -/
theorem term_le_weilForm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {γ : ℝ}
    (hγ : riemannZeta (1 / 2 + (γ : ℂ) * Complex.I) = 0) : cosTransform g γ ^ 2 ≤ weilForm x g := by
  obtain ⟨hsum, heq⟩ := RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx g (layoutWindow hg)
  rw [layout_weilForm] at heq
  set u : RiemannHypothesis.Xi.XiZeros := ⟨1 / 2 + (γ : ℂ) * Complex.I, xi_half_add_eq_zero hγ⟩
  have hterm : ∀ ρ : RiemannHypothesis.Xi.XiZeros, (RiemannHypothesis.Xi.xiDivisor ρ.val : ℝ) *
      (RiemannHypothesis.ExplicitFormulaWindows.zeroTransform g ρ.val).re =
      (RiemannHypothesis.Xi.xiDivisor ρ.val : ℝ) * cosTransform g ρ.val.im ^ 2 :=
    fun ρ => RH.SorryFill.TowerLimitClosed.term_eq (layoutWindow hg) ρ
  have hnn : ∀ ρ : RiemannHypothesis.Xi.XiZeros, 0 ≤ (RiemannHypothesis.Xi.xiDivisor ρ.val : ℝ) *
      (RiemannHypothesis.ExplicitFormulaWindows.zeroTransform g ρ.val).re := fun ρ => by
    rw [hterm ρ]
    exact mul_nonneg (by exact_mod_cast (RiemannHypothesis.xiDivisor_pos_of_zero ρ.property).le) (sq_nonneg _)
  have hle := hsum.le_tsum u (fun ρ _ => hnn ρ)
  rw [← heq, hterm u] at hle
  have him : u.val.im = γ := by simp [u]
  rw [him] at hle
  have hm : (1 : ℝ) ≤ (RiemannHypothesis.Xi.xiDivisor u.val : ℝ) := by
    exact_mod_cast (RiemannHypothesis.xiDivisor_pos_of_zero u.property)
  nlinarith [sq_nonneg (cosTransform g γ)]

/-- **No state below the vacuum.** With RH the Weil form is `≥ 0` on every window of every level `x > 1`. -/
theorem weilForm_nonneg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : 0 ≤ weilForm x g := by
  obtain ⟨hsum, heq⟩ := RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx g (layoutWindow hg)
  rw [layout_weilForm] at heq
  rw [heq]
  refine tsum_nonneg fun ρ => ?_
  rw [RH.SorryFill.TowerLimitClosed.term_eq (layoutWindow hg) ρ, layout_cosTransform]
  exact mul_nonneg (by exact_mod_cast (RiemannHypothesis.xiDivisor_pos_of_zero ρ.property).le) (sq_nonneg _)

/-- **The bottom is `≥ 0`** at every level `x > 1`. -/
theorem bottom_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ RH.GroundExists.bottom x := by
  obtain ⟨g₀, hg₀, hg₀1⟩ := RH.GroundExists.exists_unit_window hx
  refine le_csInf ⟨_, g₀, hg₀, hg₀1, rfl⟩ ?_
  rintro r ⟨g, hg, -, rfl⟩
  exact weilForm_nonneg hx hg

/-- **The bottom does not rise with the box**: for `1 < y ≤ x`, `bottom x ≤ bottom y`. A lower bound at level `x` is one
at every lower level (`RH.Connections.NullWindow.lowerAt_mono`). -/
theorem bottom_antitone {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    RH.GroundExists.bottom x ≤ RH.GroundExists.bottom y := by
  have hlow := RH.Connections.NullWindow.lowerAt_mono hy hyx (RH.GroundExists.lowerAt_bottom x)
  obtain ⟨g₀, hg₀, hg₀1⟩ := RH.GroundExists.exists_unit_window hy
  refine le_csInf ⟨_, g₀, hg₀, hg₀1, rfl⟩ ?_
  rintro r ⟨g, hg, hg1, rfl⟩
  simpa [hg1] using hlow g hg

end RH.WeilGap
