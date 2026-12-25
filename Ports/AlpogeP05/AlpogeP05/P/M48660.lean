module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M48660.lean`, readable `P/ResidueGeometry/FiltrationSystems/SpanGtIndicatorIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M30832  -- PORT: their `P.M30832`
public import AlpogeP05.P.M63145  -- PORT: their `P.M63145`
import AlpogeP05.P.M95866  -- PORT: their `P.M95866`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace w357961.w560388
open w080701 w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

private theorem w802178 {L : Type} [w694147 L] {y : w560912 L} {c : ℝ≥0} (h : y.v008408 = gaussianReal 0 c) :
    v645707 y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [v645707, w560912.w748461, h, var, Real.toNNReal_coe]

theorem w417007 (D : v873289 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p}
    (hE : w369767 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, w485894 p (γ α)) :
    v645707 (w381257 Finset.univ fun α => D.w173384 (γ α) (E α)) := by
  have w987722 : IsProbabilityMeasure (D.w228578 γ E).v008408 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((w560912.w501527 _).trans W.mass)⟩
  exact w802178 (y := D.w228578 γ E) (w427681
    (c := ⟨∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((w560912.w292617 _).integrable one_le_two) fun _ _ _ h => w541537 D hγ hE hp h)

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
