module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M01155.lean`, readable `P/GaussianGeometryMethod/UltralimitSequences/DistNonnegLeOfForallPosLeAddLe.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M26283  -- PORT: their `P.M26283`
public import AlpogeP05.P.M53224  -- PORT: their `P.M53224`
import AlpogeP05.P.M13140  -- PORT: their `P.M13140`
import AlpogeP05.P.M96906  -- PORT: their `P.M96906`
public import AlpogeP05.Backport.GCongr  -- PORT: their pin's `gcongr` attribute on `Nat.pow_le_pow_right` (AlpogeP05/Backport/GCongr.lean)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c) {σ : Type} [Fintype σ]

theorem w449361 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.tow678855.v001272, τ.bound ≤ ε ∧
      ∀ x, w530770 x (W.K Z (w308083 o t)) - ε * w225675 x ≤ τ.w464261 x := by
  set M := w225675 (W.K Z (w308083 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, w573381, hv₁, hv₂⟩ := w261963.w481041 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, w197232, w464261⟩ := w261963.w755088 W h o ht (e := ε / 4) (by positivity) w573381
  refine ⟨τ, ?_, fun x => le_trans ?_ (w464261 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [w678855.v001272.bound, w197232]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact w261963.w401384 τ.m.cast_nonneg w573381 count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem w616899 {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α))
    (x : W.X) : w530770 x (W.K Z (w308083 o t)) ≤ W.D x := by
  have hx : 0 ≤ w225675 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, w464261⟩ := W.w449361 h o ht (ε := δ / (2 * w225675 x + 1)) (by positivity)
  have small : δ / (2 * w225675 x + 1) * (2 * w225675 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.w343230 τ x, w464261 x, mul_le_mul_of_nonneg_right bound hx]

end w370565
end w357961.w075803

end AlpogeP05  -- PORT: see the namespace line
