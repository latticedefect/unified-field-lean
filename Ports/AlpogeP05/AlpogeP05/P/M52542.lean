module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M52542.lean`, readable `P/Framework/PrimePowerFiltrations/GoodRuleTowers/AlgebIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M69044  -- PORT: their `P.M69044`
import AlpogeP05.P.M09112  -- PORT: their `P.M09112`
public import AlpogeP05.Backport.Convert  -- PORT: their pin's `convert`, which closes instance equalities (AlpogeP05/Backport/Convert.lean)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j} [W.IsDense]

theorem w787681.w439396 (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {q : w583508 W (j + 1)}
    (hq : O.Lift (w452652 η l) (v034202 η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • v034202 η l) (v551651 W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.w079641]
  have le : l ≤ v579514 η l := by rw [v579514]; nlinarith [h.w512593]
  refine w115140.w265756 h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.v596775 μ).1, h.w173977])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.v596775 μ).2.1 e)), smul_eq_mul, mul_zero]
theorem w787681.w125113 (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {q : w583508 W (j + 1)}
    (hq : O.Lift (w452652 η l) (v034202 η l) q) : ∃ G', O.Lift 1 (w609296 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, w369767 L →
      dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.w079641])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := w787681.w003433 h hG (fun n => O.w439396 h hG hq (one_le n)) ((w856684 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => w115140.w494525 h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, w115140.w099771 h hG (O.w439396 h hG hq hρ) hq' hL]
  exact w115140.w494525 h hρ
theorem w787681.Lift.v392561 {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G) {G' : w583508 W (j + 1)}
    (hG' : O.Lift 1 (w609296 η l) G') : w767388 D η l (j + 1) G' := by
  refine ⟨hG'.w228972, fun β E hE => hG'.v791575 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.w497475 h hG'.w228972 (by simpa using hG'.le)
      ((O.w823148 h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.v752160 h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.w305471 E hE using 1
    refine w115140.w660159 fun i hi => congrArg (D.w173384 · _) (funext fun μ => ?_)
    rw [w115140.w979702 (γ := w609296 η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.v296260 h hG hE, h.w172837.1]
    push_cast
    ring

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
