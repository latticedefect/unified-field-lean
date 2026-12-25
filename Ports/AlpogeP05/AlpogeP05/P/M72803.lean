module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M72803.lean`, readable `P/Framework/SubmoduleSystems/L2Filtrations/IsClosedBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M53332  -- PORT: their `P.M53332`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912.w927665
variable {L : Type*} [w694147 L]
open w919496

theorem w478441 (x : w560912 L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, v560712 (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have w700060 := w694147.w213685 dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at w700060
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := w700060.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := w472769 (x.anti h₁.le)
  rw [w217093 (x.anti h₂.le)]
  linarith

theorem w521216 {S : Set L} (hS : v510590 S ⊆ S) : IsClosed {x : w560912 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := w166099 lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [w640794]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, w305471⟩ := w478441 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, w305471⟩

theorem v826455 : IsClosed {p : w560912 L × w560912 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, w985927⟩ := w166099 lim.fst_nhds
  obtain ⟨m, hm, w515925⟩ := w166099 (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [w985927, w515925] with a h₁ h₂
    exact w313745 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact w454414 (Measure.dense_of_ae le) fun _ h => h

end w560912.w927665
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
