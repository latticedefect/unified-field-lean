module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M53332.lean`, readable `P/Framework/SubmoduleSystems/L2Filtrations/StrictMonoGtStep.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M80258  -- PORT: their `P.M80258`
import AlpogeP05.P.M11502  -- PORT: their `P.M11502`
import AlpogeP05.P.M02727  -- PORT: their `P.M02727`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
theorem w878745 (x : w560912 L) : w823143 x x = 0 := w371586.w878745 x
theorem w379937 (x y : w560912 L) : w823143 x y = w823143 y x := by simp only [w823143, add_comm]
theorem w086928 (x y z : w560912 L) : w823143 x z ≤ w823143 x y + w823143 y z := w371586.w086928 x y z
theorem w942991 {x y : w560912 L} (h : w823143 x y = 0) : x = y := w371586.w942991 h
instance : MetricSpace (w560912 L) where
  dist := w823143
  dist_self := w878745
  dist_comm := w379937
  dist_triangle := w086928
  eq_of_dist_eq_zero := w942991
theorem w299754 (x y : w560912 L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 x y r + w282760 y x r)) := rfl
theorem w375710 (x y : w560912 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂w663959 x y := w616879 x y
theorem w575189 (x y : w560912 L) : Integrable (fun a => w919496.v560712 (x.step a) (y.step a)) ∧
    ∫ a, w919496.v560712 (x.step a) (y.step a) ≤ √(v296260 L) * dist x y :=
  ⟨w371586.w543354 x y, w371586.w575189 x y⟩
theorem w095859 (x : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : w560912 L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := w371586.w095859 x hε
theorem w905942 : Dense {x : w560912 L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (w095859 x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem v452909 : CompleteSpace (w560912 L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (w371586.w613138 u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem w166099 {x : ℕ → w560912 L} {y : w560912 L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => w919496.v560712 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  w371586.w166099 (tendsto_iff_dist_tendsto_zero.1 h)
end w560912

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
