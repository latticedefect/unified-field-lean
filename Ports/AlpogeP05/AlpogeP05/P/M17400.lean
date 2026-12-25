module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M17400.lean`, readable `P/Framework/PointHyperplaneModels/ProjectiveLineConfigurations/FinitePlaceLeInfinitePlace.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M30052  -- PORT: their `P.M30052`
import AlpogeP05.P.M62479  -- PORT: their `P.M62479`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w209440.v388482 (P : w209440 p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * (w418327 P.c.z P.c.R + ∑ j, ∑ a, w418327 (P.z j a) P.c.R) -
      p * (w287016 P.c.z P.c.R + ∑ j, ∑ a, w287016 (P.z j a) P.c.R) +
      (∑ j, w287016 (P.w006783 j) ((p + 1) * P.c.R) + ∑ a, ∑ b, w287016 (P.w479898 a b) ((p + 1) * P.c.R)) ≤
    w322504.w553964 (P.E n) := by
  let z : w097391.v084879 p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, w327685 (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (w252820 p fun t => z (w097391.w101917 (.inl j) t)) = w786367 P.c.z P.z j := fun j =>
    congrArg (w252820 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (w252820 p fun t => z (w097391.w101917 (.inr (a, b)) t)) = w159905 P.z a b := fun a b =>
    congrArg (w252820 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [w097391.v388482 hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
