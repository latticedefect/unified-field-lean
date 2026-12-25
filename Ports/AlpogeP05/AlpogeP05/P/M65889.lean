module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M65889.lean`, readable `P/Framework/ArakelovDegreeBounds/MapDegreeDefects/EvalDistinctElim.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M56815  -- PORT: their `P.M56815`
import AlpogeP05.P.M45057  -- PORT: their `P.M45057`
import AlpogeP05.P.M93906  -- PORT: their `P.M93906`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w332342.v239660 {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.w332342 κ (flat S) a' c' X' y') (h : A.w332342 ι (w771921 S) a c X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧
      A.w332342 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := w959719.v239660 h' S rfl h

theorem w332342.w986273 (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.w332342 ι S (fun _ => α) 0 X (α * w322504.w553964 S) :=
  w959719.w986273 α _ ι rfl S

theorem w332342.v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.w332342 (κ ⊕ μ) (w550236 (w373349 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.w752167 g S ≤ X' ∧ y - w522081 g ≤ y' ∧
      A.w332342 ((ι ⊕ κ) ⊕ μ) (w550236 (w550236 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := w959719.v388986 hg hab h

end v746865
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
