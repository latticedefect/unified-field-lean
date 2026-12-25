module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M82057.lean`, readable `P/ResidueGeometry/GroupActionModules/SubfieldSubmoduleCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M24690  -- PORT: their `P.M24690`
public import AlpogeP05.P.M54925  -- PORT: their `P.M54925`
import AlpogeP05.P.M11445  -- PORT: their `P.M11445`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def w871531 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (w702044 p)ˣ) : Ω.F :=
  w287216 ((X.w110838 a).tor p D t)⁻¹ • X.ζ (w353116 i a b s)
def w069849 (i a b : ℕ) : Prop :=
  w249114 p (ι := {q : (w702044 p)ˣ × (w702044 p)ˣ // (q.1 : w702044 p) + q.2 = 1})
    (fun D q => X.a (w519805 a (v663444 b)) • X.w871531 i a b (-1) D q.1.1) fun D q => X.w871531 i a b 1 D q.1.2

theorem w956676 {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.w631435 (Finsupp.single a 1) (w353116 0 a b s) := by
  obtain ⟨u, rfl⟩ := hs
  have one : X.w631435 (Finsupp.single a 1) (w353116 0 a b 1) := ⟨1, .of_forall fun D _ => w912045.w331568 X h D⟩
  have w043798 := one.map (w296183 u b _) (.inl (w912045.w721190 0 1))
  rwa [w912045.w839345 h, one_mul] at w043798
theorem w175956 {a b : ℕ} (h : a ≠ b) : X.w069849 0 a b :=
  ⟨6, .of_forall fun D q => w912045.w370752 X h D q.2⟩
end w248723

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
