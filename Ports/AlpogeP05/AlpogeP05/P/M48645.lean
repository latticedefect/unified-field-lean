module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M48645.lean`, readable `P/Framework/BinaryFormFiltrations/SaturatedFamilies/GradedFamily.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M19127  -- PORT: their `P.M19127`
public import AlpogeP05.P.M86677  -- PORT: their `P.M86677`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

abbrev w889322 (M : w322504.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def w889322.v813164 (a : w889322 M) : Prop := ∀ α β e, (a e).map (w271316 α β e) ≤ a (e + 1)
def w889322.v795985 (a : w889322 M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).v663963 (w271316 α β e) = a e
def w889322.w002886 (a : w889322 M) : w889322 M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).v663963 (w165934 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def v918387 (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def w889322.pull (q : ℕ) (a : w889322 M) : w889322 M := fun e => ⨅ r : Fin q, (a _).v663963 (v918387 K q r e)
end w904492
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
