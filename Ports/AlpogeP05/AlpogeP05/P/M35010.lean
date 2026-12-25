module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M35010.lean`, readable `P/MetricUltralimits/QuotientAndGradedSystems/IdealBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M96896  -- PORT: their `P.M96896`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w219305
open v747052 v747052.Sub w322504
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section w599178
variable {M : v747052.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem w075339 {S : (v747052.v728589 A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (w062822 S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem v153612 (y : ι → (v747052.v728589 A B hBA).W) : ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end w599178

variable {M : w322504.{u} R} (C : M.w392143) {f : M.tov747052.w775052} (hf : ∀ j, (C.c j).v945542 f ≤ C.c j)
include hf

end w219305

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
