module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M27339.lean`, readable `P/Framework/FlatPrimeFunctionals/UltrafilterLimits/ExistsPrimeFunctionalsOfFlatRealization.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M13825  -- PORT: their `P.M13825`
public import AlpogeP05.P.M79771  -- PORT: their `P.M79771`
public import AlpogeP05.P.M96901  -- PORT: their `P.M96901`
public import AlpogeP05.P.M10205  -- PORT: their `P.M10205`
public import AlpogeP05.P.M77502  -- PORT: their `P.M77502`
public import AlpogeP05.P.M71855  -- PORT: their `P.M71855`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

theorem w994856 (C : w039973) (Z : w525525 C.F) : ∃ Δ, w988133 w142571.v887503 (w445076 Z.F) Δ := by
  refine w903411 _ fun I E P hP => ?_
  refine w872582 I E _ (Z.w081485 I E) (Z.w084032 I E) P hP (w138705 C Z I E) (fun ℓ hℓ => ?_)
    (w017852 C Z P hP)
  have hp := hP ℓ hℓ
  rw [w598168 C hp Z]
  set Φ := w765970 C hp Z I E
  exact ⟨⟨Φ.w831427, Φ.w306512, Φ.w295186 hp.ne_zero (w599033 C hp), Φ.w841094, Φ.w104765, Φ.w141163,
    Φ.w213170 Z⟩, Φ.w011492, Φ.w099710⟩

theorem w666273 (C : w039973) (Z : w525525 C.F) : w016441 :=
  let ⟨Δ, hΔ⟩ := w994856 C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem v452872 (C : w039973) : w016441 :=
  let ⟨Z⟩ := w786512 C.F (C.w475112 _ C.mem)
  w666273 C Z

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
