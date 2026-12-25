module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M66848.lean`, readable `P/Framework/FlatPrimeFunctionals/PadicTensorValuations/InlInr.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M53265  -- PORT: their `P.M53265`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset
noncomputable section
namespace w357961.v174784
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset w656522} {E : Finset ℝ}

abbrev w136502 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    (w992292 E → Fin n → w152394 ρ κ I j) → ℚ :=
  v804236 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (w158275 s I E j) n τ

def w240809 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) : w992292 E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - w514920 (s.x i) I j
  | _, _ => 0

abbrev w297801 (τ : w992292 E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev w110606 (τ : w992292 E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
