module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M46035.lean`, readable `P/Framework/SubmoduleSystems/LatticeSystemsAndDegrees/SubmoduleSystemSInf.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M96269  -- PORT: their `P.M96269`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem w060036 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) : v747052.v968609 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem w297200 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) : v747052.v968609 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end w322504

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
