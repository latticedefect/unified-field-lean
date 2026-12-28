-- PORT: declarations of Mathlib 16edf57 `Mathlib.Logic.Equiv.Prod` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace Equiv

section

open Subtype

-- PORT: 16edf57 (copied)
/-- A subtype of a `Sigma`-type defined by componentwise conditions
is equivalent to a `Sigma`-type of subtypes. -/
def subtypeSigmaEquivSigma {α} {β : α → Type*} {p : α → Prop} {q : (i : α) → β i → Prop} :
    { c : Σ i : α, β i // p c.1 ∧ q c.1 c.2 } ≃ Σ i : { a // p a }, { b // q i b } where
  toFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
  invFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩

end

end Equiv
