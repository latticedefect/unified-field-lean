-- PORT: declarations of Mathlib 16edf57 `Mathlib.Basic.Finite.Sigma` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: 16edf57 moved `Mathlib.Data.Finite.Sigma` to `Mathlib.Basic.Finite.Sigma`; our pin's module is the former.
module

public import Mathlib.Data.Finite.Sigma
public import Mathlib.Data.Set.Sigma
public import WeilPortMathlib.Backport.Logic.Equiv.Prod

@[expose] public section

variable {α : Type*} {β : α → Type*}

namespace Finite

-- PORT: 16edf57 (copied); its `Equiv.Set.sigma s t` (16edf57 `Mathlib.Logic.Equiv.Sigma`, the shim
-- `WeilPortMathlib.Logic.Equiv.Sigma`) is by definition `Equiv.subtypeSigmaEquivSigma`, written here instead
instance Set.finite_sigma (s : Set α) (t : (i : α) → Set (β i)) [Finite s] [∀ i, Finite (t i)] :
    Finite (s.sigma t) :=
  .of_equiv _ (Equiv.subtypeSigmaEquivSigma (p := (· ∈ s)) (q := fun i b ↦ b ∈ t i)).symm

end Finite

namespace Set

-- PORT: 16edf57 (copied)
/-- A finite sum of finite sets is finite -/
lemma Finite.sigma {s : Set α} {t : ∀ i, Set (β i)} (hs : s.Finite) (ht : ∀ i ∈ s, (t i).Finite) :
    (s.sigma t).Finite := by
  have := hs.to_subtype
  have : ∀ i : s, Finite (t i) := fun i ↦ (ht i i.2).to_subtype
  exact (Set.univ.sigma fun i : s ↦ t i).toFinite.of_equiv _ {
    toFun := fun x ↦ ⟨⟨x.1.1, x.1.2⟩, ⟨x.1.1.2, x.2.2⟩⟩
    invFun := fun x ↦ ⟨⟨⟨x.1.1, x.2.1⟩, x.1.2⟩, ⟨Set.mem_univ _, x.2.2⟩⟩
  }

end Set
