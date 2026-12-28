-- PORT: declarations of Mathlib 16edf57 `Mathlib.Basic.Logic.Basic` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: 16edf57 moved `Mathlib.Logic.Basic` to `Mathlib.Basic.Logic.Basic`; our pin's module is the former.
module

public import Mathlib.Logic.Basic

@[expose] public section

variable {α : Sort*}

-- PORT: 16edf57 (copied)
theorem Subtype.subsingleton_iff {p : α → Prop} :
    Subsingleton (Subtype p) ↔ ∀ a b, p a → p b → a = b :=
  ⟨fun _ a b ha hb ↦ congr_arg val (Subsingleton.elim ⟨a, ha⟩ ⟨b, hb⟩),
   fun h ↦ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (h a b ha hb)⟩⟩
