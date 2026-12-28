-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.Bounds.Basic` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: the names on the next line are made by `to_dual` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: IsLUB.isGreatest
module

public import Mathlib.Order.Bounds.Basic

@[expose] public section

open Function Set

variable {α : Type*}

section

variable [Preorder α] {s : Set α} {a : α}

-- PORT: 16edf57 (copied); its dual is `IsLUB.isGreatest`
@[to_dual]
theorem IsGLB.isLeast (h : IsGLB s a) (hmem : a ∈ s) : IsLeast s a :=
  ⟨hmem, h.left⟩

end
