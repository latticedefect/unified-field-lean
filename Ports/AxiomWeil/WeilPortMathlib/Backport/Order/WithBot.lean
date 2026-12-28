-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.WithBot` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: the names on the next line are made by `to_dual` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: WithTop.le_coe_top
module

public import Mathlib.Order.WithBot

@[expose] public section

variable {α : Type*}

namespace WithBot

section Preorder

variable [Preorder α] {x : WithBot α}

-- PORT: 16edf57 (copied); its dual is `WithTop.le_coe_top`
@[to_dual (attr := simp) le_coe_top]
theorem coe_bot_le [OrderBot α] : (⊥ : α) ≤ x ↔ x ≠ ⊥ := by cases x <;> simp

end Preorder

end WithBot
