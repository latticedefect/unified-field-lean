-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.WellFounded` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: the names on the next line are made by `to_dual` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: WellFoundedGT.max WellFoundedGT.le_max
module

public import Mathlib.Order.WellFounded

@[expose] public section

variable {α β : Type*}

namespace WellFounded

-- PORT: 16edf57 (copied)
/-- A minimal element of a nonempty set of a type with a well-founded `<`. -/
@[to_dual /-- A maximal element of a nonempty set of a type with a well-founded `>`. -/]
noncomputable abbrev _root_.WellFoundedLT.min [LT α] [WellFoundedLT α] (s : Set α)
    (h : s.Nonempty) : α :=
  wellFounded_lt.min s h

end WellFounded

section LinearOrder

variable [LinearOrder β]

-- PORT: 16edf57 (copied)
@[to_dual le_max]
theorem WellFoundedLT.min_le [WellFoundedLT β] {x : β} {s : Set β} (hx : x ∈ s) :
    WellFoundedLT.min s ⟨x, hx⟩ ≤ x :=
  not_lt.mp <| WellFounded.not_lt_min _ s hx

end LinearOrder
