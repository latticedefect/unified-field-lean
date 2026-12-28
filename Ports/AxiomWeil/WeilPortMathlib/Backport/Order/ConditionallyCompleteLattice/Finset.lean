-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.ConditionallyCompleteLattice.Finset` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: the names on the next line are made by `to_dual` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: Set.Nonempty.isLeast_csInf
module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import WeilPortMathlib.Backport.Order.Bounds.Basic

@[expose] public section

open Set

variable {α : Type*}

section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder α]

-- PORT: 16edf57 (copied)
attribute [to_dual existing] Set.Nonempty.csSup_mem

-- PORT: 16edf57 (copied)
@[to_dual]
theorem Set.Nonempty.isGreatest_csSup {s : Set α} (h : s.Nonempty) (hs : s.Finite) :
    IsGreatest s (sSup s) :=
  (isLUB_csSup h hs.bddAbove).isGreatest (csSup_mem h hs)

end ConditionallyCompleteLinearOrder
