import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Block

variable {n h : ℕ} [NeZero (n*h)]

def mask (d : Fin 4) (i : Fin n) : Finset (Link (n*h)) :=
  by
    classical
    exact Finset.univ.filter (fun k => Hits h i (k.1 d))

theorem mem_mask (d : Fin 4) (i : Fin n) (k : Link (n*h)) :
    k ∈ mask (h := h) d i ↔ Hits h i (k.1 d) := by
  classical
  simp [mask]

theorem exterior_iff (d : Fin 4) (i : Fin n) (F : C(LatticeConfig 2 (n*h), ℝ)) :
    ExteriorFn d i F ↔ Supports (mask (h := h) d i)ᶜ F := by
  constructor
  · intro hf U V he
    apply hf
    intro z hz
    funext a
    exact he (z,a) (Finset.mem_compl.mpr (fun hx => hz ((mem_mask _ _ _).mp hx)))
  · intro hf U V he
    apply hf
    intro k hk
    exact congrFun (he k.1 (fun hx => Finset.mem_compl.mp hk ((mem_mask _ _ _).mpr hx))) k.2

end R35.Block
