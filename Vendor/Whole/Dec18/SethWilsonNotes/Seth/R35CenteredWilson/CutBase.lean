import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeLaw

set_option autoImplicit false

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ}

def Supports (A : Finset (Link L)) (F : LatticeConfig 2 L → ℝ) : Prop :=
  ∀ U V, (∀ k ∈ A, U k.1 k.2 = V k.1 k.2) → F U = F V

def boundary [NeZero L] (A : Finset (Link L)) : Finset (FaceId L) :=
  (faces L).filter fun p => ¬ (plaqLinks p.1 p.2.1 p.2.2 ⊆ A) ∧
    ¬ (plaqLinks p.1 p.2.1 p.2.2 ⊆ Aᶜ)

end R35.Cut
