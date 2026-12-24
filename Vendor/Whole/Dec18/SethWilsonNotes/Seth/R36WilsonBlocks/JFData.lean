import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Changing only links of s leaves F fixed. -/
def Avoids {α : Type} (s : Finset (Link L)) (F : Ω → α) : Prop :=
  ∀ u v : Ω, (∀ e : Link L, e ∉ s → u e.1 e.2 = v e.1 e.2) → F u = F v

/-- A designated straight run followed by a return transport. -/
structure Route (L : ℕ) [NeZero L] where
  z : LatticeSite L
  t : ℕ
  m : ℕ
  R : C(LatticeConfig 2 L, SUN 2)

def Route.links (a : Route L) : Finset (Link L) := runLinks a.z a.t a.m
def Route.value (a : Route L) : C(Ω, SUN 2) := transport a.z a.t a.m a.R

variable {ι : Type}

/-- No factorization of the measure or disjointness of returns is required. -/
structure Valid (S : Finset (Link L)) (a : ι → Route L) : Prop where
  lo : ∀ i, 4 ≤ (a i).m
  hi : ∀ i, (a i).m ≤ L
  free : ∀ i, (a i).links ⊆ S
  ret : ∀ i, Avoids (a i).links (a i).R
  other : ∀ i j, j ≠ i → Avoids (a i).links (a j).value

def pack (a : ι → Route L) : C(Ω, ι → SUN 2) :=
  ⟨fun u i => (a i).value u, continuous_pi fun i => (a i).value.continuous⟩

end R35.Twist
