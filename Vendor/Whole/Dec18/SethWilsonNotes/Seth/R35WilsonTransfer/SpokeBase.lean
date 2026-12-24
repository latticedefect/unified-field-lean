import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleCollapse

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.StrongCoupling

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

abbrev FaceId (L : ℕ) := LatticeSite L × Fin 4 × Fin 4

def faces (L : ℕ) [NeZero L] : Finset (FaceId L) :=
  Finset.univ.filter (fun p => p.2.1 < p.2.2)

variable {L : ℕ}

def hol (U : LatticeConfig 2 L) (p : FaceId L) : G :=
  plaquetteHolonomy U p.1 p.2.1 p.2.2

/-- Orient each of the six spatial links away from x. -/
def spoke (U : LatticeConfig 2 L) (x : LatticeSite L) (v : V) : G :=
  if v.2 then (U (shiftBack x v.1.castSucc) v.1.castSucc)⁻¹ else U x v.1.castSucc

/-- Replace the actual six links in the periodic configuration. Direction 3
is temporal and all temporal links remain unchanged. -/
def refill (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → G) : LatticeConfig 2 L :=
  fun y ρ => if h : ρ.val < 3 then
    if y = x then g (⟨ρ.val,h⟩,false) else
    if y = shiftBack x ρ then (g (⟨ρ.val,h⟩,true))⁻¹ else U y ρ
    else U y ρ

theorem refill_pos (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → G) (i : Axis) :
    refill U x g x i.castSucc = g (i,false) := by
  simp [refill, i.isLt]

theorem refill_neg (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) (i : Axis) :
    refill U x g (shiftBack x i.castSucc) i.castSucc = (g (i,true))⁻¹ := by
  simp [refill, i.isLt, shiftBack_ne_self hL]

theorem refill_out (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → G)
    (y : LatticeSite L) (ρ : Fin 4) (h : y ≠ x) (h' : y ≠ shiftBack x ρ) :
    refill U x g y ρ = U y ρ := by
  simp [refill, h, h']

theorem refill_time (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → G)
    (y : LatticeSite L) : refill U x g y 3 = U y 3 := by
  simp [refill]

theorem spoke_refill (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) : spoke (refill U x g) x = g := by
  funext v
  rcases v with ⟨i,b⟩
  cases b <;> simp [spoke, refill_pos, refill_neg hL]

theorem refill_refill (U : LatticeConfig 2 L) (x : LatticeSite L) (g k : V → G) :
    refill (refill U x g) x k = refill U x k := by
  funext y ρ
  unfold refill
  split_ifs <;> rfl

theorem continuous_refill (x : LatticeSite L) :
    Continuous (fun p : LatticeConfig 2 L × (V → G) => refill p.1 x p.2) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro ρ
  unfold refill
  split_ifs
  · exact (continuous_apply _).comp continuous_snd
  · exact ((continuous_apply _).comp continuous_snd).inv
  all_goals exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)

end R35.Spokes
