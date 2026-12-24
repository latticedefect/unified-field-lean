import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeWalk

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "G" => SUN 2

/-- Spatial boundary path for each valid edge. Unused indices carry identity. -/
def z (U : LatticeConfig 2 L) (x : LatticeSite L) (e : E) : G :=
  if e ∈ oct then opposite U x (left e).1.castSucc (right e).1.castSucc (left e).2 (right e).2
  else 1

theorem continuous_walk (x : LatticeSite L) (i : Fin 4) (b : Bool) :
    Continuous (fun U : LatticeConfig 2 L => walk U x i b) := by
  have hc (y : LatticeSite L) : Continuous (fun U : LatticeConfig 2 L => U y i) :=
    (continuous_apply i).comp (continuous_apply y)
  cases b
  · exact hc x
  · exact (hc (shiftBack x i)).inv

theorem continuous_z (x : LatticeSite L) : Continuous (fun U : LatticeConfig 2 L => z U x) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ oct
  · simp only [z, if_pos he, opposite]
    exact (continuous_walk _ _ _).mul (continuous_walk _ _ _).inv
  · simp only [z, if_neg he]
    exact continuous_const

theorem z_refill (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) {e : E} (he : e ∈ oct) : z (refill U x g) x e = z U x e := by
  have h : (left e).1.castSucc < (right e).1.castSucc := (mem_oct e).mp he
  rw [z, z, if_pos he, if_pos he, opposite_refill hL U x g h.ne]

theorem z_refill_eq (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) : z (refill U x g) x = z U x := by
  funext e
  by_cases he : e ∈ oct
  · exact z_refill hL U x g he
  · simp [z, he]

theorem incident_trace (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) {e : E} (he : e ∈ oct) :
    halfReTr (hol (refill U x g) (incident x e)) =
      halfReTr (g (left e) * z U x e * (g (right e))⁻¹) := by
  rw [incident, walk_trace, walk_spoke hL U x g (left e), walk_spoke hL U x g (right e),
    ← z_refill hL U x g he, z, if_pos he]

theorem incident_D (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L)
    (g : V → G) {e : E} (he : e ∈ oct) :
    Triangle.D β (hol (refill U x g) (incident x e)) =
      Triangle.D β (g (left e) * z U x e * (g (right e))⁻¹) := by
  rw [Triangle.D, Triangle.D, plaqWeight, plaqWeight, incident_trace hL U x g he]

end R35.Spokes
