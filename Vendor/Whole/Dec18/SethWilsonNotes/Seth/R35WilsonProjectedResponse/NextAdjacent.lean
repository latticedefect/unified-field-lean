import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextPhysical
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextReflected
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextNeighbor

/-! The projected trace responds to one actual outgoing transverse bond. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Next

theorem adjacent_square {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (V h : SUN 2) :
    let σ := otherDir ρ i
    let A := front U x ρ σ
    let m := fun y => physicalMean β (updateLink U x σ y) x ρ V
    (6*β)^2 * halfReTr (A * h⁻¹ * V⁻¹)^2 ≤
      (factor β)^2 * (m h - m (neighbor A V h))^2 := by
  intro σ A m
  let T := fun y => staple (updateLink U x σ y) x ρ
  let j := Fin.castAdd 3 i
  have ht (y : SUN 2) : T y = Function.update (staple U x ρ) j (A * y⁻¹) :=
    adjacent_staples hL U x ρ i y
  have hcoord : T h j = A * h⁻¹ := by rw [ht, Function.update_self]
  have hr : T (neighbor A V h) = reflected V (T h) j := by
    rw [ht, neighbor_coord, reflected, hcoord, ht, Function.update_idem]
  have hm (y : SUN 2) : m y = mean V (tilt β (T y)) := physicalMean_eq hL β _ x ρ V
  rw [hm, hm, hr, ← hcoord]
  exact reflected_square β (T h) V j

end R35.Next
