import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBase

set_option autoImplicit false
set_option maxHeartbeats 200000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink YMCentre.StrongCoupling

namespace R35.Cut

variable {L : ℕ} [NeZero L]

/-- Charge a crossing face to a link of A on it. Each link has at most
six incident faces, regardless of the temporal or spatial direction. -/
theorem boundary_card (A : Finset (Link L)) : (boundary A).card ≤ 6 * A.card := by
  let f := fun k : Link L × Fin 6 => incidentPlaq k.1.1 k.1.2 k.2
  have hs : boundary A ⊆ (A ×ˢ (Finset.univ : Finset (Fin 6))).image f := by
    rintro ⟨x,a,b⟩ hp
    obtain ⟨hab,_,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨y,j⟩,hj,ha⟩ := Finset.not_subset.mp hc
    obtain ⟨r,hr⟩ := mem_incidentPlaq_of_mem_plaqLinks y x j ((faces_mem _).mp hab) hj
    have hy : (y,j) ∈ A := by simpa only [Finset.mem_compl, not_not] using ha
    exact Finset.mem_image.mpr ⟨((y,j),r), Finset.mem_product.mpr ⟨hy,Finset.mem_univ _⟩,hr.symm⟩
  apply ((Finset.card_le_card hs).trans Finset.card_image_le).trans
  simp [Finset.card_product, Nat.mul_comm]

theorem boundary_compl (A : Finset (Link L)) : boundary Aᶜ = boundary A := by
  ext p
  simp only [boundary, Finset.mem_filter, compl_compl]
  tauto

theorem boundary_min (A : Finset (Link L)) :
    (boundary A).card ≤ 6 * min A.card Aᶜ.card := by
  have hc := boundary_card Aᶜ
  rw [boundary_compl] at hc
  have hm := boundary_card A
  omega

end R35.Cut
