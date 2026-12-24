import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCollar

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L]

/-- No lattice-size factor. The source link set can be placed anywhere,
including on several rows, and the periodic boxes can self-overlap. -/
theorem collar_card (A : Finset (Link L)) (r : ℕ) :
    (collar A r).card ≤ A.card * (2*r+1)^4 * 4 := by
  let box := (A ×ˢ (Finset.univ : Finset (Fin 4 → Fin (2*r+1)))) ×ˢ (Finset.univ : Finset (Fin 4))
  let f := fun p : (Link L × (Fin 4 → Fin (2*r+1))) × Fin 4 =>
    ((fun d => p.1.1.1 d + (p.1.2 d).val - r : LatticeSite L), p.2)
  have hs : collar A r ⊆ box.image f := by
    intro k hk
    obtain ⟨a,ha,hn⟩ := seed_of_mem hk
    choose m hm using fun d => (cyclic_offsets (a.1 d) (k.1 d)).2.2 r (hn d)
    refine Finset.mem_image.mpr ⟨((a,m),k.2), ?_, Prod.ext ?_ rfl⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨ha, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · exact funext fun d => (hm d).symm
  apply ((Finset.card_le_card hs).trans Finset.card_image_le).trans
  simp [box]

def collarCost (m r : ℕ) : ℕ := if r = 0 then 6*m else 6 * (m * (2*r+1)^4 * 4)

theorem collar_boundary (A : Finset (Link L)) {m : ℕ} (hm : A.card ≤ m) (r : ℕ) :
    (boundary (collar A r)).card ≤ collarCost m r := by
  unfold collarCost
  split
  next h =>
    rw [h, collar_zero]
    exact (boundary_card _).trans (Nat.mul_le_mul_left 6 hm)
  apply (boundary_card _).trans
  exact Nat.mul_le_mul_left 6 ((collar_card A r).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)))

/-- Each positive-radius collar stays within the corresponding time slab
whenever its source links belong to the single row s. -/
theorem collar_time {A : Finset (Link L)} {s : ZMod L} (hA : ∀ k ∈ A, k.1 0 = s)
    {r : ℕ} {k : Link L} (hk : k ∈ collar A r) : lag s (k.1 0) ≤ r := by
  obtain ⟨a,ha,hn⟩ := seed_of_mem hk
  rw [← hA _ ha]
  exact hn 0

end R35.Cut
