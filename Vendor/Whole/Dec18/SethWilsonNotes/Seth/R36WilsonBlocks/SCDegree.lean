import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink

namespace R35.Block

variable {L : ℕ} [NeZero L]

def coface (e f : Link L) : Prop :=
  ∃ q ∈ faces L, e ∈ plaqLinks q.1 q.2.1 q.2.2 ∧ f ∈ plaqLinks q.1 q.2.1 q.2.2

theorem coface_symm {e f : Link L} (h : coface e f) : coface f e := by
  obtain ⟨q, hq, he, hf⟩ := h
  exact ⟨q, hq, hf, he⟩

private theorem four_count {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  simp

/-- For each transverse direction, allow both orders and both possible base sites. -/
theorem single_count (e : Link L) : (nearFaces {e}).card ≤ 16 := by
  let candidates (ν : Fin 4) : Finset (FaceId L) :=
    {(e.1, e.2, ν), (e.1, ν, e.2),
      (e.1 - Pi.single ν 1, e.2, ν), (e.1 - Pi.single ν 1, ν, e.2)}
  have hsub : nearFaces {e} ⊆ Finset.univ.biUnion candidates := by
    rintro ⟨x, μ, ν⟩ hq
    have he : e ∈ plaqLinks x μ ν := by
      by_contra hn
      apply (Finset.mem_filter.mp hq).2
      intro f hf
      apply Finset.mem_compl.mpr
      intro hfe
      rw [Finset.mem_singleton.mp hfe] at hf
      exact hn hf
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he
    · exact Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, by simp [candidates, he]⟩
    · exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by simp [candidates, he, latticeShift]⟩
    · exact Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, by simp [candidates, he, latticeShift]⟩
    · exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by simp [candidates, he]⟩
  refine (Finset.card_le_card hsub).trans ?_
  simpa using Finset.card_biUnion_le_card_mul Finset.univ candidates 4
    (fun _ _ => four_count _ _ _ _)

open Classical in
theorem coface_count (S : Finset (Link L)) (e : S) :
    (Finset.univ.filter (fun f : S => coface e.val f.val)).card ≤ 64 := by
  let edges (q : FaceId L) := plaqLinks q.1 q.2.1 q.2.2
  have h : (Finset.univ.filter (fun f : S => coface e.val f.val)).card ≤
      ((nearFaces {e.val}).biUnion edges).card := by
    refine Finset.card_le_card_of_injOn (fun f : S => f.val) ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro f hf
    obtain ⟨q, hq, he, hqf⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hqf⟩
    intro hs
    exact Finset.mem_compl.mp (hs he) (Finset.mem_singleton_self _)
  exact h.trans ((Finset.card_biUnion_le_card_mul _ edges 4
    (fun _ _ => four_count _ _ _ _)).trans (Nat.mul_le_mul_right 4 (single_count e.val)))

end R35.Block
