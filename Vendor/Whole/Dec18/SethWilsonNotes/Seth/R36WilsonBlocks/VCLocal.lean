import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCBands

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist
open R35.Twist.FrontBase

variable {L : ℕ}

private theorem band_step {k : ℕ} (t p q : ZMod L)
    (ht : ∃ a : ℕ, a ≤ k ∧ (t + (a : ZMod L) = p ∨ p + (a : ZMod L) = t))
    (hs : p = q ∨ p + 1 = q ∨ q + 1 = p) :
    ∃ a : ℕ, a ≤ k + 1 ∧ (t + (a : ZMod L) = q ∨ q + (a : ZMod L) = t) := by
  obtain ⟨a, ha, h⟩ := ht
  rcases hs with rfl | hu | hd
  · exact ⟨a, Nat.le_succ_of_le ha, h⟩
  · rcases h with h | h
    · refine ⟨a + 1, by omega, Or.inl ?_⟩
      rw [Nat.cast_succ, ← add_assoc, h, hu]
    · cases a with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at h
        exact ⟨1, by omega, Or.inl (by rw [Nat.cast_one, ← h, hu])⟩
      | succ j =>
        refine ⟨j, by omega, Or.inr ?_⟩
        rw [← hu, add_right_comm, add_assoc, ← Nat.cast_succ, h]
  · rcases h with h | h
    · cases a with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at h
        exact ⟨1, by omega, Or.inr (by rw [Nat.cast_one, hd, h])⟩
      | succ j =>
        refine ⟨j, by omega, Or.inl ?_⟩
        exact add_right_cancel (show t + (j : ZMod L) + 1 = q + 1 by
          rw [add_assoc, ← Nat.cast_succ, h, hd])
    · refine ⟨a + 1, by omega, Or.inr ?_⟩
      rw [Nat.cast_succ, ← add_assoc, add_right_comm, hd, h]

private theorem face_time (x : LatticeSite L) (a b : Fin 4) (e : Link L)
    (he : e ∈ plaqLinks x a b) : e.1 0 = x 0 ∨ e.1 0 = x 0 + 1 := by
  have hs (d : Fin 4) : latticeShift x d 0 = x 0 ∨ latticeShift x d 0 = x 0 + 1 := by
    by_cases hd : (0 : Fin 4) = d
    · subst d
      right
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_same]
    · left
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero]
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact hs a
  · exact hs b
  · exact Or.inl rfl

variable [NeZero L]
local notation "Ω" => LatticeConfig 2 L

private theorem front_next (S F : Finset (Link L)) (k : ℕ) (q : FaceId L) (e : Link L)
    (hq : q ∈ nearFaces (frontBand S F k)) (he : e ∈ plaqLinks q.1 q.2.1 q.2.2)
    (hes : e ∈ S) : e ∈ frontBand S F (k + 1) := by
  have hp : ∃ p ∈ frontBand S F k, p ∈ plaqLinks q.1 q.2.1 q.2.2 := by
    by_contra hn
    apply (Finset.mem_filter.mp hq).2
    intro p hp
    exact Finset.mem_compl.mpr fun h => hn ⟨p,h,hp⟩
  obtain ⟨p,hp,hface⟩ := hp
  have hs : p.1 0 = e.1 0 ∨ p.1 0 + 1 = e.1 0 ∨ e.1 0 + 1 = p.1 0 := by
    rcases face_time _ _ _ p hface with h | h <;>
      rcases face_time _ _ _ e he with g | g <;> simp [h,g]
  obtain ⟨f,hf,hband⟩ := Finset.mem_biUnion.mp hp
  refine Finset.mem_biUnion.mpr ⟨f,hf,?_⟩
  unfold timeBand at hband ⊢
  exact Finset.mem_filter.mpr ⟨hes,band_step _ _ _ (Finset.mem_filter.mp hband).2 hs⟩

theorem front_local (β : ℝ) (S F : Finset (Link L)) (k : ℕ) (X : C(Ω,ℝ))
    (hx : Supports F X) (hf : F ⊆ S) :
    let D := frontBand S F
    Supports (Sᶜ ∪ (D (k+1) \ D k)) (conditionalMean β (D k) X) := by
  intro D
  have hX : Supports (S \ D k)ᶜ X := by
    intro u v h
    refine hx u v fun e he => h e (Finset.mem_compl.mpr ?_)
    exact fun hm => (Finset.mem_sdiff.mp hm).2 (front_start S F hf k he)
  intro u v h
  apply mean_rim β (D k) (S \ D k) X hX u v
  intro e he
  apply h e
  unfold rim at he
  rcases Finset.mem_union.mp he with ho | hi
  · refine Finset.mem_union.mpr (Or.inl (Finset.mem_compl.mpr ?_))
    intro hS
    apply Finset.mem_compl.mp ho
    by_cases hk : e ∈ D k
    · exact Finset.mem_union.mpr (Or.inl hk)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hS,hk⟩))
  · obtain ⟨h₀,h₁⟩ := Finset.mem_inter.mp hi
    obtain ⟨hs,hk⟩ := Finset.mem_sdiff.mp h₀
    obtain ⟨q,hq,hface⟩ := Finset.mem_biUnion.mp h₁
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨front_next S F k q e hq hface (Finset.mem_sdiff.mp hs).1,hk⟩))

end R35.Twist
