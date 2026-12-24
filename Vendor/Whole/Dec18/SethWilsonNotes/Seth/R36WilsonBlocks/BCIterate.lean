import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRefresh

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink R35.Cut R35.Spokes

namespace R35.Block

variable {L : ℕ} [NeZero L]

/-- Refreshing a block removes each of its links from the support. -/
private theorem refresh_drops {s A : Finset (Link L)} {a : Link L}
    (ha : a ∈ A) {F : C(LatticeConfig 2 L, ℝ)} (hs : Supports (insert a s) F) :
    Supports s (refresh A F) := by
  intro x y hxy
  change (∫ u, F (splice A x u) ∂latticeHaar 2 L) =
    ∫ u, F (splice A y u) ∂latticeHaar 2 L
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply hs
  rintro ⟨z, d⟩ hk
  by_cases hm : (z, d) ∈ A
  · simp only [splice, if_pos hm]
  · have hk' : (z, d) ∈ s :=
      (Finset.mem_insert.mp hk).resolve_left (fun he => hm (he.symm ▸ ha))
    simpa only [splice, if_neg hm] using hxy (z, d) hk'

/-- Invariance under refreshes covering all links annihilates every Haar-centered
observable. The blocks may overlap and the functional need not be linear. -/
theorem refresh_cover_zero {ι : Type*} (A : ι → Finset (Link L))
    (hcover : ∀ k : Link L, ∃ i, k ∈ A i) (P : C(LatticeConfig 2 L, ℝ) → ℝ)
    (hzero : P 0 = 0) (hinv : ∀ i F, P F = P (refresh (A i) F))
    (F : C(LatticeConfig 2 L, ℝ)) (hF : (∫ x, F x ∂latticeHaar 2 L) = 0) :
    P F = 0 := by
  have go (s : Finset (Link L)) : ∀ G : C(LatticeConfig 2 L, ℝ),
      Supports s G → (∫ x, G x ∂latticeHaar 2 L) = 0 → P G = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro G hs hg
      have hz : G = 0 := by
        apply ContinuousMap.ext
        intro x
        change G x = 0
        calc
          G x = ∫ _y : LatticeConfig 2 L, G x ∂latticeHaar 2 L := by
            rw [integral_const, probReal_univ, one_smul]
          _ = ∫ y, G y ∂latticeHaar 2 L :=
            integral_congr_ae (ae_of_all _ fun y => hs x y (by simp))
          _ = 0 := hg
      rw [hz, hzero]
    | @insert a s _ ih =>
      intro G hs hg
      obtain ⟨i, hi⟩ := hcover a
      rw [hinv i G]
      exact ih (refresh (A i) G) (refresh_drops hi hs) ((refresh_haar (A i) G).trans hg)
  refine go Finset.univ F ?_ hF
  intro x y he
  exact congrArg F (funext fun z => funext fun d => he (z, d) (Finset.mem_univ _))

end R35.Block
