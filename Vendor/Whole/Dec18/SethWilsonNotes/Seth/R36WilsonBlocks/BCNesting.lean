import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCJoin

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Consecutive triples start two sites apart and share one endpoint. -/
def squeeze (K : ℕ → Submodule ℝ E) (i : ℕ) : Submodule ℝ E :=
  (K (2*i) ⊓ K (2*i+1)) ⊓ K (2*i+2)

/-- A periodic family indexed on the natural numbers, with separation
checked along both arcs of the cycle. -/
structure Strip (K : ℕ → Submodule ℝ E) (n : ℕ) (c : ℝ) : Prop where
  closed : ∀ i, IsClosed (K i : Set E)
  periodic : ∀ i, K (i+n) = K i
  adjacent : ∀ i, Edge (K i) (K (i+1)) c
  far : ∀ i j : ℕ, i+2 ≤ j → j+2 ≤ i+n → Red (K i) (K j)

/-- Passing to triples halves the period and multiplies the lower bound
on the parameter δ by four. -/
theorem Strip.squeeze_step {K : ℕ → Submodule ℝ E} {n : ℕ} {δ : ℝ}
    (s : Strip K (2*n) (stepC δ)) (hn : 8 ≤ n) (hd : 0 ≤ δ) :
    Strip (squeeze K) n (stepC (4*δ)) := by
  have hs (i : ℕ) : IsClosed (squeeze K i : Set E) :=
    ((s.closed (2*i)).inter (s.closed (2*i+1))).inter (s.closed (2*i+2))
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i
    unfold squeeze
    rw [show 2*(i+n)+2 = 2*i+2 + 2*n by omega,
      show 2*(i+n)+1 = 2*i+1 + 2*n by omega,
      show 2*(i+n) = 2*i + 2*n by omega,
      s.periodic (2*i), s.periodic (2*i+1), s.periodic (2*i+2)]
  · intro i
    unfold squeeze
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact (edge_five (stepC_nonneg hd) (stepC_le hd)
      (s.closed (2*i)) (s.closed (2*i+1)) (s.closed (2*i+2))
      (s.closed (2*i+3)) (s.closed (2*i+4))
      (s.adjacent (2*i)) (s.adjacent (2*i+1)) (s.adjacent (2*i+2)) (s.adjacent (2*i+3))
      (s.far (2*i) (2*i+2) (by omega) (by omega))
      (s.far (2*i) (2*i+3) (by omega) (by omega))
      (s.far (2*i) (2*i+4) (by omega) (by omega))
      (s.far (2*i+1) (2*i+3) (by omega) (by omega))
      (s.far (2*i+1) (2*i+4) (by omega) (by omega))
      (s.far (2*i+2) (2*i+4) (by omega) (by omega))).mono (next_step_le hd)
  · intro i j hij hji
    have row (r : ℕ) (hl : 2*i ≤ r) (hr : r ≤ 2*i+2) : Red (squeeze K j) (K r) := by
      refine Red.reverse ?_ (s.closed r)
      exact ((s.far r (2*j) (by omega) (by omega)).both
        (s.far r (2*j+1) (by omega) (by omega))).both
          (s.far r (2*j+2) (by omega) (by omega))
    refine Red.reverse ?_ (hs j)
    exact ((row (2*i) (by omega) (by omega)).both
      (row (2*i+1) (by omega) (by omega))).both
        (row (2*i+2) (by omega) (by omega))

end R35.Block
