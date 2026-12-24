import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXFaces

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist
variable {L : ℕ} [NeZero L]

theorem exterior_faces {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (p : FaceId (n*h)) (hp : p ∈ faces (n*h) \ tiled (origin (n*h)) (3*h)) :
    contribution (slab (3*h)) p = 0 ∨
    (p.2.2 ≠ 2 ∧ plaqLinks p.1 p.2.1 p.2.2 ⊆
      (mask (h:=h) 0 i ∪ mask (h:=h) 0 j)ᶜ) := by
  obtain ⟨v,d,e⟩ := p
  have hd : d < e := (faces_mem _).mp (Finset.mem_sdiff.mp hp).1
  by_cases he : 2 ≤ e
  · left
    change 1 - halfReTr (plaquetteHolonomy (slab (3*h)) v d e) = 0
    rw [slab_plaquette, other_curl _ _ d e hd he, diagU_cos, Real.cos_zero, sub_self]
  have hd' : d = 0 := by omega
  have he' : e = 1 := by omega
  subst d e
  right
  refine ⟨(by decide : (1:Fin 4) ≠ 2), ?_⟩
  have ht : 3*h ≤ clock v := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2
      (covered _ v (by simp [origin]) (by simp [origin]) h)
  have hnex : clock (latticeShift v 1) = clock v := by
    simp [clock, latticeShift]
  have hroll := rollover v
  unfold clock at ht hnex hroll
  intro k hk
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hk
  rw [Finset.mem_compl]
  rcases hk with rfl | rfl | rfl | rfl
  all_goals
    rw [free_time hn hh i j hi hj]
    omega

theorem field_trial {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) :
    Trial (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) (boundary (3*h))
      (origin (n*h)) (3*h) (slab (3*h)) := by
  have hsize := Nat.mul_le_mul_right h hn
  have hn' : 3*h < n*h := by omega
  have hb (v) (hv : v ∈ bundle (origin (n*h))) : v 0 = -1 ∧ v 1 = 0 := by
    simpa [origin] using (Finset.mem_filter.mp hv).2
  unfold Trial
  rw [splice_slab hn hh i j hi hj]
  refine ⟨fun v hv => boundary_loops (by omega) hn' v (hb v hv).1 (hb v hv).2,
    boundary_marker _ _ (by simp [pt,origin]),
    fun v hv => (slab_budget hn' v (hb v hv).1 (hb v hv).2).le,
    exterior_faces hn hh i j hi hj⟩

/-- For any fixed periodic box and any fixed coefficient below one,
the centered test fails for all sufficiently large inverse coupling. -/
theorem fixed_obstruction {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β n h c := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  refine trial_obstruction hn hh i j rfl rfl (boundary (3*h)) (origin (n*h))
    (by simp [origin]) rot ?_ _ (field_trial hn hh i j rfl rfl) hc hc'
  simpa [origin] using turned (L := n*h) (3*h)

/-- The cold threshold here may depend on n and h but is independent
of both parameters in the family of coefficients used by pinned_stride. -/
theorem fixed_threshold {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h) :
    ∀ᶠ β : ℝ in atTop, ∀ (δ : ℝ), 0 ≤ δ → ∀ r : ℕ,
      ¬ PinnedTest 0 β n h (stepC (δ/4^r)) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  refine trial_threshold hn hh i j rfl rfl (boundary (3*h)) (origin (n*h))
    (by simp [origin]) rot ?_ _ (field_trial hn hh i j rfl rfl)
  simpa [origin] using turned (L := n*h) (3*h)

end R35.Twist
