import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSupport
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOffsets

set_option autoImplicit false
set_option maxHeartbeats 260000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L]

def Near (r : ℕ) (x y : LatticeSite L) : Prop := ∀ d, lag (x d) (y d) ≤ r

instance (r : ℕ) (x y : LatticeSite L) : Decidable (Near r x y) := by
  unfold Near
  infer_instance

/-- Begin with the source links themselves. At each positive radius include
all links based in a periodic coordinate box about at least one source. -/
def collar (A : Finset (Link L)) (r : ℕ) : Finset (Link L) :=
  if r = 0 then A else Finset.univ.filter fun k => ∃ a ∈ A, Near r a.1 k.1

theorem collar_zero (A : Finset (Link L)) : collar A 0 = A := by simp [collar]

theorem collar_pos {A : Finset (Link L)} {r : ℕ} (hr : 0 < r) (k : Link L) :
    k ∈ collar A r ↔ ∃ a ∈ A, Near r a.1 k.1 := by simp [collar, hr.ne']

theorem source_sub (A : Finset (Link L)) (r : ℕ) : A ⊆ collar A r := by
  by_cases h : r = 0
  · simp [h, collar_zero]
  intro k hk
  exact (collar_pos (Nat.pos_of_ne_zero h) k).mpr ⟨k,hk,fun _ => by simp [lag]⟩

theorem seed_of_mem {A : Finset (Link L)} {r : ℕ} {k : Link L} (hk : k ∈ collar A r) :
    ∃ a ∈ A, Near r a.1 k.1 := by
  by_cases hr : r = 0
  · rw [hr, collar_zero] at hk
    exact ⟨k,hk,fun _ => by simp [lag]⟩
  exact (collar_pos (Nat.pos_of_ne_zero hr) k).mp hk

theorem collar_mono (A : Finset (Link L)) {r u : ℕ} (h : r ≤ u) :
    collar A r ⊆ collar A u := by
  rcases h.eq_or_lt with e|hl
  · rw [e]
  intro k hk
  obtain ⟨a,ha,hn⟩ := seed_of_mem hk
  exact (collar_pos (by omega : 0 < u) k).mpr ⟨a,ha,fun d => (hn d).trans h⟩

omit [NeZero L] in
private theorem base_coord {x : LatticeSite L} {a b : Fin 4} {k : Link L}
    (hk : k ∈ plaqLinks x a b) (d : Fin 4) :
    k.1 d = x d ∨ k.1 d = x d + 1 := by
  have he (j : Fin 4) : latticeShift x j d = x d ∨ latticeShift x j d = x d + 1 := by
    by_cases hd : d = j
    · simp [latticeShift, hd]
    · simp [latticeShift, Pi.single_eq_of_ne hd]
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact he a
  · exact he b
  · exact Or.inl rfl

theorem face_thickening {A : Finset (Link L)} {r u : ℕ} (h : r < u)
    {x : LatticeSite L} {a b : Fin 4} {k : Link L} (hk : k ∈ collar A r)
    (hp : k ∈ plaqLinks x a b) : plaqLinks x a b ⊆ collar A u := by
  obtain ⟨p,ha,hn⟩ := seed_of_mem hk
  intro j hj
  refine (collar_pos (by omega : 0 < u) j).mpr ⟨p,ha,?_⟩
  intro d
  have hd := hn d
  obtain ⟨h1,h2,_⟩ := cyclic_offsets (p.1 d) (x d)
  rcases base_coord hp d with hx|hx <;> rw [hx] at hd <;>
    rcases base_coord hj d with hy|hy <;> rw [hy] <;> omega

theorem collar_disjoint (A : Finset (Link L)) {r u : ℕ} (h : r ≠ u) :
    Disjoint (boundary (collar A r)) (boundary (collar A u)) := by
  have ht {i j : ℕ} (hij : i < j) :
      Disjoint (boundary (collar A i)) (boundary (collar A j)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,a,b⟩ hi hj
    obtain ⟨k,hk,hc⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hi).2.2
    have hm : k ∈ collar A i := by simpa only [Finset.mem_compl, not_not] using hc
    exact (Finset.mem_filter.mp hj).2.1 (face_thickening hij hm hk)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ht hlt
  · exact (ht hgt).symm

end R35.Cut
