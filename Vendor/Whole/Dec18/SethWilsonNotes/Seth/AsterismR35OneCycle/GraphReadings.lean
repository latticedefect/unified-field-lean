import Mathlib

set_option autoImplicit false

namespace R35

noncomputable section

/-- One `get_sq` call from 46B with both sides nonempty and no selected
cross-edge. The order is total, A34, Ain ∪ A34, Aout ∪ A34. -/
structure GraphSlice where
  eTot : ℝ
  e34 : ℝ
  eIn : ℝ
  eOut : ℝ

structure GraphReadings where
  j0 : GraphSlice
  j12 : GraphSlice
  j1 : GraphSlice
  gross : GraphSlice

/-- Positions 0, 1, 2, 3 from the Python tuples in that order. -/
structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Quad.off (q : Quad) : ℝ := q.b + q.c + q.d

def Quad.Nonneg (q : Quad) : Prop := 0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ 0 ≤ q.d

theorem Quad.Nonneg.off {q : Quad} (h : q.Nonneg) : 0 ≤ q.off :=
  add_nonneg (add_nonneg h.2.1 h.2.2.1) h.2.2.2

/-- `get_sq("j0")` uses 1 in all three differences. It ignores e34. -/
def GraphReadings.q0 (g : GraphReadings) : Quad :=
  ⟨0, max 0 (g.j0.eOut - 1), max 0 (g.j0.eIn - 1),
    max 0 (g.j0.eTot - g.j0.eIn - g.j0.eOut + 1)⟩

/-- Other tags use e34 in the three differences. The gross tag alone
subtracts the vacuum in the first entry here. -/
def GraphSlice.cells (e : GraphSlice) (vac : ℝ) : Quad :=
  ⟨max 0 (e.e34 - vac), max 0 (e.eOut - e.e34), max 0 (e.eIn - e.e34),
    max 0 (e.eTot - e.eIn - e.eOut + e.e34)⟩

def GraphReadings.q12 (g : GraphReadings) : Quad := g.j12.cells 0

def GraphReadings.q2 (g : GraphReadings) : Quad := g.j1.cells 0

def GraphReadings.qg (g : GraphReadings) : Quad := g.gross.cells 1

/-- Form the four raw readings by adding the appropriate sectors. -/
def Quad.readings (q : Quad) (vac : ℝ) : GraphSlice :=
  ⟨vac + q.a + q.b + q.c + q.d, vac + q.a, vac + q.a + q.c, vac + q.a + q.b⟩

theorem Quad.cells_readings {q : Quad} (h : q.Nonneg) (vac : ℝ) :
    (q.readings vac).cells vac = q := by
  unfold GraphSlice.cells Quad.readings
  simp only [show vac + q.a + q.b + q.c + q.d - (vac + q.a + q.c) -
      (vac + q.a + q.b) + (vac + q.a) = q.d by ring,
    add_sub_cancel_left, max_eq_right h.1, max_eq_right h.2.1,
    max_eq_right h.2.2.1, max_eq_right h.2.2.2]

theorem GraphReadings.q0_of_readings {g : GraphReadings} {q : Quad} (h : q.Nonneg)
    (hz : q.a = 0) (he : g.j0 = q.readings 1) : g.q0 = q := by
  have hv : g.j0.e34 = 1 := by rw [he]; simp [Quad.readings, hz]
  have hi : g.q0 = g.j0.cells 1 := by
    simp [GraphReadings.q0, GraphSlice.cells, hv]
  rw [hi, he, Quad.cells_readings h]

/-- Independent ordered upper bounds can erase a strictly positive
remainder, even when the gross upper bound itself is exact. -/
theorem independent_upper_bounds_fail :
    ¬ ∀ trueG true0 upperG upper0 : ℝ, 0 ≤ true0 → true0 ≤ trueG →
      trueG ≤ upperG → true0 ≤ upper0 → upper0 ≤ upperG → trueG - true0 ≤ upperG - upper0 := by
  intro h
  have h' := h 2 1 2 2 (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
  norm_num at h'

end

end R35
