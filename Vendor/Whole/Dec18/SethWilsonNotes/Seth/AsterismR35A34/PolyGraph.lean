import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyProjected
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff

set_option autoImplicit false

namespace R35.Triangle

noncomputable section

def readingsOf (x : ℕ → GraphSlice) (p : ℝ) : GraphReadings :=
  let w := polyWeight (sGross p)
  ⟨x 0, x 1, x 2,
    ⟨∑' k, w k * (x k).eTot, ∑' k, w k * (x k).e34,
      ∑' k, w k * (x k).eIn, ∑' k, w k * (x k).eOut⟩⟩

theorem poly_nonneg (s : ℝ) (k : ℕ) : 0 ≤ polyWeight s k := by
  unfold polyWeight
  split
  · exact (Real.exp_pos _).le
  · exact polyTailWeights.nonneg _

private theorem vacuum_sum (s : ℝ) :
    HasSum (fun k : ℕ => polyWeight s k * (if k = 0 then 1 else 0)) 1 := by
  have h0 : polyWeight s 0 = 1 := by simp [polyWeight, grossWeight]
  apply (hasSum_nat_add_iff' 1).mp
  simp [h0]

/-- Apply signed differences to four convergent raw series. Each difference is a sum
of nonnegative masses, so the four maxima in the gross tuple preserve it. -/
theorem gross_cells {x : ℕ → GraphSlice} {m : ℕ → Quad} {p : ℝ}
    (hx : ∀ k, x k = (m k).readings (if k = 0 then 1 else 0))
    (hm : ∀ k, (m k).Nonneg)
    (ht : Summable fun k => polyWeight (sGross p) k * (x k).eTot)
    (ha : Summable fun k => polyWeight (sGross p) k * (x k).e34)
    (hi : Summable fun k => polyWeight (sGross p) k * (x k).eIn)
    (ho : Summable fun k => polyWeight (sGross p) k * (x k).eOut) :
    let w := polyWeight (sGross p)
    let g := (readingsOf x p).qg
    HasSum (fun k => w k * (m k).a) g.a ∧ HasSum (fun k => w k * (m k).b) g.b ∧
    HasSum (fun k => w k * (m k).c) g.c ∧ HasSum (fun k => w k * (m k).d) g.d := by
  let w := polyWeight (sGross p)
  let e := (readingsOf x p).gross
  have A : HasSum (fun k => w k * (m k).a) (e.e34 - 1) := by
    refine (ha.hasSum.sub (vacuum_sum (sGross p))).congr_fun fun k => ?_
    simp only [hx k, Quad.readings, w]
    ring
  have B : HasSum (fun k => w k * (m k).b) (e.eOut - e.e34) := by
    refine (ho.hasSum.sub ha.hasSum).congr_fun fun k => ?_
    simp only [hx k, Quad.readings, w]
    ring
  have C : HasSum (fun k => w k * (m k).c) (e.eIn - e.e34) := by
    refine (hi.hasSum.sub ha.hasSum).congr_fun fun k => ?_
    simp only [hx k, Quad.readings, w]
    ring
  have D : HasSum (fun k => w k * (m k).d) (e.eTot - e.eIn - e.eOut + e.e34) := by
    refine (((ht.hasSum.sub hi.hasSum).sub ho.hasSum).add ha.hasSum).congr_fun fun k => ?_
    simp only [hx k, Quad.readings, w]
    ring
  have hw : ∀ k, 0 ≤ w k := poly_nonneg _
  have hA := A.nonneg (fun k => mul_nonneg (hw k) (hm k).1)
  have hB := B.nonneg (fun k => mul_nonneg (hw k) (hm k).2.1)
  have hC := C.nonneg (fun k => mul_nonneg (hw k) (hm k).2.2.1)
  have hD := D.nonneg (fun k => mul_nonneg (hw k) (hm k).2.2.2)
  unfold e at hA hB hC hD
  simp only [GraphReadings.qg, GraphSlice.cells, max_eq_right hA, max_eq_right hB,
    max_eq_right hC, max_eq_right hD]
  exact ⟨A, B, C, D⟩

theorem remove_low {f : ℕ → ℝ} {v s : ℝ} (hs : HasSum (fun k => polyWeight s k * f k) v) :
    HasSum (fun n => polyTailWeight n * f (n + 3))
      (v - f 0 - Real.exp (3 / 2 * s) * f 1 - Real.exp (4 * s) * f 2) := by
  simp_rw [← polyWeight_high s]
  rw [hasSum_nat_add_iff (f := fun k => polyWeight s k * f k) 3]
  have h0 : polyWeight s 0 = 1 := by simp [polyWeight, grossWeight]
  have h1 : polyWeight s 1 = Real.exp (3 / 2 * s) := by simp [polyWeight, grossWeight_one]
  have h2 : polyWeight s 2 = Real.exp (4 * s) := by simp [polyWeight, grossWeight_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, one_mul, h1, h2]
  convert hs using 1 <;> first | rfl | ring

end

end R35.Triangle
