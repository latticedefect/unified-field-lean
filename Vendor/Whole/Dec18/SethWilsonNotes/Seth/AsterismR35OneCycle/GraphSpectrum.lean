import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphReadings
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle

set_option autoImplicit false

namespace R35

noncomputable section

/-- A common nonnegative spectrum for all four graph tags. The index is
twice-spin. `mass` excludes the vacuum. At spin zero, the A34 sector has
only the vacuum before subtraction. No truncation of the sums is imposed. -/
structure GraphSpectrum (g : GraphReadings) (s : ℝ) where
  mass : ℕ → Quad
  nonneg : ∀ k, (mass k).Nonneg
  zero_corner : (mass 0).a = 0
  zero_eq : g.j0 = (mass 0).readings 1
  half_eq : g.j12 = (mass 1).readings 0
  one_eq : g.j1 = (mass 2).readings 0
  weighted : Quad
  gross_eq : g.gross = weighted.readings 1
  sumA : HasSum (fun k => grossWeight s k * (mass k).a) weighted.a
  sumB : HasSum (fun k => grossWeight s k * (mass k).b) weighted.b
  sumC : HasSum (fun k => grossWeight s k * (mass k).c) weighted.c
  sumD : HasSum (fun k => grossWeight s k * (mass k).d) weighted.d

namespace GraphSpectrum

variable {g : GraphReadings} {s : ℝ} (h : GraphSpectrum g s)

theorem q0_eq : g.q0 = h.mass 0 :=
  GraphReadings.q0_of_readings (h.nonneg 0) h.zero_corner h.zero_eq

theorem q12_eq : g.q12 = h.mass 1 := by
  rw [GraphReadings.q12, h.half_eq, Quad.cells_readings (h.nonneg 1)]

theorem q2_eq : g.q2 = h.mass 2 := by
  rw [GraphReadings.q2, h.one_eq, Quad.cells_readings (h.nonneg 2)]

theorem qg_eq : g.qg = h.weighted := by
  have hw : ∀ k, 0 ≤ grossWeight s k := fun _ => (Real.exp_pos _).le
  have hn : h.weighted.Nonneg :=
    ⟨h.sumA.nonneg (fun k => mul_nonneg (hw k) (h.nonneg k).1),
      h.sumB.nonneg (fun k => mul_nonneg (hw k) (h.nonneg k).2.1),
      h.sumC.nonneg (fun k => mul_nonneg (hw k) (h.nonneg k).2.2.1),
      h.sumD.nonneg (fun k => mul_nonneg (hw k) (h.nonneg k).2.2.2)⟩
  rw [GraphReadings.qg, h.gross_eq, Quad.cells_readings hn]

private theorem shift_three {f : ℕ → ℝ} {v : ℝ}
    (hs : HasSum (fun k => grossWeight s k * f k) v) :
    HasSum (fun k : ℕ => grossWeight s (k + 3) * f (k + 3))
      (v - f 0 - Real.exp (3 / 2 * s) * f 1 - Real.exp (4 * s) * f 2) := by
  rw [hasSum_nat_add_iff (f := fun k => grossWeight s k * f k) 3]
  have hw : grossWeight s 0 = 1 := by simp [grossWeight]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw,
    one_mul, grossWeight_one, grossWeight_two]
  convert hs using 1 <;> first | rfl | ring

/-- The exact unclamped remainder for the leading corner, with no tail estimate. -/
theorem corner_series :
    HasSum (fun k : ℕ => grossWeight s (k + 3) * (h.mass (k + 3)).a)
      (g.qg.a - g.q0.a - Real.exp (3 / 2 * s) * g.q12.a - Real.exp (4 * s) * g.q2.a) := by
  rw [h.qg_eq, h.q0_eq, h.q12_eq, h.q2_eq]
  exact shift_three (f := fun k => (h.mass k).a) h.sumA

/-- The signed residual in `rem_off`. The same k = 0 term occurs inside
the gross sum and in the quantity being subtracted. -/
theorem off_series :
    HasSum (fun k : ℕ => grossWeight s (k + 3) * (h.mass (k + 3)).off)
      (g.qg.off - g.q0.off - Real.exp (3 / 2 * s) * g.q12.off -
        Real.exp (4 * s) * g.q2.off) := by
  rw [h.qg_eq, h.q0_eq, h.q12_eq, h.q2_eq]
  apply shift_three (f := fun k => (h.mass k).off)
  simpa only [Quad.off, mul_add] using (h.sumB.add h.sumC).add h.sumD

/-- Thus the max with zero in the final residual is inactive under a
common spectrum, even if some sectors vanish. -/
theorem off_clamp_eq :
    max 0 (g.qg.off - g.q0.off - 0 - Real.exp (3 / 2 * s) * g.q12.off -
        Real.exp (4 * s) * g.q2.off) =
      ∑' k : ℕ, grossWeight s (k + 3) * (h.mass (k + 3)).off := by
  have hn := h.off_series.nonneg fun k =>
    mul_nonneg (Real.exp_pos _).le (h.nonneg (k + 3)).off
  rw [sub_zero, max_eq_right hn, h.off_series.tsum_eq]

end GraphSpectrum

end

end R35
