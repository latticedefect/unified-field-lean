import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCorner

set_option autoImplicit false
set_option maxHeartbeats 140000

open YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

variable {β s : ℝ}

private theorem decreasing (hs : 0 < s) :
    Summable (fun n : ℕ => grossWeight (-s/8) (n+3)) := by
  have h₀ := Real.exp_pos (-s/8)
  have h₁ : Real.exp (-s/8) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_
    (summable_geometric_of_lt_one h₀.le h₁)
  intro n
  rw [grossWeight, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have h : (n : ℝ) ≤ (n + 3 : ℝ) * (n + 3 + 2) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonpos_left h (show -s/8 ≤ 0 by linarith)]

private theorem compare_cube (s c : ℝ) (k : ℕ) :
    grossWeight (s/4) k * c ^ 2 ≤ grossWeight (-s/8) k + grossWeight s k * c ^ 6 := by
  let a := grossWeight (s/4) k
  let b := grossWeight (-s/8) k
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hb₂ : b ^ 2 * a = 1 := by
    unfold b a grossWeight
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have ha₄ : a ^ 4 = grossWeight s k := by
    unfold a grossWeight
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rcases le_total (a * c ^ 2) b with h | h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (by positivity)))
  apply le_add_of_nonneg_of_le hb.le
  rw [← ha₄]
  calc
    a * c ^ 2 = a * c ^ 2 * (b ^ 2 * a) := by rw [hb₂, mul_one]
    _ ≤ a * c ^ 2 * ((a * c ^ 2) ^ 2 * a) := by gcongr
    _ = _ := by ring

/-- Even the A34 projection alone has divergent positive-time exponential cost.
The extra two convolutions have changed cHat squared into its sixth power. -/
theorem corner_gross_diverges (hβ : 0 < β) (hs : 0 < s) :
    ¬ Summable (fun n : ℕ => grossWeight s (n+3) * (mass β (n+3)).a) := by
  intro h
  apply wilson_gross_diverges hβ (show 0 < s/4 by positivity)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ?_ ((decreasing hs).add h)
  intro n
  refine (compare_cube s (cHat β (n+3)) (n+3)).trans ?_
  rw [corner_mass β (by omega : n+3 ≠ 0)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have he : cornerMode β (n+3) ^ 2 = (((n+3 : ℕ) : ℝ) + 1) ^ 2 * cHat β (n+3) ^ 6 := by
    unfold cornerMode wilsonMode
    ring
  rw [he]
  apply le_mul_of_one_le_left (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) (n+3)]

end

end R35.Triangle
