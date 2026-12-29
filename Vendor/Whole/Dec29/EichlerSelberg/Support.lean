import Vendor.Whole.Dec29.EichlerSelberg.Weights

/-!
# The pieces of `T̃` are finite at each determinant

Every weighted set of Popa–Zagier's (14)–(16) has, at determinant `n > 0`, all four entries in `[−n, n]`
(`bound_T1`, …). So each restricted to `det = n` is a finite formal sum, and so is its image under left and right
multiplication by `S`, `U` (bijections of the matrices of determinant `n`).
-/

set_option autoImplicit false

namespace RH.EichlerSelberg

open Mat

/-- All four entries in `[−n, n]`. -/
def InBox (n : ℤ) (M : Mat) : Prop := |M.a| ≤ n ∧ |M.b| ≤ n ∧ |M.c| ≤ n ∧ |M.d| ≤ n

theorem inBox_neg {n : ℤ} {M : Mat} (h : InBox n M) : InBox n (-M) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

/-- A raw set whose support at every determinant `n > 0` lies in the box of radius `n`. -/
def Boxed (f : Mat → ℤ) : Prop := ∀ (M : Mat) (n : ℤ), 0 < n → M.det = n → f M ≠ 0 → InBox n M

theorem boxed_sym {f : Mat → ℤ} (hf : Boxed f) : Boxed (sym f) := by
  intro M n hn hd h
  unfold sym at h
  by_cases h1 : f M = 0
  · rw [h1, zero_add] at h
    have := hf (-M) n hn (by rw [det_neg]; exact hd) h
    simpa [neg_neg'] using inBox_neg this
  · exact hf M n hn hd h1

/-- The bound from the sign conditions of a piece: split the signs of `a`, `b`, `d`, then `nlinarith`. -/
macro "box_tac" r:ident : tactic => `(tactic| (
  intro M n hn hd h
  obtain ⟨a, b, c, d⟩ := M
  simp only [det] at hd
  simp only [$r:ident] at h
  split_ifs at h <;> try exact absurd rfl h
  all_goals (rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb <;>
    rcases le_or_gt 0 d with hd' | hd' <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith)))

theorem bound_T1 : Boxed T1r := by box_tac T1r
theorem bound_T2 : Boxed T2r := by box_tac T2r
theorem bound_T3 : Boxed T3r := by box_tac T3r
theorem bound_T4 : Boxed T4r := by box_tac T4r
theorem bound_E : Boxed Er := by box_tac Er
theorem bound_H : Boxed Hr := by box_tac Hr
theorem bound_X : Boxed Xr := by box_tac Xr
theorem bound_Y : Boxed Yr := by box_tac Yr
theorem bound_Z : Boxed Zr := by box_tac Zr
theorem bound_F : Boxed Fr := by box_tac Fr
theorem bound_G : Boxed Gr := by box_tac Gr
theorem bound_B : Boxed Br := by box_tac Br

end RH.EichlerSelberg
