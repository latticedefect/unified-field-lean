import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Symmetry

/-!
# The diagonal Hecke operators leave the functions that vanish on the walls of each point

* `heckeDiag_not_oddEach`: there is a function of two points, odd in each point, whose image under the diagonal `T_3` is
  not odd in each point: it is nonzero at a configuration with one point on the wall `x = 0`.

On the proof path: the diagonal Hecke operators commute with the coupled operator (`hamH_heckeDiag`) on the functions that
are odd for the diagonal action of `W`; on the state space of `N` points on the table, which is odd in each point, they do
not act.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set UpperHalfPlane RH.BilliardBound RH.HeckeTau

/-- The point `10 i` of the wall `x = 0`. -/
def zW : ℍ := ⟨((0 : ℝ) : ℂ) + ((10 : ℝ) : ℂ) * Complex.I, mem_upper (by norm_num)⟩

theorem zW_re : zW.re = 0 := by simp [zW, UpperHalfPlane.re]

theorem zW_im : zW.im = 10 := by simp [zW, UpperHalfPlane.im]

theorem down3_re (j : ℤ) (w : ℍ) : (down 3 j w).re = (w.re + j) / 3 := by
  have h := congrArg Complex.re (coe_down (p := 3) j w)
  have e : ((w : ℂ) + j) / ((3 : ℕ) : ℂ) = (((w.re + j) / 3 : ℝ) : ℂ) + ((w.im / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← coe_xy w]; push_cast; simp; ring
  rw [e] at h
  simpa using h

theorem down3_im (j : ℤ) (w : ℍ) : (down 3 j w).im = w.im / 3 := by
  have h := congrArg Complex.im (coe_down (p := 3) j w)
  have e : ((w : ℂ) + j) / ((3 : ℕ) : ℂ) = (((w.re + j) / 3 : ℝ) : ℂ) + ((w.im / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← coe_xy w]; push_cast; simp; ring
  rw [e] at h
  simpa using h

/-- An odd function vanishes on the wall `x = 0`. -/
theorem odd_zero_wall {f : ℍ → ℂ} (hf : RH.BilliardBound.Odd f) {w : ℍ} (hw : w.re = 0) : f w = 0 := by
  obtain ⟨g, h1, h2⟩ := exists_W_J
  refine hf.zero_of_fixed h1 ?_
  rw [h2]
  apply UpperHalfPlane.ext
  rw [← coe_xy (J • w), ← coe_xy w, J_re, J_im, hw, neg_zero]

/-- **The diagonal Hecke operators do not preserve the functions odd in each point.** -/
theorem heckeDiag_not_oddEach : ∃ G : (Fin 2 → ℍ) → ℂ, OddEach G ∧ ¬ OddEach (heckeDiag 3 G) := by
  classical
  set q : ℍ := down 3 1 zW with hq
  set r : ℍ := down 3 1 zA with hr
  have hqm : q ∈ tile := mem_tile_of (by rw [hq, down3_re, zW_re]; norm_num) (by rw [hq, down3_re, zW_re]; norm_num)
    (by rw [hq, down3_im, zW_im]; norm_num)
  have hrm : r ∈ tile := mem_tile_of (by rw [hr, down3_re, zA_re]; norm_num) (by rw [hr, down3_re, zA_re]; norm_num)
    (by rw [hr, down3_im, zA_im]; norm_num)
  let f : ℍ → ℂ := ext fun w => if w = q then 1 else 0
  let h : ℍ → ℂ := ext fun w => if w = r then 1 else 0
  have hf : RH.BilliardBound.Odd f := ext_odd _
  have hh : RH.BilliardBound.Odd h := ext_odd _
  have hfq : f q = 1 := by simp only [f]; rw [ext_of_mem_tile hqm, if_pos rfl]
  have hhr : h r = 1 := by simp only [h]; rw [ext_of_mem_tile hrm, if_pos rfl]
  have h0 : f (up 3 zW) = 0 := odd_zero_wall hf (by
    have h1 := congrArg Complex.re (coe_up (p := 3) zW)
    have h2 : (up 3 zW).re = 3 * zW.re := by simpa using h1
    rw [h2, zW_re, mul_zero])
  have h1 : f (down 3 0 zW) = 0 := odd_zero_wall hf (by rw [down3_re, zW_re]; norm_num)
  -- `(z + 2)/3` is carried into the table by `z ↦ 1 − z̄`
  have h2 : h (down 3 2 zA) = 0 := by
    obtain ⟨gJ, hJ1, hJ2⟩ := exists_W_J
    obtain ⟨gT, hT1, hT2⟩ := exists_W_SL ModularGroup.T
    have k : ∀ w : ℍ, ((gT * gJ) • w).re = 1 - w.re ∧ ((gT * gJ) • w).im = w.im := fun w => by
      rw [mul_smul, hT2, hJ2, ← vadd_one_eq, vadd_re, vadd_im, J_re, J_im]
      exact ⟨by ring, rfl⟩
    have hre : ((gT * gJ) • down 3 2 zA).re = 7 / 30 := by rw [(k _).1, down3_re, zA_re]; norm_num
    have him : ((gT * gJ) • down 3 2 zA).im = 10 / 3 := by rw [(k _).2, down3_im, zA_im]
    have hm : (gT * gJ) • down 3 2 zA ∈ tile :=
      mem_tile_of (by rw [hre]; norm_num) (by rw [hre]; norm_num) (by rw [him]; norm_num)
    simp only [h]
    rw [ext_of_mem hm, if_neg, mul_zero]
    intro e
    have := congrArg UpperHalfPlane.re e
    rw [hre, hr, down3_re, zA_re] at this
    norm_num at this
  refine ⟨fun z => f (z 0) * h (z 1), ?_, fun hodd => ?_⟩
  · intro i z g w
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [hf g w]; ring
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [hh g w]; ring
  · have h3 := odd_zero_wall (hodd 0 fun _ => zA) zW_re
    have h4 : (1 : Fin 2) ≠ 0 := by decide
    simp only [heckeDiag, Function.update_self, Function.update_of_ne h4] at h3
    rw [h0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h3
    rw [h1, h2, ← hq, ← hr, hfq, hhr] at h3
    norm_num at h3

end RH.GravityLaw.ManyPoints
