import Vendor.Whole.Dec31.ThesisCh7.Spectral
import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.3.1: `det(I − B − B²)` at the lepton levels, from the golden remainder

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, item 95.

## Why it is true

Over `ℝ`, `B² + B − 1 = (B − φ⁻¹)(B + φ)` because `φ⁻¹` and `−φ` are the roots of `X² + X − 1`. So
`det(B² + B − 1) = f(φ⁻¹)·f(−φ)` with `f` the characteristic polynomial. If `f ≡ rX + s (mod X² + X − 1)`, each value is the
remainder's, and their product is the norm `s² − rs − r²` (`golden_det`). Hence `det(I − B − B²) = (−1)ᴴ(s² − rs − r²)`: on the
tree's remainders (`Spectral.golden_remainders`) this is the chapter's `−319`, `142351`, `7684864` at 197, 263, 349, and `0` at
167 (`lepton_dets`).
-/

namespace RH.ThesisCh7.GoldenDet

open Polynomial Matrix

/-- **`det(1 − B − B²) = (−1)ⁿ(s² − rs − r²)`** when `charpoly B ≡ rX + s (mod X² + X − 1)`. -/
theorem golden_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (r s : ℤ)
    (h : B.charpoly %ₘ (X ^ 2 + X - 1) = C r * X + C s) :
    (1 - B - B ^ 2).det = (-1) ^ n * (s ^ 2 - r * s - r ^ 2) := by
  set gp := RH.ThesisCh4.gp
  set gm := RH.ThesisCh4.gm
  have hsum : gp + gm = -1 := RH.ThesisCh6.Sectors.gp_add_gm
  have hprod : gp * gm = -1 := RH.ThesisCh6.Sectors.gp_mul_gm
  have hgp : gp ^ 2 + gp - 1 = 0 := by have := RH.ThesisCh6.Sectors.gp_sq; linarith
  have hgm : gm ^ 2 + gm - 1 = 0 := by have := RH.ThesisCh6.Sectors.gm_sq; linarith
  set BR := B.map (Int.castRingHom ℝ)
  -- the charpoly at the golden points is the remainder's value
  have hval : ∀ t : ℝ, t ^ 2 + t - 1 = 0 → (B.charpoly.map (Int.castRingHom ℝ)).eval t = r * t + s := by
    intro t ht
    have hdiv := modByMonic_add_div B.charpoly (X ^ 2 + X - 1 : ℤ[X])
    rw [h] at hdiv
    have := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval t) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      Polynomial.map_one, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, ht, zero_mul,
      add_zero] at this
    rw [← this]; simp
  have hev : ∀ t : ℝ, t ^ 2 + t - 1 = 0 → (Matrix.scalar (Fin n) t - BR).det = r * t + s := by
    intro t ht
    rw [← eval_charpoly, Matrix.charpoly_map, hval t ht]
  have hsc : ∀ t : ℝ, Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro t; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hfac : BR ^ 2 + BR - 1 = (Matrix.scalar (Fin n) gp - BR) * (Matrix.scalar (Fin n) gm - BR) := by
    rw [hsc, hsc]
    calc BR ^ 2 + BR - 1 = BR * BR - (gp + gm) • BR + (gp * gm) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hsum, hprod]; simp [sq]; abel
      _ = (gp • (1 : Matrix (Fin n) (Fin n) ℝ) - BR) * (gm • 1 - BR) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, add_smul, smul_sub]
          rw [mul_comm gm gp]
          abel
  have hR : ((1 - B - B ^ 2).det : ℝ) = (1 - BR - BR ^ 2).det := by
    have := RingHom.map_det (Int.castRingHom ℝ) (1 - B - B ^ 2)
    rw [eq_intCast] at this
    rw [this, map_sub, map_sub, map_one, map_pow]; rfl
  have hneg : 1 - BR - BR ^ 2 = -(BR ^ 2 + BR - 1) := by abel
  have key : ((1 - B - B ^ 2).det : ℝ) = (-1) ^ n * ((r * gp + s) * (r * gm + s)) := by
    rw [hR, hneg, Matrix.det_neg, Fintype.card_fin, hfac, Matrix.det_mul, hev gp hgp, hev gm hgm]
  have hnorm : (r * gp + s) * (r * gm + s) = ((s ^ 2 - r * s - r ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (r : ℝ) ^ 2 * hprod + (r : ℝ) * s * hsum
  rw [hnorm] at key
  exact_mod_cast key

/-- **`det(I − B − B²)` at the lepton levels** (item 95): `−319 = −11·29`, `142351 = 11·12941`, `7684864 = 2⁸·11·2729`. -/
theorem lepton_dets :
    (1 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).det = -319 ∧
      (1 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 - RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 2).det = 142351 ∧
      (1 - RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 - RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 ^ 2).det = 7684864 ∧
      (-319 : ℤ) = -11 * 29 ∧ (142351 : ℤ) = 11 * 12941 ∧ (7684864 : ℤ) = 2 ^ 8 * 11 * 2729 := by
  obtain ⟨h197, h263, h349, -⟩ := RH.ThesisCh7.Spectral.golden_remainders
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [golden_det _ _ _ h197]; norm_num
  · rw [golden_det _ _ _ h263]; norm_num
  · rw [golden_det _ _ _ h349]; norm_num

end RH.ThesisCh7.GoldenDet
