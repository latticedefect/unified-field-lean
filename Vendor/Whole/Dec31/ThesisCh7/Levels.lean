import Vendor.Whole.Dec31.ThesisCh7.Spectral
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.6, §7.2.10, §7.5.7, §7.7.1d: the lepton levels' cavities, their orbit-b factors, and the compression ladder

Thesis chapter 7 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`,
items 41, 72, 184 (the factor degrees), 214.

On the tree's matrices: the level certificates `RH.FillM8.c197`, `c263`, `RH.ThesisCh4.c349` with their characteristic
polynomials `RH.ThesisCh4.Signatures.charpoly_197/263/349` (coefficients `cf197`, …), the Hecke recursion
`RH.MeasurementFrobenius.heckePowM` (`T_{2^k}`: `p₀ = 1`, `p₁ = T`, `p_{k+2} = T p_{k+1} − 2 p_k`), the Hecke operators
`RH.ThesisCh4.HeckeLadder.B5, B7, B11, B13` at 167 and the plane sums `RH.ThesisCh7.Spectral.coarse`.

## Why things are

* **The cavity at the lepton levels** (item 41). `N_B6 = Tr T₆₄ = Tr(B⁶ − 10B⁴ + 24B² − 8)`, the chapter's own definition, is
  `85, 84, 115` at 197, 263, 349, so `N_B6 − β₀ = 74, 73, 104` (the chapter prints `99, 85, 121`, which no reading of its
  definition gives); only at 167 is it `133` (chapter 6's `144`).
* **The orbit-b factor at each level** (item 72). Each level's characteristic polynomial factors over `ℚ` as Eisenstein times
  the smaller factors times one large factor; the chapter's orbit-b factor is the large one: degree 10 at 197, 17 at 263 and
  at 349. Their values at `±1` are the chapter's reflection table: `−4, −4` at 197 (the balance), `41, −163` at 263, `−56,
  344 = 8·43` at 349. The factorisations are identities of integer polynomials, checked by `ring`; at 197 the other factors
  are `X + 2` (the curve `E₁₉₇`, `a₂ = −2`) and the quintic `X⁵ − 5X³ + X² + 3X − 1` of §7.5.7; at 263 and 349 the orbit-a
  factors have degrees 5 and 11, as §7.5.7 says.
* **The compression ladder** (item 214): the plane sums of `T_q(167)` at `q = 5, 7, 11, 13` have traces `24, 25, 34, 64`,
  between-plane totals `38, 64, 92, 80` and determinants `−420, −408, −1101, 1840`, the chapter's table.
-/

namespace RH.ThesisCh7.Levels

open Polynomial Matrix
open RH.ThesisCh4.Cascade (Bm)
open RH.MeasurementFrobenius (heckePowM)
open RH.ThesisCh7.Spectral (coarse)

/-! ## `N_B6` at the lepton levels -/

/-- **`N_B6 = Tr T₆₄` at the lepton levels** (item 41, a correction): `85, 84, 115`, so `N_B6 − 11 = 74, 73, 104`;
the chapter prints `99, 85, 121`. None is `133`, so the chapter's conclusion (only 167 gives `dim E₇`) stands. -/
theorem nb6_levels :
    (heckePowM 2 (Bm RH.FillM8.c197) 6).trace = 85 ∧ (heckePowM 2 (Bm RH.FillM8.c263) 6).trace = 84 ∧
      (heckePowM 2 (Bm RH.ThesisCh4.c349) 6).trace = 115 ∧ ((85 - 11 : ℤ), (84 - 11 : ℤ), (115 - 11 : ℤ)) = (74, 73, 104) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> decide +kernel

/-! ## The orbit-b factors -/

/-- The orbit-b factor at 197, degree 10. -/
noncomputable def qb197 : ℤ[X] :=
  X ^ 10 - 15 * X ^ 8 + X ^ 7 + 78 * X ^ 6 - 7 * X ^ 5 - 165 * X ^ 4 + 15 * X ^ 3 + 123 * X ^ 2 - 9 * X - 26
/-- The quintic factor at 197 (§7.5.7). -/
noncomputable def quintic197 : ℤ[X] := X ^ 5 - 5 * X ^ 3 + X ^ 2 + 3 * X - 1
/-- The orbit-a factor at 263, degree 5. -/
noncomputable def qa263 : ℤ[X] := X ^ 5 + 2 * X ^ 4 - 3 * X ^ 3 - 6 * X ^ 2 + 1
/-- The orbit-b factor at 263, degree 17. -/
noncomputable def qb263 : ℤ[X] :=
  X ^ 17 - X ^ 16 - 26 * X ^ 15 + 24 * X ^ 14 + 274 * X ^ 13 - 225 * X ^ 12 - 1505 * X ^ 11 + 1041 * X ^ 10 +
    4613 * X ^ 9 - 2467 * X ^ 8 - 7815 * X ^ 7 + 2761 * X ^ 6 + 6709 * X ^ 5 - 974 * X ^ 4 - 2284 * X ^ 3 -
    239 * X ^ 2 + 135 * X + 19
/-- The orbit-a factor at 349, degree 11. -/
noncomputable def qa349 : ℤ[X] :=
  X ^ 11 + 5 * X ^ 10 - X ^ 9 - 35 * X ^ 8 - 24 * X ^ 7 + 80 * X ^ 6 + 66 * X ^ 5 - 77 * X ^ 4 - 56 * X ^ 3 +
    31 * X ^ 2 + 15 * X - 4
/-- The orbit-b factor at 349, degree 17. -/
noncomputable def qb349 : ℤ[X] :=
  X ^ 17 - 5 * X ^ 16 - 14 * X ^ 15 + 102 * X ^ 14 + 26 * X ^ 13 - 792 * X ^ 12 + 474 * X ^ 11 + 2887 * X ^ 10 -
    3021 * X ^ 9 - 4835 * X ^ 8 + 6673 * X ^ 7 + 2880 * X ^ 6 - 5373 * X ^ 5 - 164 * X ^ 4 + 1075 * X ^ 3 +
    75 * X ^ 2 - 41 * X - 4

/-- **The factorisations** (items 72, 184): `charpoly B₂(197) = (X − 3)(X + 2)·quintic·Q_b`,
`charpoly B₂(263) = (X − 3)·Q_a·Q_b`, `charpoly B₂(349) = (X − 3)·Q_a·Q_b`. -/
theorem factorisations :
    (Bm RH.FillM8.c197).charpoly = (X - 3) * (X + 2) * quintic197 * qb197 ∧
      (Bm RH.FillM8.c263).charpoly = (X - 3) * qa263 * qb263 ∧
      (Bm RH.ThesisCh4.c349).charpoly = (X - 3) * qa349 * qb349 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RH.ThesisCh4.Signatures.charpoly_197]
    simp only [RH.ThesisCh4.Krylov.cp, RH.ThesisCh4.Signatures.cf197, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quintic197, qb197]; ring
  · rw [RH.ThesisCh4.Signatures.charpoly_263]
    simp only [RH.ThesisCh4.Krylov.cp, RH.ThesisCh4.Signatures.cf263, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [qa263, qb263]; ring
  · rw [RH.ThesisCh4.Signatures.charpoly_349]
    simp only [RH.ThesisCh4.Krylov.cp, RH.ThesisCh4.Signatures.cf349, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [qa349, qb349]; ring

/-- **The reflection table** (item 72): `Q_b^{(p)}(1), Q_b^{(p)}(−1)` are `−4, −4` (197, the balance), `41, −163` (263),
`−56, 344 = 8·43` (349); at 167 `−47, 1` (`Backbones.orbit_b_values`). -/
theorem reflection_table :
    qb197.eval 1 = -4 ∧ qb197.eval (-1) = -4 ∧ qb263.eval 1 = 41 ∧ qb263.eval (-1) = -163 ∧
      qb349.eval 1 = -56 ∧ qb349.eval (-1) = 8 * 43 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [qb197, qb263, qb349]

/-! ## The compression ladder (§7.7.1d) -/

/-- **The plane sums of `T_q(167)`** (item 214) at `q = 5, 7, 11, 13`. -/
theorem compression_ladder :
    coarse RH.ThesisCh4.HeckeLadder.B5 = !![6, 6, 9; 6, 12, 4; 9, 4, 6] ∧
      coarse RH.ThesisCh4.HeckeLadder.B7 = !![8, 8, 14; 8, 10, 10; 14, 10, 7] ∧
      coarse RH.ThesisCh4.HeckeLadder.B11 = !![10, 20, 13; 20, 9, 13; 13, 13, 15] ∧
      coarse RH.ThesisCh4.HeckeLadder.B13 = !![20, 12, 16; 12, 26, 12; 16, 12, 18] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Their traces `24, 25, 34, 64`, between-plane totals `38, 64, 92, 80`, determinants `−420, −408, −1101, 1840`. -/
theorem compression_numbers :
    (!![6, 6, 9; 6, 12, 4; 9, 4, 6] : Matrix (Fin 3) (Fin 3) ℤ).det = -420 ∧
      (!![8, 8, 14; 8, 10, 10; 14, 10, 7] : Matrix (Fin 3) (Fin 3) ℤ).det = -408 ∧
      (!![10, 20, 13; 20, 9, 13; 13, 13, 15] : Matrix (Fin 3) (Fin 3) ℤ).det = -1101 ∧
      (!![20, 12, 16; 12, 26, 12; 16, 12, 18] : Matrix (Fin 3) (Fin 3) ℤ).det = 1840 ∧
      ((6 + 12 + 6 : ℤ), (8 + 10 + 7 : ℤ), (10 + 9 + 15 : ℤ), (20 + 26 + 18 : ℤ)) = (24, 25, 34, 64) ∧
      ((2 * (6 + 9 + 4) : ℤ), (2 * (8 + 14 + 10) : ℤ), (2 * (20 + 13 + 13) : ℤ), (2 * (12 + 16 + 12) : ℤ)) = (38, 64, 92, 80) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;> (rw [Matrix.det_fin_three]; decide)

end RH.ThesisCh7.Levels
