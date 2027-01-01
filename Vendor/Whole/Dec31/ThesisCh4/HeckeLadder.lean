import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Nov17.YmGapNewer.Ramanujan167a
import Vendor.Whole.Nov17.YmGapNewer.Ramanujan167b
import Vendor.Whole.Dec31.ThesisCh4.Signatures

/-!
# Thesis chapter 4 (September text): every Hecke step of level 167 on the golden plane, and `R(q)`

From `docs/thesis_ch4_substrate_september_2026-09-25.md` §4.1.4c–d and §4.5.2c, on the tree's Brandt matrices of level 167:
`B3_167` (`Nov01/RicciBrandt`) and `brandt167q5 … brandt167q97` (`Nov17/YmGapNewer/Ramanujan167a/b`, the tables whose
Ramanujan bounds are proved there), all in Sage's ordering of `B₂(167) = RH.Connect.BrandtGolden.brandt167`.

* **The golden Hecke table (items 122–124, 79).** For each of the 24 primes `3 ≤ q ≤ 97`, `q ≠ 167`, there are integers
  `a, b` with `B_q = a + b·B₂` on both golden vectors (`golden_hecke_table`). So on the golden eigenform (`B₂ = −φ`) the Hecke
  eigenvalue is `a_q = a − bφ ∈ ℤ[φ]`, and on its conjugate `a + b/φ`. The integer cases `b = 0` are `q = 5` (`a₅ = −1`),
  `11` (`a₁₁ = 0`) and `47` (`a₄₇ = 7`); `a₁₃ = −3 + φ = −√5/φ`; `a₁₉ = 2 − 4φ = −2√5`. (3, 5, 7 are also
  `ThesisCh7.GoldenAngles`.)
* **The norms (Ricci parts).** `N(a_q) = det(a + bM_g) = a² − ab − b²` (`golden_norm`), and the table of
  `R(q) = (q² − 3q + 1) + N(a_q)` (`weyl_ricci_table`): `R(2) = −2`, `R(3) = 0`, `R(5) = 12`, `R(7) = 34 = tr B₂(167)³`
  (`ricci_seven_sigma3`). The Weyl part `q² − 3q + 1` is the golden polynomial `T² + T − 1` at `T = q − 2`.
-/

namespace RH.ThesisCh4.HeckeLadder

open Matrix RH.Connect.BrandtGolden

/-- `B_3(167)`. -/
def B3 : Matrix (Fin 15) (Fin 15) ℤ := RH.Thesis.Framework.Brandt.B3_167

/-- `B_5(167)`. -/
def B5 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q5 i j : ℤ))

/-- `B_7(167)`. -/
def B7 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q7 i j : ℤ))

/-- `B_11(167)`. -/
def B11 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q11 i j : ℤ))

/-- `B_13(167)`. -/
def B13 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q13 i j : ℤ))

/-- `B_17(167)`. -/
def B17 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q17 i j : ℤ))

/-- `B_19(167)`. -/
def B19 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q19 i j : ℤ))

/-- `B_23(167)`. -/
def B23 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q23 i j : ℤ))

/-- `B_29(167)`. -/
def B29 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q29 i j : ℤ))

/-- `B_31(167)`. -/
def B31 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q31 i j : ℤ))

/-- `B_37(167)`. -/
def B37 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q37 i j : ℤ))

/-- `B_41(167)`. -/
def B41 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q41 i j : ℤ))

/-- `B_43(167)`. -/
def B43 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q43 i j : ℤ))

/-- `B_47(167)`. -/
def B47 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q47 i j : ℤ))

/-- `B_53(167)`. -/
def B53 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q53 i j : ℤ))

/-- `B_59(167)`. -/
def B59 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q59 i j : ℤ))

/-- `B_61(167)`. -/
def B61 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q61 i j : ℤ))

/-- `B_67(167)`. -/
def B67 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q67 i j : ℤ))

/-- `B_71(167)`. -/
def B71 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q71 i j : ℤ))

/-- `B_73(167)`. -/
def B73 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q73 i j : ℤ))

/-- `B_79(167)`. -/
def B79 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q79 i j : ℤ))

/-- `B_83(167)`. -/
def B83 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q83 i j : ℤ))

/-- `B_89(167)`. -/
def B89 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q89 i j : ℤ))

/-- `B_97(167)`. -/
def B97 : Matrix (Fin 15) (Fin 15) ℤ := (Matrix.of fun i j => (YangMills.Ramanujan167.brandt167q97 i j : ℤ))

/-! ## 1. The golden Hecke table -/

/-- `B_q = a + b·B₂` on the golden plane. -/
def OnGolden (T : Matrix (Fin 15) (Fin 15) ℤ) (a b : ℤ) : Prop :=
  T *ᵥ gold1 = a • gold1 + b • (brandt167 *ᵥ gold1) ∧ T *ᵥ gold2 = a • gold2 + b • (brandt167 *ᵥ gold2)

instance (T : Matrix (Fin 15) (Fin 15) ℤ) (a b : ℤ) : Decidable (OnGolden T a b) := by unfold OnGolden; infer_instance

/-- **The golden Hecke table.** Every Hecke step `B_q(167)`, `3 ≤ q ≤ 97`, acts on the golden plane as `a + b·B₂` with
integers `(a, b)`: (3: −1, −1), (5: −1, 0), (7: −2, 1), (11: 0, 0), (13: −3, −1), (17: −2, 1), (19: 2, 4), (23: 0, −1),
(29: 3, −2), (31: 2, −2), (37: −5, 2), (41: −3, −8), (43: −7, −8), (47: 7, 0), (53: −4, 2), (59: −2, −2), (61: 1, 2),
(67: −1, 2), (71: −3, 5), (73: −8, 3), (79: −1, −4), (83: 3, 8), (89: 4, 10), (97: −9, 3). The golden eigenform's `a_q` is
`a − bφ`: one wave of `ℤ[φ]` carried by every Hecke step at once, the Hecke field of `167.2.a` being `ℚ(√5)`. -/
theorem golden_hecke_table :
    OnGolden B3 (-1) (-1) ∧
    OnGolden B5 (-1) (0) ∧
    OnGolden B7 (-2) (1) ∧
    OnGolden B11 (0) (0) ∧
    OnGolden B13 (-3) (-1) ∧
    OnGolden B17 (-2) (1) ∧
    OnGolden B19 (2) (4) ∧
    OnGolden B23 (0) (-1) ∧
    OnGolden B29 (3) (-2) ∧
    OnGolden B31 (2) (-2) ∧
    OnGolden B37 (-5) (2) ∧
    OnGolden B41 (-3) (-8) ∧
    OnGolden B43 (-7) (-8) ∧
    OnGolden B47 (7) (0) ∧
    OnGolden B53 (-4) (2) ∧
    OnGolden B59 (-2) (-2) ∧
    OnGolden B61 (1) (2) ∧
    OnGolden B67 (-1) (2) ∧
    OnGolden B71 (-3) (5) ∧
    OnGolden B73 (-8) (3) ∧
    OnGolden B79 (-1) (-4) ∧
    OnGolden B83 (3) (8) ∧
    OnGolden B89 (4) (10) ∧
    OnGolden B97 (-9) (3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The norm of `a + b·M_g` is `a² − ab − b²`**: the product of the two conjugate eigenvalues `a − bφ`, `a + b/φ`. -/
theorem golden_norm (a b : ℤ) : (a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • goldBlock).det = a ^ 2 - a * b - b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), goldBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- `R(q) = (q² − 3q + 1) + N(a_q)`. -/
def R (q a b : ℤ) : ℤ := q ^ 2 - 3 * q + 1 + (a ^ 2 - a * b - b ^ 2)

/-- **The Weyl–Ricci table** `R(q)` at `q = 2` (`a + bB₂ = B₂`), 3, 5, 7, 11, 13: `−2, 0, 12, 34, 89, 136`. At 3 the Weyl
part `+1` and the Ricci part `N(a₃) = N(φ⁻¹) = −1` cancel, because `a₃` is the Galois conjugate of `a₂`. -/
theorem weyl_ricci_table :
    R 2 0 1 = -2 ∧ R 3 (-1) (-1) = 0 ∧ R 5 (-1) 0 = 12 ∧ R 7 (-2) 1 = 34 ∧ R 11 0 0 = 89 ∧ R 13 (-3) (-1) = 136 := by
  unfold R; norm_num

/-- **`R(7) = 34 = σ₃ = tr B₂(167)³`**: the full curvature at 7 is the count of closed three-step walks. -/
theorem ricci_seven_sigma3 : R 7 (-2) 1 = (RH.ThesisCh4.Cascade.Bm RH.FillM8.c167 ^ 3).trace := by
  unfold R; decide +kernel

end RH.ThesisCh4.HeckeLadder
