import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Definitions.Def_RH_Tower_FillM8
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10 §10.3–§10.5: the chiral blocks, Cl(1, 3), the field strengths, the correlator, the Dirac levels

Thesis chapter 10 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2027-01-01_thesis_ch10_lean_todo.md`,
items 104, 107, 113, 115–121, 124, 126, 127, 129, 131, 132, 146, 147, 154, 155.

**In the tree before this file.** Tom's gammas `fγ0…fγ3` are the tree's `RH.DiracTwistor.gam` entry by entry, with Clifford's
relations `gam_clifford`; `B` not symmetric at `(0, 1)`, `(11, 2)` (`b167_chiral_1728`, `b167_chiral_0`); the `{0, 1}` and
`{2, 11}` blocks and the 4 × 4 `A²` (`ThesisCh7.Spectral.clifford_blocks`); the FCC hop and the light cone
(`RH.ThesisDirac.hop_is_dirac`, `light_cone`). Here: the rest of Tom's `DiracCliffordRep` (`γ⁵`, `F₁₂`, `F₀₃`) on `gam`;
the full 15 × 15 `A²` (`antisym_sq`); the two blocks as Pauli sums (`block1_pauli`, `block2_pauli`); the correlator
`(B^k)₀₀` (Tom's `wd_correlator_M2…M7`, there by `native_decide`, here by `decide`); the Dirac levels from the matrices.

**What it teaches.** The Clifford algebra is not in the blocks: `{0, 1}` and `{2, 11}` carry a `2 × 2` real matrix each,
which any `2 × 2` matrix is, a sum of `I, σx, iσy, σz`. The signature is put in by choosing `γ⁰ = σx ⊗ I` (square `+1`)
and `γⁱ = iσy ⊗ σᵢ` (square `−1`, `gam_squares`): the chapter's "`diag(2, 3, 3, 3)` normalises to `η`" has no sign in it
(item 119). What the matrix does decide is how many places it is not symmetric: 4 at 167 and 263, 2 at 197, 0 at 349
(`asym_levels`), the two enhanced curves `j = 1728` (`p ≡ 3 mod 4`) and `j = 0` (`p ≡ 2 mod 3`).
-/

namespace RH.ThesisCh10.Clifford

open Matrix Complex
open RH.Thesis.Framework.Brandt (B167)

/-! ## 1. The antisymmetric part and the two blocks -/

/-- `A = (B − Bᵀ)/2` over `ℚ`. -/
def Aq : Matrix (Fin 15) (Fin 15) ℚ := (1 / 2 : ℚ) • (B167.map (Int.cast : ℤ → ℚ) - (B167.map (Int.cast : ℤ → ℚ))ᵀ)

/-- **`B` is not symmetric in exactly 4 places** (item 113). -/
theorem asym_four : (Finset.univ.filter fun p : Fin 15 × Fin 15 => B167 p.1 p.2 ≠ B167 p.2 p.1).card = 4 := by decide

/-- **`A²` is diagonal: `−¼` at 0 and 1, `−1` at 2 and 11, zero elsewhere** (item 113). -/
theorem antisym_sq : Aq * Aq = Matrix.diagonal ![-1/4, -1/4, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] := by
  decide +kernel

/-- The Pauli matrices with `iσy` real. -/
def sx : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
def isy : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
def sz : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

/-- The block of `B` on two classes. -/
def blk (a b : Fin 15) : Matrix (Fin 2) (Fin 2) ℚ := !![(B167 a a : ℚ), B167 a b; B167 b a, B167 b b]

/-- **Block 1 `{0, 1}`**: `½I + 3/2 σx + ½ iσy + ½ σz` (item 116). -/
theorem block1_pauli : blk 0 1 = (1/2 : ℚ) • 1 + (3/2 : ℚ) • sx + (1/2 : ℚ) • isy + (1/2 : ℚ) • sz := by
  decide +kernel

/-- **Block 2 `{2, 11}`**: `2σx − iσy` (item 116). -/
theorem block2_pauli : blk 2 11 = (2 : ℚ) • sx - isy := by decide +kernel

/-- The two blocks' characteristic polynomials: `x² − x − 2 = (x − 2)(x + 1)` and `x² − 3`; dets `−2`, `−3`. -/
theorem block_charpolys (x : ℚ) :
    (Matrix.diagonal (fun _ => x) - blk 0 1).det = (x - 2) * (x + 1) ∧ (Matrix.diagonal (fun _ => x) - blk 2 11).det = x ^ 2 - 3 ∧
      (blk 0 1).det = -2 ∧ (blk 2 11).det = -3 := by
  have h1 : blk 0 1 = !![1, 2; 1, 0] := by decide +kernel
  have h2 : blk 2 11 = !![0, 1; 3, 0] := by decide +kernel
  have e1 : Matrix.diagonal (fun _ => x) - blk 0 1 = !![x - 1, -2; -1, x] := by
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have e2 : Matrix.diagonal (fun _ => x) - blk 2 11 = !![x, -1; -3, x] := by
    rw [h2]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, det_fin_two_of]; ring
  · rw [e2, det_fin_two_of]; ring
  · rw [h1, det_fin_two_of]; norm_num
  · rw [h2, det_fin_two_of]; norm_num

/-- Item 115: the weight ratios `2 : 1` (`B[0,1] : B[1,0]`) and `1 : 3` (`B[2,11] : B[11,2]`), product `2/3`. -/
theorem ratio_product : ((B167 0 1 : ℚ) / B167 1 0) * ((B167 2 11 : ℚ) / B167 11 2) = 2 / 3 := by
  have : B167 0 1 = 2 ∧ B167 1 0 = 1 ∧ B167 2 11 = 1 ∧ B167 11 2 = 3 := by decide
  rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; norm_num

/-- Item 120: the `iσy` coefficients `½` and `−1`, product `−½ = −6/12`; `15 = 4 + 11`. -/
theorem chiral_arith : (1 / 2 : ℚ) * (-1) = -6 / 12 ∧ (15 : ℕ) = 4 + 11 := by norm_num

/-! ## 2. Tom's gamma matrices -/

/-- `γ⁵ = σz ⊗ I` (Tom's `fγ5`). -/
def g5 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- **The ten anticommutators** (item 117): the tree's `gam_clifford`, Tom's `fγ0…fγ3` entry by entry. -/
theorem clifford (μ ν : Fin 4) :
    RH.DiracTwistor.gam μ * RH.DiracTwistor.gam ν + RH.DiracTwistor.gam ν * RH.DiracTwistor.gam μ =
      (if μ = ν then (if μ = 0 then 2 else -2) else 0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  RH.DiracTwistor.gam_clifford μ ν

/-- **The signature is the choice of `γ⁰`** (item 119): `(γ⁰)² = +1`, `(γⁱ)² = −1`. -/
theorem gam_squares (μ : Fin 4) :
    RH.DiracTwistor.gam μ * RH.DiracTwistor.gam μ = (if μ = 0 then 1 else -1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := clifford μ μ
  simp only [if_true] at h
  have h2 : (2 : ℂ) • (RH.DiracTwistor.gam μ * RH.DiracTwistor.gam μ) =
      (2 : ℂ) • ((if μ = 0 then 1 else -1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, h, smul_smul]; split_ifs <;> norm_num
  exact smul_right_injective _ (two_ne_zero) h2

/-- **`(γ⁵)² = 1` and `γ⁵` anticommutes with every `γ^μ`** (item 117, Tom's `fγ5_sq`, `fγ5_fγ*`). -/
theorem g5_rel : g5 * g5 = 1 ∧ ∀ μ, g5 * RH.DiracTwistor.gam μ = -(RH.DiracTwistor.gam μ * g5) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [g5, Matrix.mul_apply, Fin.sum_univ_four]
  · intro μ; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [g5, RH.DiracTwistor.gam, Matrix.mul_apply, Fin.sum_univ_four]

/-- `γ⁵ = diag(1, 1, −1, −1)` (item 118; Physlib's `γ0` is not in the tree). -/
theorem g5_diag : g5 = Matrix.diagonal ![1, 1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g5]

/-- The field strengths `F₀₃ = γ⁰γ³` (electric) and `F₁₂ = γ¹γ²` (magnetic). -/
def F03 : Matrix (Fin 4) (Fin 4) ℂ := RH.DiracTwistor.gam 0 * RH.DiracTwistor.gam 3
def F12 : Matrix (Fin 4) (Fin 4) ℂ := RH.DiracTwistor.gam 1 * RH.DiracTwistor.gam 2

/-- **`F₁₂² = −1`, `F₀₃² = +1`, and they commute** (item 129, Tom's `F12_sq`, `F03_sq`, `F03_F12_comm`). -/
theorem field_strengths : F12 * F12 = -1 ∧ F03 * F03 = 1 ∧ F03 * F12 = F12 * F03 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [F03, F12, RH.DiracTwistor.gam, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Left multiplication by `i, j, k` on `ℍ` is `Cl(0, 3)`** (item 121): each squares to `−1` and they anticommute. -/
theorem quaternion_cl03 :
    let i : QuaternionAlgebra ℤ (-1) 0 (-1) := ⟨0, 1, 0, 0⟩
    let j : QuaternionAlgebra ℤ (-1) 0 (-1) := ⟨0, 0, 1, 0⟩
    let k : QuaternionAlgebra ℤ (-1) 0 (-1) := ⟨0, 0, 0, 1⟩
    i * i = -1 ∧ j * j = -1 ∧ k * k = -1 ∧ i * j = -(j * i) ∧ i * k = -(k * i) ∧ j * k = -(k * j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-! ## 3. The correlator, the Dirac levels, the arithmetic -/

/-- **The magnetic-current correlator's walk counts** (item 131): `(B^k)₀₀ = 1, 1, 3, 5, 15, 29, 91, 189`. -/
theorem correlator :
    (B167 ^ 0) 0 0 = 1 ∧ (B167 ^ 1) 0 0 = 1 ∧ (B167 ^ 2) 0 0 = 3 ∧ (B167 ^ 3) 0 0 = 5 ∧ (B167 ^ 4) 0 0 = 15 ∧
      (B167 ^ 5) 0 0 = 29 ∧ (B167 ^ 6) 0 0 = 91 ∧ (B167 ^ 7) 0 0 = 189 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Item 132: `15 = 3·5`, `91 = 7·13`, `189 = 3³·7`; `29` is the largest exponent of `E₈`. -/
theorem correlator_arith :
    (15 : ℕ) = 3 * 5 ∧ (91 : ℕ) = 7 * 13 ∧ (189 : ℕ) = 3 ^ 3 * 7 ∧ [1, 7, 11, 13, 17, 19, 23, 29].getLast? = some 29 := by
  decide

/-- The number of places a Brandt certificate is not symmetric. -/
def asym {n : ℕ} (c : RH.FillM8.BrandtCert n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => c.B p.1 p.2 ≠ c.B p.2 p.1).card

/-- **The Dirac levels from the matrices** (item 146): 4 at 263, 2 at 197, 0 at 349 (167: `asym_four`). -/
theorem asym_levels : asym RH.FillM8.c263 = 4 ∧ asym RH.FillM8.c197 = 2 ∧ asym RH.ThesisCh4.c349 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Item 147: `167, 263, 347, 359, 107 ≡ 11`, `197 ≡ 5`, `349 ≡ 1 (mod 12)`; `p ≡ 11 (mod 12)` is `p ≡ 2 (mod 3)` and
`p ≡ 3 (mod 4)`. -/
theorem residues :
    167 % 12 = 11 ∧ 263 % 12 = 11 ∧ 347 % 12 = 11 ∧ 359 % 12 = 11 ∧ 107 % 12 = 11 ∧ 197 % 12 = 5 ∧ 349 % 12 = 1 ∧
      ∀ p : ℕ, p % 12 = 11 ↔ p % 3 = 2 ∧ p % 4 = 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun p => by omega⟩

/-- Items 104, 107: `κ_c = 1/(2·4·3) = 1/24`, the graph's `1/3`, ratio 8; the Wilson mass `½(κ⁻¹ − 3) = ½(x − 3)` at
`x = κ⁻¹`, zero exactly at the photon. -/
theorem wilson_arith (x : ℚ) :
    (1 : ℚ) / (2 * 4 * 3) = 1 / 24 ∧ (1 / 3 : ℚ) / (1 / 24) = 8 ∧ ((1 / 2 : ℚ) * (x - 3) = 0 ↔ x = 3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

/-- Item 124: `n log(1 + x/n) = x − x²/(2n) + x³/(3n²) − …`: at `n = 6` the coefficients `1/12` and `1/108 = 1/(9·12)`;
and `(1 + x/n)^n → e^x` (Mathlib). -/
theorem finite_spin_coeffs (x : ℝ) :
    (6 : ℚ) * (1 / 6) ^ 2 / 2 = 1 / 12 ∧ (6 : ℚ) * (1 / 6) ^ 3 / 3 = 1 / (9 * 12) ∧
      Filter.Tendsto (fun n : ℕ => (1 + x / n) ^ n) Filter.atTop (nhds (Real.exp x)) :=
  ⟨by norm_num, by norm_num, Real.tendsto_one_add_div_pow_exp x⟩

/-- Items 126, 127: `1 − 4·2 = −7`, `2 + 1 = 3`, `4·3 = 12`; the Myers–Perry spins `⌊(d − 1)/2⌋ = 3, 7, 11` at
`d = 8, 16, 24`. -/
theorem spine_arith : (1 : ℤ) - 4 * 2 = -7 ∧ 2 + 1 = 3 ∧ 4 * (2 + 1) = 12 ∧ (8 - 1) / 2 = 3 ∧ (16 - 1) / 2 = 7 ∧
    (24 - 1) / 2 = 11 := by decide

/-- Item 154: **`m_p` cancels in `λ = m_H²/(2v²)`** when `m_H = 133 m_p` and `v = r m_p`. -/
theorem quartic_cancels (mp r : ℝ) (hm : mp ≠ 0) : (133 * mp) ^ 2 / (2 * (r * mp) ^ 2) = 133 ^ 2 / (2 * r ^ 2) := by
  field_simp

/-- Item 155: `65/51 = (5/3)(13/17)`, `17 − 13 = 4`; `7/20 = 0.35`; `149 = 144 + 5`; `184 = 8·23`; `170 = 34·5`. -/
theorem table_arith : (65 : ℚ) / 51 = 5 / 3 * (13 / 17) ∧ 17 - 13 = 4 ∧ (7 : ℚ) / 20 = 0.35 ∧ (149 : ℕ) = 144 + 5 ∧
    (184 : ℕ) = 8 * 23 ∧ (170 : ℕ) = 34 * 5 := by norm_num

end RH.ThesisCh10.Clifford
