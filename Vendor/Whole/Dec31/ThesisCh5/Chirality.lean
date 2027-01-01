import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.3.9–5.3.10: the walk-order decomposition and the chirality identities

Thesis chapter 5 (September text, `new-physics@df9e46f0c`), §5.3.9, §5.3.10; work list items 147–149, 152–158.

**What the chapter computes.** The sequence `p₀ = 1, p₁ = λ, p_k = λp_{k−1} − 2p_{k−2}` summed over the eigenvalues of
each sector of `B₂(167)`. (The chapter calls it the non-backtracking count; it is the Hecke operator `T_{2^k}`, the tree's
`RH.MeasurementFrobenius.heckePowM 2`, work-list item 113.) On the golden plane `B₂(167)` acts as `goldBlock = [[0,−1],[−1,−1]]`
(`RH.Connect.BrandtGolden`, `goldBlock² + goldBlock = 1`), and the chirality amplitude is
`f_RR(k) = a₊p_k(1/φ) + a₋p_k(−φ)`, `a± = (5 ∓ √5)/20`.

**Why the numbers are what they are.** Everything on the golden plane lives in `ℤ[goldBlock] = ℤ[φ]`: since
`G² = 1 − G`, every `T_{2^k}` restricted there is `A_k + B_k·G` with the integer recursion `AB` (`heckePowM_golden`), and the
same `A_k + B_kλ` is `p_k(λ)` at each root (`pk_golden`). So the golden trace is `2A_k − B_k` at every level whose golden
plane carries `goldBlock` (the chapter's "level-independence": it is a statement about `T² + T − 1` alone), and the weights
`a±` do one thing: `a₊ + a₋ = ½` and `a₊/φ − a₋φ = −½`, so **`f_RR(k) = (A_k − B_k)/2`** (`fRR_eq`). The √5 cancels exactly
and the chirality quantum is `½`, not the chapter's `¼` (item 155, correction: every `4f_RR(k)` is even). `f_RR(2) = 0` is
the Chebyshev swap `p₂(1/φ) = −φ`, `p₂(−φ) = 1/φ` (Tom's `chebyshev_swap`), and it is the only zero for `k ≤ 30`.

**In the tree before this file.** `heckePowM` and `T4_golden`, `T8_golden` (`Dec30/MeasurementFrobenius/HeckeGalois`),
`goldBlock_golden_vendored`, `goldBlock_trace_vendored` (`Nov01/BrandtGolden`), `Spectrum167.T4_golden`. No `f_RR` and no
sector table of `T_{2^k}` were in the tree (searched the declaration index for `fRR`, `chirality`, `orbitA`, `heckePow`).
Tom's `ChiralityTheorem` and `WalkOrderSectorDecomposition` state these numbers as literal arithmetic; here they are the
traces of the tree's matrices.
-/

namespace RH.Thesis.Framework.Brandt

/-- Tom's `ChiralityTheorem.chebyshev_swap` (September Lean, standard proof), under his name. -/
theorem chebyshev_swap {R : Type*} [CommRing R] (l : R) (h : l ^ 2 + l = 1) :
    l ^ 2 - 2 = -(l + 1) := by linear_combination h

/-- Tom's `ChiralityTheorem.chebyshev_swap_sends_to_other`: `p₂` sends each golden eigenvalue to the other. -/
theorem chebyshev_swap_sends_to_other {R : Type*} [CommRing R]
    (l1 l2 : R) (hsum : l1 + l2 = -1) (_hprod : l1 * l2 = -1) (hpoly : l1 ^ 2 + l1 = 1) :
    l1 ^ 2 - 2 = l2 := by linear_combination hpoly - hsum

end RH.Thesis.Framework.Brandt

namespace RH.ThesisCh5.Chirality

open Matrix Real
open RH.MeasurementFrobenius (heckePowM)
open RH.Connect.BrandtGolden (goldBlock goldBlock_golden_vendored goldBlock_trace_vendored)
open RH.Thesis.Framework.Brandt (B167)

/-- Two consecutive coordinate pairs, iterated (linear time). -/
def ABpair : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 => ((ABpair k).2, ((ABpair k).2.2 - 2 * (ABpair k).1.1, (ABpair k).2.1 - (ABpair k).2.2 - 2 * (ABpair k).1.2))

/-- The coordinates of `T_{2^k}` in `ℤ[φ]`: `T_{2^k} = A_k + B_k·G` on the golden plane. -/
def AB (k : ℕ) : ℤ × ℤ := (ABpair k).1

theorem AB_zero : AB 0 = (1, 0) := rfl
theorem AB_one : AB 1 = (0, 1) := rfl
theorem AB_two (k : ℕ) :
    AB (k + 2) = ((AB (k + 1)).2 - 2 * (AB k).1, (AB (k + 1)).1 - (AB (k + 1)).2 - 2 * (AB k).2) := rfl

/-- **`T_{2^k}` on the golden plane is `A_k + B_k·goldBlock`**, from `goldBlock² = 1 − goldBlock` alone. -/
theorem heckePowM_golden : ∀ k, heckePowM 2 goldBlock k = (AB k).1 • 1 + (AB k).2 • goldBlock := by
  have hG : goldBlock * goldBlock = 1 - goldBlock := by
    have := goldBlock_golden_vendored; rw [sub_eq_zero] at this; rw [← this]; abel
  have key : ∀ k, heckePowM 2 goldBlock k = (AB k).1 • 1 + (AB k).2 • goldBlock ∧
      heckePowM 2 goldBlock (k + 1) = (AB (k + 1)).1 • 1 + (AB (k + 1)).2 • goldBlock := by
    intro k
    induction k with
    | zero => exact ⟨by simp [heckePowM, AB_zero], by simp [heckePowM, AB_one]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, heckePowM, ih.1, ih.2]
      simp only [AB_two, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hG, smul_sub, sub_smul]
      module
  exact fun k => (key k).1

/-- **The golden trace is `2A_k − B_k`** (`tr goldBlock = −1`). -/
theorem golden_trace (k : ℕ) : (heckePowM 2 goldBlock k).trace = 2 * (AB k).1 - (AB k).2 := by
  rw [heckePowM_golden, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, goldBlock_trace_vendored,
    Matrix.trace_one]
  simp; ring

/-- **§5.3.9, orbit-a column**: `tr T_{2^k}` on the golden plane for `k = 1, …, 10` is
`−1, −1, 0, −3, 9, 4, −25, 7, 24, −11`. -/
theorem orbitA_table :
    (List.range 10).map (fun k => (heckePowM 2 goldBlock (k + 1)).trace) = [-1, -1, 0, -3, 9, 4, -25, 7, 24, -11] := by
  simp only [golden_trace]; decide

/-- The orbit-a traces satisfy the order-4 recursion `P_k = −P_{k−1} − 3P_{k−2} − 2P_{k−3} − 4P_{k−4}` (checked to
`k = 40`). -/
theorem orbitA_recurrence :
    ∀ k < 37, 2 * (AB (k + 4)).1 - (AB (k + 4)).2 =
      -(2 * (AB (k + 3)).1 - (AB (k + 3)).2) - 3 * (2 * (AB (k + 2)).1 - (AB (k + 2)).2)
        - 2 * (2 * (AB (k + 1)).1 - (AB (k + 1)).2) - 4 * (2 * (AB k).1 - (AB k).2) := by
  decide

/-- Its characteristic polynomial is the Galois product of the two Hecke quadratics:
`x⁴ + x³ + 3x² + 2x + 4 = (x² − φ⁻¹x + 2)(x² + φx + 2)`. -/
theorem orbitA_charpoly (x : ℝ) :
    x ^ 4 + x ^ 3 + 3 * x ^ 2 + 2 * x + 4 = (x ^ 2 - goldenRatio⁻¹ * x + 2) * (x ^ 2 + goldenRatio * x + 2) := by
  have h1 : goldenRatio - goldenRatio⁻¹ = 1 := by
    rw [inv_goldenRatio]; linear_combination goldenRatio_add_goldenConj
  have h2 : goldenRatio * goldenRatio⁻¹ = 1 := mul_inv_cancel₀ goldenRatio_ne_zero
  linear_combination (-x ^ 3 - 2 * x) * h1 + x ^ 2 * h2

/-- **§5.3.9, the whole table at 167**: `tr T_{2^k}(B₂(167)) = (2^{k+1} − 1) + golden + wild`, the photon's
`σ₁(2^k) = 2^{k+1} − 1`, the golden column above, and the wild column `2, 14, 3, 10, −12, 13, 34, −72, 103, −274`. At `k = 6`:
`144 = 127 + 4 + 13`. -/
theorem sector_table :
    (List.range 10).map (fun k => (heckePowM 2 B167 (k + 1)).trace) =
      List.zipWith (· + ·) ((List.range 10).map fun k => (2 : ℤ) ^ (k + 2) - 1)
        (List.zipWith (· + ·) [-1, -1, 0, -3, 9, 4, -25, 7, 24, -11] [2, 14, 3, 10, -12, 13, 34, -72, 103, -274]) := by
  decide +kernel

/-! ## The chirality amplitude -/

/-- The scalar Hecke recursion at `q = 2`. -/
def pk {R : Type*} [CommRing R] (l : R) : ℕ → R
  | 0 => 1
  | 1 => l
  | k + 2 => l * pk l (k + 1) - 2 * pk l k

/-- **`p_k(λ) = A_k + B_kλ`** at every root of `λ² + λ = 1`. -/
theorem pk_golden {R : Type*} [CommRing R] (l : R) (hl : l ^ 2 + l = 1) :
    ∀ k, pk l k = (AB k).1 + (AB k).2 * l := by
  have key : ∀ k, pk l k = (AB k).1 + (AB k).2 * l ∧ pk l (k + 1) = (AB (k + 1)).1 + (AB (k + 1)).2 * l := by
    intro k
    induction k with
    | zero => exact ⟨by simp [pk, AB_zero], by simp [pk, AB_one]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, pk, ih.1, ih.2]
      simp only [AB_two]; push_cast
      linear_combination ((AB (k + 1)).2 : R) * hl
  exact fun k => (key k).1

noncomputable def aPlus : ℝ := (5 - √5) / 20
noncomputable def aMinus : ℝ := (5 + √5) / 20

/-- The chapter's R-sector chirality amplitude `f_RR(k) = a₊p_k(1/φ) + a₋p_k(−φ)`. -/
noncomputable def fRR (k : ℕ) : ℝ := aPlus * pk goldenRatio⁻¹ k + aMinus * pk (-goldenRatio) k

/-- **`f_RR(k) = (A_k − B_k)/2`**: the √5 of the weights cancels against the golden powers exactly. -/
theorem fRR_eq (k : ℕ) : fRR k = ((AB k).1 - (AB k).2 : ℝ) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [inv_goldenRatio, goldenConj]; ring
  have h1 : (goldenRatio⁻¹) ^ 2 + goldenRatio⁻¹ = 1 := by rw [hinv]; linear_combination h5 / 4
  have h2 : (-goldenRatio) ^ 2 + -goldenRatio = 1 := by rw [goldenRatio]; linear_combination h5 / 4
  rw [fRR, pk_golden _ h1, pk_golden _ h2, hinv, goldenRatio, aPlus, aMinus]
  linear_combination (-((AB k).2 : ℝ) / 20) * h5

/-- **(iii), corrected**: `2f_RR(k)` is an integer for every `k` (the chapter: `4f_RR(k)`). -/
theorem two_fRR_int (k : ℕ) : 2 * fRR k = (((AB k).1 - (AB k).2 : ℤ) : ℝ) := by
  rw [fRR_eq]; push_cast; ring

/-- **(ii)**: `f_RR(2) = 0`, and `k = 2` is the only zero for `1 ≤ k ≤ 30`. -/
theorem fRR_zero : fRR 2 = 0 ∧ ∀ k, 1 ≤ k → k ≤ 30 → fRR k = 0 → k = 2 := by
  have hz : ∀ k, fRR k = 0 ↔ (AB k).1 = (AB k).2 := by
    intro k; rw [fRR_eq]; constructor
    · intro h; have : ((AB k).1 : ℝ) = (AB k).2 := by linarith
      exact_mod_cast this
    · intro h; rw [h]; ring
  have hdec : ∀ k, 1 ≤ k → k ≤ 30 → (AB k).1 = (AB k).2 → k = 2 := by decide
  exact ⟨(hz 2).2 (by decide), fun k h1 h2 h => hdec k h1 h2 ((hz k).1 h)⟩

/-- **(iv) and the chapter's further values**: `2f_RR(14) = 144`, `4f_RR(11) = 56`, `4f_RR(12) = −42`, `4f_RR(17) = 488`,
`f_RR(20) = 428`. -/
theorem fRR_values :
    2 * fRR 14 = 144 ∧ 4 * fRR 11 = 56 ∧ 4 * fRR 12 = -42 ∧ 4 * fRR 17 = 488 ∧ fRR 20 = 428 := by
  have e14 : (AB 14).1 - (AB 14).2 = 144 := by decide
  have e11 : (AB 11).1 - (AB 11).2 = 28 := by decide
  have e12 : (AB 12).1 - (AB 12).2 = -21 := by decide
  have e17 : (AB 17).1 - (AB 17).2 = 244 := by decide
  have e20 : (AB 20).1 - (AB 20).2 = 856 := by decide
  have c : ∀ k (n : ℤ), (AB k).1 - (AB k).2 = n → fRR k = (n : ℝ) / 2 := by
    intro k n h; rw [fRR_eq]; rw [← h]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [c 14 _ e14]; norm_num
  · rw [c 11 _ e11]; norm_num
  · rw [c 12 _ e12]; norm_num
  · rw [c 17 _ e17]; norm_num
  · rw [c 20 _ e20]; norm_num

end RH.ThesisCh5.Chirality
