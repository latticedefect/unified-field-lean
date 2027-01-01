import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Nov01.Connect167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10 §10.1.6, §10.2.2, §10.4.2: the three colours of `B₂(167)`

Thesis chapter 10 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2027-01-01_thesis_ch10_lean_todo.md`,
items 60–68, 76, 83, 85, 87, 90, 91, 135, 136.

**The colouring.** The chapter's `R/G/B_c` (its Appendix E §E.4) is not written out in chapter 10. On the tree's `B167`
it is `R = {0, 2, 3, 5, 7, 12, 14}`, `G = {1, 4, 6, 9, 11, 13}`, `B_c = {8, 10}` (`col`): `G` is ThesisDirac's `green`
(`RH.ThesisDirac.green_proper`), and among the proper colourings with that green class this one and its Frobenius image
(7 ↔ 8) are the only ones with the chapter's commutator norms `178, 20, 20`. With it every integer of §10.1.6 and §10.4.2
comes out of the matrix: `proper`, `coarsened_invariants`, `M3_eq`, `commutator_norms`.

**What the numbers are.** The chapter's `M_k` is not `B^k` coarsened but the non-backtracking `p_k(B)`
(`p_k = Bp_{k−1} − 2p_{k−2}`, the tree's Hecke `T_{2^k}`); with `B^k` the `M₃` block would be `[[52, 112, 25], …]`.
`p_k(3) = 2^{k+1} − 1` (`eisenstein_mersenne`) is the photon's share at every order. The golden plane
`span(e₄ − e₆, e₇ − e₈)` (Frobenius −1, `RH.Thesis.FLT167.frobMat_minus_vectors`) has `4, 6` green, `7` red and `8` in
`B_c`, so every golden vector has sector sums `(x, 0, −x)` (`golden_sector_sums`): the chapter's "G-blind chirality". Of the
three colour parts of the step only green commutes with the Fricke involution (`only_green_commutes`), the chapter's caveat.

**Triviality check.** Each statement is one matrix computed from `B167` and `col`; the colouring is a choice (item list:
"found by running over the proper colourings"), so `det M₁ = 225` and the rest are facts of this colouring, not of the graph.
-/

namespace RH.ThesisCh10.Colour

open Matrix
open RH.Thesis.Framework.Brandt (B167)

/-- The colour of each class: `0 = R`, `1 = G`, `2 = B_c`. -/
def col : Fin 15 → Fin 3 := ![0, 1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 1, 0, 1, 0]

/-- **A proper colouring**: no step of `B₂(167)` joins two different classes of one colour. -/
theorem proper : ∀ i j : Fin 15, i ≠ j → col i = col j → B167 i j = 0 := by
  have h : (Finset.univ.filter fun p : Fin 15 × Fin 15 => p.1 ≠ p.2 ∧ col p.1 = col p.2 ∧ B167 p.1 p.2 ≠ 0).card = 0 := by
    decide
  intro i j hij hc
  by_contra hb
  have : (i, j) ∈ Finset.univ.filter fun p : Fin 15 × Fin 15 => p.1 ≠ p.2 ∧ col p.1 = col p.2 ∧ B167 p.1 p.2 ≠ 0 := by
    simp [hij, hc, hb]
  rw [Finset.card_eq_zero] at h; rw [h] at this; simp at this

/-- The sizes `7, 6, 2`. -/
theorem sizes : (Finset.univ.filter fun i => col i = 0).card = 7 ∧ (Finset.univ.filter fun i => col i = 1).card = 6 ∧
    (Finset.univ.filter fun i => col i = 2).card = 2 := by decide

/-- The part of the step landing on colour `a`: `B_X[i, j] = B[i, j]` if `j ∈ X`. -/
def part (a : Fin 3) : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if col j = a then B167 i j else 0

/-- **`B = B_R + B_G + B_{B_c}`** (item 85). -/
theorem split_sum : part 0 + part 1 + part 2 = B167 := by decide +kernel

/-- The non-backtracking walk matrices `p₀ = 1`, `p₁ = B`, `p_k = Bp_{k−1} − 2p_{k−2}`. -/
def pk : ℕ → Matrix (Fin 15) (Fin 15) ℤ
  | 0 => 1
  | 1 => B167
  | k + 2 => B167 * pk (k + 1) - 2 • pk k

/-- Coarsening along the colours: `M[a, b] = Σ_{col i = a, col j = b} M[i, j]`. -/
def coarse (M : Matrix (Fin 15) (Fin 15) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a b => ∑ i, ∑ j, if col i = a ∧ col j = b then M i j else 0

/-- The chapter's `M_k`. -/
def Mk (k : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := coarse (pk k)

theorem M1_eq : Mk 1 = !![4, 14, 3; 15, 0, 3; 3, 3, 0] := by decide +kernel
theorem M2_eq : Mk 2 = !![33, 9, 7; 8, 29, 5; 7, 5, 2] := by decide +kernel
/-- **`M₃`** (item 68): `[[36, 56, 13], [59, 19, 12], [13, 10, 7]]`. -/
theorem M3_eq : Mk 3 = !![36, 56, 13; 59, 19, 12; 13, 10, 7] := by decide +kernel
theorem M4_eq : Mk 4 = !![119, 67, 31; 72, 89, 25; 29, 25, 8] := by decide +kernel
theorem M6_eq : Mk 6 = !![419, 342, 128; 354, 299, 109; 119, 93, 42] := by decide +kernel

/-- **The coarsened invariants** (item 66): `det M₁ = 225 = H(167)²`, `Tr M₂ = 64`, `Tr M₄ = 216 = 6³`,
`det M₆ = 25273 = 127 · 199`. -/
theorem coarsened_invariants :
    (Mk 1).det = 225 ∧ (Mk 2).trace = 64 ∧ (Mk 4).trace = 216 ∧ (Mk 6).det = 25273 ∧
      (225 : ℤ) = 15 ^ 2 ∧ (216 : ℤ) = 6 ^ 3 ∧ (25273 : ℤ) = 127 * 199 ∧ (127 : ℤ) = 2 ^ 7 - 1 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [M1_eq, det_fin_three]; simp
  · rw [M2_eq, trace_fin_three]; simp
  · rw [M4_eq, trace_fin_three]; simp
  · rw [M6_eq, det_fin_three]; simp

/-- **`charpoly M₁ = x³ − 4x² − 228x − 225`** (item 67), `228 = 12 · 19`. -/
theorem M1_charpoly (x : ℤ) :
    (Matrix.diagonal (fun _ => x) - Mk 1).det = x ^ 3 - 4 * x ^ 2 - 228 * x - 225 ∧ (228 : ℤ) = 12 * 19 := by
  refine ⟨?_, by norm_num⟩
  have h : Matrix.diagonal (fun _ => x) - Mk 1 = !![x - 4, -14, -3; -15, x, -3; -3, -3, x] := by
    rw [M1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  rw [h, det_fin_three]
  simp
  ring

/-- The scalar Chebyshev recursion `p_k(λ)`. -/
def pS (l : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => l
  | k + 2 => l * pS l (k + 1) - 2 * pS l k

/-- **The photon's value `p_k(3) = 2^{k+1} − 1`** at every order (item 61, Tom's `eisenstein_mersenne`). -/
theorem eisenstein_mersenne (k : ℕ) : pS 3 k = 2 ^ (k + 1) - 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, ih =>
      simp only [pS]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- The sector sums of a vector. -/
def secSum (v : Fin 15 → ℤ) (a : Fin 3) : ℤ := ∑ i, if col i = a then v i else 0

/-- **The golden plane is G-blind** (item 62): every `x(e₄ − e₆) + y(e₇ − e₈)` has sector sums `(y, 0, −y)`. -/
theorem golden_sector_sums (x y : ℤ) :
    let v := x • (Pi.single 4 1 - Pi.single 6 1) + y • (Pi.single 7 1 - Pi.single 8 1)
    secSum v 0 = y ∧ secSum v 1 = 0 ∧ secSum v 2 = -y := by
  simp only [secSum, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [col, Fin.ext_iff]

/-- **Only `B_G` commutes with the Fricke involution** (item 91). -/
theorem only_green_commutes :
    RH.Thesis.FLT167.frobMat * part 1 = part 1 * RH.Thesis.FLT167.frobMat ∧
      RH.Thesis.FLT167.frobMat * part 0 ≠ part 0 * RH.Thesis.FLT167.frobMat ∧
      RH.Thesis.FLT167.frobMat * part 2 ≠ part 2 * RH.Thesis.FLT167.frobMat := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> decide +kernel

/-- The squared Frobenius norm. -/
def fro (M : Matrix (Fin 15) (Fin 15) ℤ) : ℤ := ∑ i, ∑ j, M i j ^ 2

/-- **The colour-commutator curvature** (item 135): `‖[B_R, B_G]‖² = 178`, `‖[B_R, B_{B_c}]‖² = 20`,
`‖[B_G, B_{B_c}]‖² = 20`, total `218 = 2 · 109`. -/
theorem commutator_norms :
    fro (part 0 * part 1 - part 1 * part 0) = 178 ∧ fro (part 0 * part 2 - part 2 * part 0) = 20 ∧
      fro (part 1 * part 2 - part 2 * part 1) = 20 ∧ (178 + 20 + 20 : ℤ) = 2 * 109 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num⟩

/-- Item 136: `¼ · 218 = 109/2`, `109 = 107 + 2`. -/
theorem commutator_arith : (218 : ℚ) / 4 = 109 / 2 ∧ (109 : ℕ) = 107 + 2 := by norm_num

/-- Items 76, 83, 87, 90: `264 = 12 · 2 · 11`; `240/20 = 12`; `225 = 144 + 81`, `(9, 12, 15) = 3 · (3, 4, 5)`;
`gl(15)` under `13 + 2`: `225 = 169 + 26 + 26 + 4`, `26 + 26 = 52`; `4 = 3 + 1`, `12 = 8 + 4`. -/
theorem framework_arith :
    (264 : ℕ) = 12 * 2 * 11 ∧ (240 : ℕ) / 20 = 12 ∧ (225 : ℕ) = 144 + 81 ∧ 9 ^ 2 + 12 ^ 2 = 15 ^ 2 ∧
      (9, 12, 15) = (3 * 3, 3 * 4, 3 * 5) ∧ (13 + 2) ^ 2 = 13 ^ 2 + 2 * 13 * 2 + 2 ^ 2 ∧ 13 ^ 2 = 169 ∧ 13 * 2 = 26 ∧
      26 + 26 = 52 ∧ 2 ^ 2 = 3 + 1 ∧ 12 = 8 + 4 := by decide

end RH.ThesisCh10.Colour
