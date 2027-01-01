import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text): the Q matrices of receipts 173–180, the moving involution and the Schur resonance

From `docs/thesis_ch4_substrate_september_2026-09-25.md` §4.1.8 ("Complex time turns the sheet flip into a spiraling
involution") and §4.5.7 ("Full finite-graph derivation"); items 36 and 91 of the chapter 4 list. The objects are the tree's:
`B = RH.Connect.BrandtCharpoly.brandt167` (`B₂(167)`) and the Fricke permutation `RH.ThesisCh4.Wmat = (4 6)(7 8)`
(`Spectrum167`). The receipt's `Q` is the diagonal `Q = Q₁ + Q₂`, `Q₁ = e₄₄ − e₆₆`, `Q₂ = e₇₇ − e₈₈`, opposite signs on the
two Fricke-swapped pairs (receipt 173, `11_qm_brandt_arithmetic/sage/173_spiraling_involution_brandt.sage`).

* **The moving involution (item 36).** For any `W` with `W² = 1` and any `Q`, `J_φ = e^{iφQ} W e^{−iφQ}` has `J_φ² = 1`
  (`moving_involution_sq`); if moreover `WQW = −Q`, then `J_φ = e^{2iφQ} W` (`moving_involution_winds`): the mirror
  stays of order two while its frame winds at twice the phase. On the tree's matrices: `W² = 1`, `WQ₁W = −Q₁`,
  `WQ₂W = −Q₂`, `Q³ = Q`, `Q₁Q₂ = 0`, and `Q` is self-adjoint for the mass metric (`receipt_173_Q`). On the four active
  cells `{4, 7, 6, 8}` the hopping `A` has `charpoly x⁴ − 3x² + 1` (`active_block`), anticommutes with `Q` there, and the
  rate-lock defect `A(ω₁Q₁ + ω₂Q₂) + (ω₁Q₁ + ω₂Q₂)A` has squared entry norm `4(ω₁ − ω₂)²` (`rate_lock_defect`).
* **The Schur resonance (item 91).** With the eleven complementary cells `C`, `det(3I − C) = 1044` (`det_complement`, from an
  exact `LU` factorisation), the self-energy at `z = 3` is `Σ(3) = L(3I − C)⁻¹K = [[M, M], [M, M]]`,
  `M = [[27/29, 2/29], [2/29, 25/58]]` (`self_energy`), and by block elimination (Mathlib's `det_fromBlocks₂₂`)
  **`det(3I − B − qQ) = 36 q²(29 q² − 165)`** for every `q` (`resonance_det`): the second zero at `q² = 165/29`.
  In the Fricke-even / odd coordinates the reduced blocks are `K₊ = 3 − T − 2M = (33/29)[[1, −1], [−1, 1]]`,
  `K₋ = 3 + T = [[3, 1], [1, 4]]` (`schur_blocks`), and `1044 · det 𝒦(q) = 36q²(29q² − 165)` with
  `𝒦(q) = [[K₊, −q], [−q, K₋]]` (`schur_mechanism`).

**What it teaches.** The resonance `ω² = 165/29` of receipt 173 is not an isolated-sector effect: the isolated active path
has `D_ω² = A² + ω²` (a gap that only grows), and the second zero comes entirely from the self-energy of the eleven cells
it is attached to, whose even block is the rank-one Laplacian `(33/29)[[1, −1], [−1, 1]]`. Block elimination makes the
full 15-cell determinant a 4 × 4 one times `det(3I − C) = 1044 = 36 · 29`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh4.QMatrix

open Matrix

local notation "Bc" => RH.Connect.BrandtCharpoly.brandt167

/-! ## The moving involution, for any `W` and `Q` -/

theorem moving_involution_sq {n : Type*} [Fintype n] [DecidableEq n] (W Q : Matrix n n ℂ) (hW : W * W = 1) (φ : ℝ) :
    (NormedSpace.exp ((Complex.I * φ) • Q) * W * NormedSpace.exp (-((Complex.I * φ) • Q))) *
      (NormedSpace.exp ((Complex.I * φ) • Q) * W * NormedSpace.exp (-((Complex.I * φ) • Q))) = 1 := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  set X := (Complex.I * φ) • Q
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)), neg_add_cancel, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel, NormedSpace.exp_zero]
  calc _ = NormedSpace.exp X * W * (NormedSpace.exp (-X) * NormedSpace.exp X) * W * NormedSpace.exp (-X) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_assoc (NormedSpace.exp X) W W, hW, Matrix.mul_one, h2]

theorem moving_involution_winds {n : Type*} [Fintype n] [DecidableEq n] (W Q : Matrix n n ℂ) (hW : W * W = 1)
    (hQ : W * Q * W = -Q) (φ : ℝ) :
    NormedSpace.exp ((Complex.I * φ) • Q) * W * NormedSpace.exp (-((Complex.I * φ) • Q)) =
      NormedSpace.exp ((2 * Complex.I * φ) • Q) * W := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hu : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (Matrix.isUnit_det_of_right_inverse hW)
  have hinv : W⁻¹ = W := Matrix.inv_eq_left_inv hW
  -- `W e^{−X} W = e^{W(−X)W⁻¹} = e^{X}`
  have hc : W * NormedSpace.exp (-((Complex.I * φ) • Q)) * W⁻¹ = NormedSpace.exp ((Complex.I * φ) • Q) := by
    rw [← Matrix.exp_conj W _ hu, hinv]
    congr 1
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hQ, smul_neg, neg_neg]
  have hc' : W * NormedSpace.exp (-((Complex.I * φ) • Q)) = NormedSpace.exp ((Complex.I * φ) • Q) * W := by
    rw [← hc, hinv, Matrix.mul_assoc, hW, Matrix.mul_one]
  rw [Matrix.mul_assoc, hc', ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 3
  ring

/-! ## The receipt's `Q` on the tree's `B₂(167)` and Fricke `W` -/

def Q₁ : Matrix (Fin 15) (Fin 15) ℤ := diagonal ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
def Q₂ : Matrix (Fin 15) (Fin 15) ℤ := diagonal ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0]
def Q : Matrix (Fin 15) (Fin 15) ℤ := Q₁ + Q₂

/-- The Eichler mass weights `(2, 1, …, 1, 3, 1, 1, 1)` times 6 (so `G = diag(1/w)` up to `1/6`). -/
def Gm : Matrix (Fin 15) (Fin 15) ℤ := diagonal ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

/-- **Receipt 173's `Q`**: `W² = 1`, `WQ₁W = −Q₁`, `WQ₂W = −Q₂`, `Q₁Q₂ = 0`, `Q³ = Q`, `GQ = QᵀG`, and `B` is
self-adjoint for `G` (`GB = BᵀG`). -/
theorem receipt_173_Q :
    Wmat * Wmat = 1 ∧ Wmat * Q₁ * Wmat = -Q₁ ∧ Wmat * Q₂ * Wmat = -Q₂ ∧ Wmat * Q * Wmat = -Q ∧ Q₁ * Q₂ = 0 ∧
      Q * Q * Q = Q ∧ Gm * Q = Qᵀ * Gm ∧ Gm * Bc = Bcᵀ * Gm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The active cells in the receipt's order `4, 7, 6, 8` and the eleven others. -/
def act : Fin 4 → Fin 15 := ![4, 7, 6, 8]
def rest : Fin 11 → Fin 15 := ![0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14]

/-- **The active path**: on `{4, 7, 6, 8}`, `B` is `[[0, T], [T, 0]]` with `T = [[0, 1], [1, 1]]`, `Q = diag(1, 1, −1, −1)`,
and `PBP` anticommutes with `Q`. -/
theorem active_block :
    Matrix.submatrix Bc act act = !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0] ∧
      Q.submatrix act act = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] ∧
      Matrix.submatrix Bc act act * Q.submatrix act act + Q.submatrix act act * Matrix.submatrix Bc act act = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The active hopping satisfies `A⁴ − 3A² + 1 = 0` (`x⁴ − 3x² + 1 = (x² + x − 1)(x² − x − 1)`). -/
theorem active_golden :
    Matrix.submatrix Bc act act * Matrix.submatrix Bc act act * Matrix.submatrix Bc act act * Matrix.submatrix Bc act act
      - 3 • (Matrix.submatrix Bc act act * Matrix.submatrix Bc act act) + 1 = 0 := by decide +kernel

/-- **The rate-lock defect** `A(ω₁Q₁ + ω₂Q₂) + (ω₁Q₁ + ω₂Q₂)A` on the active path: squared entry norm `4(ω₁ − ω₂)²`, zero
exactly for locked rates. -/
theorem rate_lock_defect (ω₁ ω₂ : ℚ) :
    ∑ i, ∑ j, ((!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ) *
        !![ω₁, 0, 0, 0; 0, ω₂, 0, 0; 0, 0, -ω₁, 0; 0, 0, 0, -ω₂] +
      !![ω₁, 0, 0, 0; 0, ω₂, 0, 0; 0, 0, -ω₁, 0; 0, 0, 0, -ω₂] *
        (!![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ)) i j ^ 2 =
      4 * (ω₁ - ω₂) ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-! ## The Schur resonance -/

/-- `Fin 4 ⊕ Fin 11 ≃ Fin 15`: active cells first. -/
def split : Fin 4 ⊕ Fin 11 ≃ Fin 15 where
  toFun := Sum.elim act rest
  invFun := ![.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inr 4, .inl 2, .inl 1, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8,
    .inr 9, .inr 10]
  left_inv := by decide
  right_inv := by decide

/-- `3I − B` over `ℤ`. -/
def LB : Matrix (Fin 15) (Fin 15) ℤ := 3 • 1 - Bc

/-- `3I − B − qQ`, over `ℚ`. -/
def H (q : ℚ) : Matrix (Fin 15) (Fin 15) ℚ := LB.map Int.cast - q • Q.map Int.cast

/-- The active block `3I − A` and `Q` there. -/
def Aa : Matrix (Fin 4) (Fin 4) ℚ := !![3, 0, 0, -1; 0, 3, -1, -1; 0, -1, 3, 0; -1, -1, 0, 3]
def Qa : Matrix (Fin 4) (Fin 4) ℚ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- `−L = (3I − B)[act, rest]`, `−K = (3I − B)[rest, act]`, and `3I − C` on the eleven complementary cells. -/
def Lm : Matrix (Fin 4) (Fin 11) ℚ := (LB.submatrix act rest).map Int.cast
def Km : Matrix (Fin 11) (Fin 4) ℚ := (LB.submatrix rest act).map Int.cast
def Dq : Matrix (Fin 11) (Fin 11) ℚ := (LB.submatrix rest rest).map Int.cast

def Dinv : Matrix (Fin 11) (Fin 11) ℚ := !![(121/116 : ℚ), (63/58 : ℚ), (47/58 : ℚ), (21/58 : ℚ), (5/58 : ℚ), (31/58 : ℚ), (15/58 : ℚ), (47/174 : ℚ), (31/58 : ℚ), (3/58 : ℚ), (9/58 : ℚ); (63/116 : ℚ), (63/58 : ℚ), (47/58 : ℚ), (21/58 : ℚ), (5/58 : ℚ), (31/58 : ℚ), (15/58 : ℚ), (47/174 : ℚ), (31/58 : ℚ), (3/58 : ℚ), (9/58 : ℚ); (47/116 : ℚ), (47/58 : ℚ), (235/174 : ℚ), (47/174 : ℚ), (25/174 : ℚ), (155/174 : ℚ), (25/58 : ℚ), (235/522 : ℚ), (155/174 : ℚ), (5/58 : ℚ), (15/58 : ℚ); (21/116 : ℚ), (21/58 : ℚ), (47/174 : ℚ), (79/174 : ℚ), (5/174 : ℚ), (31/174 : ℚ), (5/58 : ℚ), (47/522 : ℚ), (31/174 : ℚ), (1/58 : ℚ), (3/58 : ℚ); (5/116 : ℚ), (5/58 : ℚ), (25/174 : ℚ), (5/174 : ℚ), (73/174 : ℚ), (35/174 : ℚ), (15/58 : ℚ), (25/522 : ℚ), (35/174 : ℚ), (3/58 : ℚ), (9/58 : ℚ); (31/116 : ℚ), (31/58 : ℚ), (155/174 : ℚ), (31/174 : ℚ), (35/174 : ℚ), (217/174 : ℚ), (35/58 : ℚ), (155/522 : ℚ), (217/174 : ℚ), (7/58 : ℚ), (21/58 : ℚ); (15/116 : ℚ), (15/58 : ℚ), (25/58 : ℚ), (5/58 : ℚ), (15/58 : ℚ), (35/58 : ℚ), (45/58 : ℚ), (25/174 : ℚ), (35/58 : ℚ), (9/58 : ℚ), (27/58 : ℚ); (47/116 : ℚ), (47/58 : ℚ), (235/174 : ℚ), (47/174 : ℚ), (25/174 : ℚ), (155/174 : ℚ), (25/58 : ℚ), (409/522 : ℚ), (155/174 : ℚ), (5/58 : ℚ), (15/58 : ℚ); (31/116 : ℚ), (31/58 : ℚ), (155/174 : ℚ), (31/174 : ℚ), (35/174 : ℚ), (217/174 : ℚ), (35/58 : ℚ), (155/522 : ℚ), (391/174 : ℚ), (7/58 : ℚ), (21/58 : ℚ); (3/116 : ℚ), (3/58 : ℚ), (5/58 : ℚ), (1/58 : ℚ), (3/58 : ℚ), (7/58 : ℚ), (9/58 : ℚ), (5/174 : ℚ), (7/58 : ℚ), (25/58 : ℚ), (17/58 : ℚ); (9/116 : ℚ), (9/58 : ℚ), (15/58 : ℚ), (3/58 : ℚ), (9/58 : ℚ), (21/58 : ℚ), (27/58 : ℚ), (5/58 : ℚ), (21/58 : ℚ), (17/58 : ℚ), (51/58 : ℚ)]

theorem Dq_mul_Dinv : Dq * Dinv = 1 := by decide +kernel

def Lo : Matrix (Fin 11) (Fin 11) ℚ := !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (-1/2 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (-1/2 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (-1/2 : ℚ), (-1/5 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (-2/5 : ℚ), (-1/12 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (-12/31 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (-6/5 : ℚ), (-1/4 : ℚ), (0 : ℚ), (-15/31 : ℚ), (-45/212 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-12/31 : ℚ), (-9/53 : ℚ), (-40/321 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-93/212 : ℚ), (-5/107 : ℚ), (-7/17 : ℚ), (-1/3 : ℚ), (1 : ℚ)]
def Up : Matrix (Fin 11) (Fin 11) ℚ := !![(2 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (2 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (5/2 : ℚ), (-1/2 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (12/5 : ℚ), (0 : ℚ), (-1/5 : ℚ), (0 : ℚ), (-1/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (31/12 : ℚ), (-1 : ℚ), (-5/12 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (212/93 : ℚ), (-5/31 : ℚ), (-12/31 : ℚ), (0 : ℚ), (-1 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (321/212 : ℚ), (-30/53 : ℚ), (0 : ℚ), (-45/212 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (51/107 : ℚ), (0 : ℚ), (-21/107 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (-1 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (58/51 : ℚ)]

theorem lu : Dq = Lo * Up := by decide +kernel

theorem Lo_tri : Loᵀ.BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Lo, Matrix.transpose_apply]

theorem Up_tri : Up.BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Up]
theorem Lo_diag : ∏ i, Loᵀ i i = 1 := by simp [Fin.prod_univ_succ, Lo]
theorem Up_diag : ∏ i, Up i i = 1044 := by simp [Fin.prod_univ_succ, Up]; norm_num

/-- **`det(3I − C) = 1044`** (`= 36 · 29`), from the exact factorisation `3I − C = L·U`. -/
theorem det_complement : Dq.det = 1044 := by
  rw [lu, Matrix.det_mul, ← Matrix.det_transpose Lo,
    Matrix.det_of_upperTriangular Lo_tri, Matrix.det_of_upperTriangular Up_tri, Lo_diag, Up_diag, one_mul]

/-- **The self-energy at `z = 3`**: `Σ(3) = L(3I − C)⁻¹K = [[M, M], [M, M]]`, `M = [[27/29, 2/29], [2/29, 25/58]]`. -/
theorem self_energy : Lm * Dinv * Km = !![27/29, 2/29, 27/29, 2/29; 2/29, 25/58, 2/29, 25/58;
    27/29, 2/29, 27/29, 2/29; 2/29, 25/58, 2/29, 25/58] := by decide +kernel

theorem LB_act : LB.submatrix act act = !![3, 0, 0, -1; 0, 3, -1, -1; 0, -1, 3, 0; -1, -1, 0, 3] := by decide +kernel
theorem Q_act : Q.submatrix act act = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by decide +kernel
theorem Q_off : (∀ i j, Q (act i) (rest j) = 0) ∧ (∀ i j, Q (rest i) (act j) = 0) ∧ ∀ i j, Q (rest i) (rest j) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem H_blocks (q : ℚ) : (H q).submatrix split split = fromBlocks (Aa - q • Qa) Lm Km Dq := by
  obtain ⟨o1, o2, o3⟩ := Q_off
  ext (i | i) (j | j)
  · have e1 := congrFun (congrFun LB_act i) j
    have e2 := congrFun (congrFun Q_act i) j
    simp only [Matrix.submatrix_apply] at e1 e2
    simp only [H, split, Equiv.coe_fn_mk, Matrix.submatrix_apply, Sum.elim_inl, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, e1, e2, Aa, Qa]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [H, split, Equiv.coe_fn_mk, Matrix.submatrix_apply, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₂, o1, Lm, Int.cast_zero, mul_zero, sub_zero]
  · simp only [H, split, Equiv.coe_fn_mk, Matrix.submatrix_apply, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₂₁, o2, Km, Int.cast_zero, mul_zero, sub_zero]
  · simp only [H, split, Equiv.coe_fn_mk, Matrix.submatrix_apply, Sum.elim_inr, Matrix.sub_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₂₂, o3, Dq, Int.cast_zero, mul_zero, sub_zero]

theorem sa4 : Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
    Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (3 : Fin 4) 2 = 2 ∧ Fin.succAbove (1 : Fin 4) 0 = 0 ∧
    Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧ Fin.succAbove (3 : Fin 4) 0 = 0 ∧
    Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧ Fin.succAbove (0 : Fin 4) 2 = 3 := by
  decide

/-- **`det(3I − B − qQ) = 36 q²(29 q² − 165)`** for every `q`, by block elimination of the eleven complementary cells. -/
theorem resonance_det (q : ℚ) : (H q).det = 36 * q ^ 2 * (29 * q ^ 2 - 165) := by
  letI : Invertible Dq := invertibleOfRightInverse Dq Dinv Dq_mul_Dinv
  rw [← Matrix.det_submatrix_equiv_self split, H_blocks, Matrix.det_fromBlocks₂₂, det_complement,
    invOf_eq_right_inv Dq_mul_Dinv, self_energy]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := sa4
  simp only [Aa, Qa]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  ring

/-- **The reduced blocks**: `K₊ = 3 − T − 2M = (33/29)[[1, −1], [−1, 1]]` and `K₋ = 3 + T = [[3, 1], [1, 4]]`, with
`T = [[0, 1], [1, 1]]` and `M` the self-energy block. -/
theorem schur_blocks :
    (!![3, 0; 0, 3] - !![0, 1; 1, 1] - 2 • !![27/29, 2/29; 2/29, 25/58] : Matrix (Fin 2) (Fin 2) ℚ) =
        !![33/29, -33/29; -33/29, 33/29] ∧
      (!![3, 0; 0, 3] + !![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) = !![3, 1; 1, 4] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **The mechanism**: `1044 · det 𝒦(q) = 36 q²(29 q² − 165)` for `𝒦(q) = [[K₊, −q], [−q, K₋]]`. -/
theorem schur_mechanism (q : ℚ) :
    1044 * (!![33/29, -33/29, -q, 0; -33/29, 33/29, 0, -q; -q, 0, 3, 1; 0, -q, 1, 4] : Matrix (Fin 4) (Fin 4) ℚ).det =
      36 * q ^ 2 * (29 * q ^ 2 - 165) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := sa4
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  ring

/-! ## Item 148: the complex-time exit amplitude -/

/-- `H(ω₁, ω₂) = (3I − B) − ω₁Q₁ − ω₂Q₂` over any commutative ring. -/
def Hω {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Matrix (Fin 15) (Fin 15) R :=
  (3 • 1 - Bc).map (Int.cast) - ω₁ • Q₁.map (Int.cast) - ω₂ • Q₂.map (Int.cast)

/-- The output projection `I − Q²`: zero on the active cells `4, 6, 7, 8`. -/
def Pout {R : Type*} [CommRing R] : Matrix (Fin 15) (Fin 15) R :=
  diagonal ![1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]

def hv1 {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Fin 15 → R := ![0, 0, 0, 0, -ω₁, 0, ω₁, -ω₂, ω₂, 0, 0, 0, 0, 0, 0]

def hv2 {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Fin 15 → R :=
  ![0, 0, 0, 0, ω₁ ^ 2 - 3 * ω₁ - ω₂, 0, ω₁ ^ 2 + 3 * ω₁ + ω₂, ω₂ ^ 2 - ω₁ - 4 * ω₂, ω₂ ^ 2 + ω₁ + 4 * ω₂, 0, 0, 0, 0,
    0, 0]

def hv3 {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Fin 15 → R :=
  ![0, 0, 0, -2 * ω₁ ^ 2, -ω₁ ^ 3 + 6 * ω₁ ^ 2 + ω₁ * ω₂ - ω₂ ^ 2 - 10 * ω₁ - 7 * ω₂, -2 * ω₁ ^ 2,
    ω₁ ^ 3 + 6 * ω₁ ^ 2 + ω₁ * ω₂ - ω₂ ^ 2 + 10 * ω₁ + 7 * ω₂,
    -ω₂ ^ 3 - ω₁ ^ 2 + ω₁ * ω₂ + 6 * ω₂ ^ 2 - 7 * ω₁ - 17 * ω₂,
    ω₂ ^ 3 - ω₁ ^ 2 + ω₁ * ω₂ + 6 * ω₂ ^ 2 + 7 * ω₁ + 17 * ω₂, 0, 0, 0, 0, -2 * ω₂ ^ 2, 0]


theorem Hω_apply {R : Type*} [CommRing R] (ω₁ ω₂ : R) (i j : Fin 15) :
    Hω ω₁ ω₂ i j = (LB i j : R) - ω₁ * (Q₁ i j : R) - ω₂ * (Q₂ i j : R) := by
  simp [Hω, LB]

theorem step {R : Type*} [CommRing R] (ω₁ ω₂ : R) (v w : Fin 15 → R)
    (h : ∀ i, ∑ j, ((LB i j : R) - ω₁ * (Q₁ i j : R) - ω₂ * (Q₂ i j : R)) * v j = w i) : Hω ω₁ ω₂ *ᵥ v = w := by
  funext i; simp only [Matrix.mulVec, dotProduct, Hω_apply]; exact h i

theorem LB_rows : LB = !![2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 3, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0; 0, -1, 0, 3, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 3, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, -1, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, -1, 0, 0, -1, 3, 0, 0, 0, 0, -1, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0, 3, -1, 0, -1, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 3, 0, 0, 0, -1; 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 3, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 2] := by decide +kernel

theorem H_one {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Hω ω₁ ω₂ *ᵥ (fun _ => 1) = hv1 ω₁ ω₂ := by
  apply step; intro i
  fin_cases i <;> simp [LB_rows, Q₁, Q₂, hv1, Fin.sum_univ_succ, diagonal] <;> ring

theorem H_hv1 {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Hω ω₁ ω₂ *ᵥ hv1 ω₁ ω₂ = hv2 ω₁ ω₂ := by
  apply step; intro i
  fin_cases i <;> simp [LB_rows, Q₁, Q₂, hv1, hv2, Fin.sum_univ_succ, diagonal] <;> ring

theorem H_hv2 {R : Type*} [CommRing R] (ω₁ ω₂ : R) : Hω ω₁ ω₂ *ᵥ hv2 ω₁ ω₂ = hv3 ω₁ ω₂ := by
  apply step; intro i
  fin_cases i <;> simp [LB_rows, Q₁, Q₂, hv2, hv3, Fin.sum_univ_succ, diagonal] <;> ring

/-- **Item 148, the exit amplitude.** `Π_out H𝟏 = Π_out H²𝟏 = 0` and `Π_out H³𝟏 = −2(ω₁²u + ω₂²v)` with the two channels
`u = e₃ + e₅`, `v = e₁₃`, and no `ω₁ω₂` term: since `e^{−zH} = Σ (−z)ᵏHᵏ/k!`, the first driven output is
`Π_out e^{−zH}𝟏 = (z³/3)(ω₁²u + ω₂²v) + O(z⁴)`. -/
theorem exit_amplitude {R : Type*} [CommRing R] (ω₁ ω₂ : R) :
    Pout *ᵥ (Hω ω₁ ω₂ *ᵥ (fun _ => 1)) = 0 ∧
      Pout *ᵥ (Hω ω₁ ω₂ *ᵥ (Hω ω₁ ω₂ *ᵥ (fun _ => 1))) = 0 ∧
      Pout *ᵥ (Hω ω₁ ω₂ *ᵥ (Hω ω₁ ω₂ *ᵥ (Hω ω₁ ω₂ *ᵥ (fun _ => 1)))) =
        (-2 * ω₁ ^ 2) • (Pi.single 3 1 + Pi.single 5 1) + (-2 * ω₂ ^ 2) • Pi.single 13 1 := by
  rw [H_one, H_hv1, H_hv2]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [Pout, hv1, hv2, hv3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, diagonal, Pi.single_apply]

end RH.ThesisCh4.QMatrix

#print axioms RH.ThesisCh4.QMatrix.moving_involution_sq
#print axioms RH.ThesisCh4.QMatrix.moving_involution_winds
#print axioms RH.ThesisCh4.QMatrix.receipt_173_Q
#print axioms RH.ThesisCh4.QMatrix.active_block
#print axioms RH.ThesisCh4.QMatrix.active_golden
#print axioms RH.ThesisCh4.QMatrix.rate_lock_defect
#print axioms RH.ThesisCh4.QMatrix.det_complement
#print axioms RH.ThesisCh4.QMatrix.self_energy
#print axioms RH.ThesisCh4.QMatrix.resonance_det
#print axioms RH.ThesisCh4.QMatrix.schur_blocks
#print axioms RH.ThesisCh4.QMatrix.schur_mechanism
#print axioms RH.ThesisCh4.QMatrix.exit_amplitude
