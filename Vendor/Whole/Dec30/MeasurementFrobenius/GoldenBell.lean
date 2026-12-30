import Mathlib
import Definitions.Def_RH_Lattice_BrandtGolden
import Vendor.Whole.Dec30.MeasurementFrobenius.Readout

/-!
# Entanglement built from the golden block, and why the Frobenius measurement leaves it alone

Tom, 2026-12-30: "and entanglement built off the lean". thesis_final chapter 11 §11.5.2d–e builds a Bell pair from the golden
sector of `B₂(167)`. Here it is built from the tree's own golden block, `RH.Connect.BrandtGolden.goldBlock = [[0, −1], [−1, −1]]`,
the matrix of `B₂(167)` on the Frobenius-odd plane `(gold1, gold2)` (`brandt_on_golden`, `frob_minus_space`).

* **The qubit's observables from the block.** `M = 2A + 1` and `N = JM` (`J` the quarter turn) satisfy `M² = N² = 5` and
  `MN + NM = 0` (`M_sq`, `N_sq`, `M_anticomm_N`), so `Z = M/√5`, `X = N/√5` are two anticommuting involutions
  (`Z_sq`, `X_sq`, `Z_anticomm_X`): the Pauli pair of the golden qubit. `Z` is the block's own energy, centred and normalised
  (`M_eq`); `X` exchanges the two golden eigenvalues, `X A X = −1 − A` (`X_conj_A`), the Galois swap `1/φ ↔ −φ`.
* **The Bell state is forced.** On two golden qubits the matching energy `H = 2 − Z⊗Z − X⊗X` is rational
  (`Z⊗Z = M⊗M/5`). It is positive (`H_nonneg`), it kills the Bell vector `ω = e₀₀ + e₁₁` (`H_omega`), and nothing else
  (`H_ker`): any state with zero matching energy is a multiple of `ω`. Its other eigenvalues are `2, 2, 4` (`H_eigen_two_a`,
  `H_eigen_two_b`, `H_eigen_four`).
* **Maximal violation.** With `A₀ = Z`, `A₁ = X`, `B₀ = (Z + X)/√2`, `B₁ = (Z − X)/√2` and the Bell state's correlation
  `E(C, D) = ½ ω·(C⊗D)ω` (`corr_eq`: `½ Σ Cᵢⱼ Dᵢⱼ`), `E₀₀ + E₀₁ + E₁₀ − E₁₁ = 2√2` (`chsh_golden`): Tsirelson's bound
  (Mathlib's `tsirelson_inequality`) is attained by the golden qubit.
* **The measurement does not touch it.** With `W² = 1`, a state that lies inside one outcome of the readout is unchanged by it
  (`readout_of_minus`, `readout_of_plus`). The golden plane is the `−1` outcome of the Frobenius flip at 167 (`frob_minus_space`),
  so the readout of the Frobenius measurement (`MeasurementFrobenius.lean`) erases only coherence between the golden qubit and
  the rest; whatever lives inside the golden plane is kept.

**Triviality check.** Every identity is a computation on `2 × 2` or `4 × 4` rational matrices or a bilinear sum. The joins are
what the pieces are: the block is `B₂(167)` on the odd plane (tree), the Pauli pair is made from it, and the matching energy's
unique ground state is the Bell state. Not here: that two cells compose by the tensor product, or that a physical bond carries
`H` (the chapter's own open assumptions, §11.5.2d–e).
-/

set_option autoImplicit false

namespace RH.MeasurementFrobenius

open Matrix
open scoped Kronecker

/-! ## The golden block and its Pauli pair -/

/-- `M = 2A + 1`, the golden block's energy, centred. -/
def gM : Matrix (Fin 2) (Fin 2) ℚ := !![1, -2; -2, -1]

/-- `N = JM`, `J` the quarter turn. -/
def gN : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, -2]

/-- The quarter turn `J = [[0, −1], [1, 0]]`. -/
def gJ : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

/-- The golden block over `ℚ`. -/
def gA : Matrix (Fin 2) (Fin 2) ℚ := (RH.Connect.BrandtGolden.goldBlock).map (Int.cast)

theorem gA_eq : gA = !![0, -1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gA, RH.Connect.BrandtGolden.goldBlock]

/-- **`M` is the golden block, centred**: `M = 2A + 1`. -/
theorem M_eq : gM = (2 : ℚ) • gA + 1 := by
  rw [gA_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gM]

/-- `N = JM`. -/
theorem N_eq : gN = gJ * gM := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gN, gJ, gM, Matrix.mul_apply, Fin.sum_univ_two]

theorem M_sq : gM * gM = (5 : ℚ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem N_sq : gN * gN = (5 : ℚ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gN, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem M_anticomm_N : gM * gN + gN * gM = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gM, gN]

/-- **`N` exchanges the two golden eigenvalues**: `N A N = 5(−1 − A)`. -/
theorem N_conj_A : gN * gA * gN = (5 : ℚ) • (-1 - gA) := by
  rw [gA_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gN, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ## The Pauli pair over `ℝ` -/

/-- `c M`, for a scalar `c` (below `c = 1/√5`). -/
def gZc (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := c • gM.map (Rat.cast)

/-- `c N`. -/
def gXc (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := c • gN.map (Rat.cast)

/-- `Z = M/√5`. -/
noncomputable def gZ : Matrix (Fin 2) (Fin 2) ℝ := gZc (Real.sqrt 5)⁻¹

/-- `X = N/√5`. -/
noncomputable def gX : Matrix (Fin 2) (Fin 2) ℝ := gXc (Real.sqrt 5)⁻¹

private theorem inv_sqrt5_sq : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private theorem map_mul_cast (P Q : Matrix (Fin 2) (Fin 2) ℚ) :
    (P * Q).map (Rat.cast : ℚ → ℝ) = P.map (Rat.cast) * Q.map (Rat.cast) :=
  Matrix.map_mul (f := (Rat.castHom ℝ))

private theorem sq_of (P : Matrix (Fin 2) (Fin 2) ℚ) (hP : P * P = (5 : ℚ) • 1) :
    ((Real.sqrt 5)⁻¹ • P.map (Rat.cast : ℚ → ℝ)) * ((Real.sqrt 5)⁻¹ • P.map (Rat.cast)) = 1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt5_sq, ← map_mul_cast, hP]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- **`Z² = 1`.** -/
theorem Z_sq : gZ * gZ = 1 := sq_of gM M_sq

/-- **`X² = 1`.** -/
theorem X_sq : gX * gX = 1 := sq_of gN N_sq

/-- **`Z` and `X` anticommute**: the Pauli pair of the golden qubit. -/
theorem Z_anticomm_X : gZ * gX + gX * gZ = 0 := by
  have h : (gM * gN + gN * gM).map (Rat.cast : ℚ → ℝ) = 0 := by
    rw [M_anticomm_N]
    simp
  rw [Matrix.map_add _ (fun a b => Rat.cast_add a b), map_mul_cast, map_mul_cast] at h
  simp only [gZ, gX, gZc, gXc, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add, h, smul_zero]

/-! ## Two golden qubits: the matching energy and its Bell ground state -/

/-- The Bell vector `ω = e₀₀ + e₁₁` (the identity map carried from one cell to the other). -/
def omega : Fin 2 × Fin 2 → ℚ := fun p => if p.1 = p.2 then 1 else 0

/-- **The matching energy** `H = 2 − Z⊗Z − X⊗X`, which is `2 − (M⊗M + N⊗N)/5`. -/
def gH : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (2 : ℚ) • 1 - (1 / 5 : ℚ) • (gM ⊗ₖ gM) - (1 / 5 : ℚ) • (gN ⊗ₖ gN)

/-- `H` written out: on `(e₀₀, e₀₁, e₁₀, e₁₁)` it is `[[1, 0, 0, −1], [0, 3, −1, 0], [0, −1, 3, 0], [−1, 0, 0, 1]]`. -/
theorem gH_apply (i j k l : Fin 2) :
    gH (i, j) (k, l) =
      ![![![![1, 0], ![0, -1]], ![![0, 3], ![-1, 0]]], ![![![0, -1], ![3, 0]], ![![-1, 0], ![0, 1]]]] i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [gH, gM, gN, Matrix.kroneckerMap_apply] <;> norm_num

private theorem gH_mulVec (v : Fin 2 × Fin 2 → ℚ) (i j : Fin 2) :
    (gH *ᵥ v) (i, j) = ∑ k : Fin 2, ∑ l : Fin 2, gH (i, j) (k, l) * v (k, l) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- **`H` kills the Bell vector.** -/
theorem H_omega : gH *ᵥ omega = 0 := by
  funext ⟨i, j⟩
  rw [gH_mulVec]
  fin_cases i <;> fin_cases j <;> simp [gH_apply, omega, Fin.sum_univ_two]

/-- **The Bell state is the only state of zero matching energy.** -/
theorem H_ker (v : Fin 2 × Fin 2 → ℚ) (hv : gH *ᵥ v = 0) : v = v (0, 0) • omega := by
  have e : ∀ i j : Fin 2, (gH *ᵥ v) (i, j) = 0 := fun i j => by rw [hv]; rfl
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [gH_mulVec, gH_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  norm_num at e00 e01 e10 e11
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [omega] <;> linarith

/-- **The matching energy is never negative.** -/
theorem H_nonneg (v : Fin 2 × Fin 2 → ℚ) : 0 ≤ v ⬝ᵥ (gH *ᵥ v) := by
  have : v ⬝ᵥ (gH *ᵥ v) = (v (0, 0) - v (1, 1)) ^ 2 + 3 * v (0, 1) ^ 2 - 2 * v (0, 1) * v (1, 0) +
      3 * v (1, 0) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, gH_mulVec, gH_apply]
    norm_num
    ring
  rw [this]
  nlinarith [sq_nonneg (v (0, 0) - v (1, 1)), sq_nonneg (v (0, 1) - v (1, 0)), sq_nonneg (v (0, 1)),
    sq_nonneg (v (1, 0))]

/-- The other eigenvectors: `e₀₀ − e₁₁` and `e₀₁ + e₁₀` at `2`, `e₀₁ − e₁₀` at `4`. -/
theorem H_eigen_two_a :
    gH *ᵥ (fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0) =
      (2 : ℚ) • (fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0) := by
  funext ⟨i, j⟩
  rw [gH_mulVec]
  fin_cases i <;> fin_cases j <;> simp [gH_apply, Fin.sum_univ_two] <;> norm_num

theorem H_eigen_two_b :
    gH *ᵥ (fun p => if p = (0, 1) then 1 else if p = (1, 0) then 1 else 0) =
      (2 : ℚ) • (fun p => if p = (0, 1) then 1 else if p = (1, 0) then 1 else 0) := by
  funext ⟨i, j⟩
  rw [gH_mulVec]
  fin_cases i <;> fin_cases j <;> simp [gH_apply, Fin.sum_univ_two] <;> norm_num

theorem H_eigen_four :
    gH *ᵥ (fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0) =
      (4 : ℚ) • (fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0) := by
  funext ⟨i, j⟩
  rw [gH_mulVec]
  fin_cases i <;> fin_cases j <;> simp [gH_apply, Fin.sum_univ_two] <;> norm_num

/-! ## Maximal violation of CHSH -/

/-- The Bell vector over `ℝ`. -/
def omegaR : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0

/-- **The Bell state's correlation** `E(C, D) = ½ ω·(C ⊗ D)ω`. -/
noncomputable def corr (C D : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (1 / 2) * (omegaR ⬝ᵥ ((C ⊗ₖ D) *ᵥ omegaR))

/-- `E(C, D) = ½ Σᵢⱼ Cᵢⱼ Dᵢⱼ`. -/
theorem corr_eq (C D : Matrix (Fin 2) (Fin 2) ℝ) :
    corr C D = (1 / 2) * (C 0 0 * D 0 0 + C 0 1 * D 0 1 + C 1 0 * D 1 0 + C 1 1 * D 1 1) := by
  simp [corr, omegaR, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]
  ring

theorem corr_lin_right (C D D' : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    corr C (a • D + b • D') = a * corr C D + b * corr C D' := by
  simp only [corr_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

section Scale

variable {c : ℝ} (hc : c * c = 5⁻¹)
include hc

theorem corr_Zc_Zc : corr (gZc c) (gZc c) = 1 := by
  rw [corr_eq]
  simp [gZc, gM]
  linear_combination 5 * hc

theorem corr_Xc_Xc : corr (gXc c) (gXc c) = 1 := by
  rw [corr_eq]
  simp [gXc, gN]
  linear_combination 5 * hc

omit hc in
theorem corr_Zc_Xc : corr (gZc c) (gXc c) = 0 := by
  rw [corr_eq]
  simp [gZc, gXc, gM, gN]
  ring

omit hc in
theorem corr_Xc_Zc : corr (gXc c) (gZc c) = 0 := by
  rw [corr_eq]
  simp [gZc, gXc, gM, gN]
  ring

end Scale

theorem corr_Z_Z : corr gZ gZ = 1 := corr_Zc_Zc inv_sqrt5_sq
theorem corr_X_X : corr gX gX = 1 := corr_Xc_Xc inv_sqrt5_sq
theorem corr_Z_X : corr gZ gX = 0 := corr_Zc_Xc
theorem corr_X_Z : corr gX gZ = 0 := corr_Xc_Zc

/-- **The golden qubit attains Tsirelson's bound**: with `A₀ = Z`, `A₁ = X`, `B₀ = (Z + X)/√2`, `B₁ = (Z − X)/√2`,
`E(A₀, B₀) + E(A₀, B₁) + E(A₁, B₀) − E(A₁, B₁) = 2√2`. -/
theorem chsh_golden :
    corr gZ ((Real.sqrt 2)⁻¹ • gZ + (Real.sqrt 2)⁻¹ • gX) + corr gZ ((Real.sqrt 2)⁻¹ • gZ + (-(Real.sqrt 2)⁻¹) • gX) +
        corr gX ((Real.sqrt 2)⁻¹ • gZ + (Real.sqrt 2)⁻¹ • gX) -
        corr gX ((Real.sqrt 2)⁻¹ • gZ + (-(Real.sqrt 2)⁻¹) • gX) =
      2 * Real.sqrt 2 := by
  simp only [corr_lin_right, corr_Z_Z, corr_X_X, corr_Z_X, corr_X_Z]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  nlinarith [h2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-! ## The readout leaves a state inside one outcome alone -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℚ}

/-- **A state inside the `−1` outcome survives the readout unchanged.** -/
theorem readout_of_minus (hW : W * W = 1) {ρ : Matrix ι ι ℚ} (hρ : pMinus W * ρ * pMinus W = ρ) :
    readout W ρ = ρ := by
  have hPM : ∀ Y : Matrix ι ι ℚ, pPlus W * (pMinus W * Y) = 0 := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_pMinus hW, Matrix.zero_mul]
  have hMM : ∀ Y : Matrix ι ι ℚ, pMinus W * (pMinus W * Y) = pMinus W * Y := fun Y => by
    rw [← Matrix.mul_assoc, pMinus_mul_self hW]
  rw [readout_eq_proj, ← hρ]
  simp only [Matrix.mul_assoc, hPM, hMM, pMinus_mul_self hW, Matrix.zero_mul, zero_add]

/-- **A state inside the `+1` outcome survives the readout unchanged.** -/
theorem readout_of_plus (hW : W * W = 1) {ρ : Matrix ι ι ℚ} (hρ : pPlus W * ρ * pPlus W = ρ) :
    readout W ρ = ρ := by
  have hPP : ∀ Y : Matrix ι ι ℚ, pPlus W * (pPlus W * Y) = pPlus W * Y := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_self hW]
  have hMP : ∀ Y : Matrix ι ι ℚ, pMinus W * (pPlus W * Y) = 0 := fun Y => by
    rw [← Matrix.mul_assoc, pMinus_mul_pPlus hW, Matrix.zero_mul]
  rw [readout_eq_proj, ← hρ]
  simp only [Matrix.mul_assoc, hPP, hMP, pPlus_mul_self hW, Matrix.zero_mul, add_zero]

end RH.MeasurementFrobenius
