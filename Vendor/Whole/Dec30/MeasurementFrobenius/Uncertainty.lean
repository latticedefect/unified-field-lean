import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois

/-!
# The uncertainty principle, geometrically: anticommuting involutions put every state inside the unit disc

Tom, 2026-12-30: "I mean we should be able to geometrically prove the uncertinainty prinicple".

Two observables `Z`, `X` that are symmetric involutions and anticommute behave like two perpendicular unit vectors:
`(aZ + bX)² = (a² + b²)·1`. So the pair of expectations `(⟨Z⟩, ⟨X⟩)` of any unit state is a vector whose length is at most 1.

* **`anticomm_uncertainty`**: for symmetric `Z`, `X` with `Z² = X² = 1`, `ZX + XZ = 0`, and every real unit vector `ψ`,
  `⟨Z⟩² + ⟨X⟩² ≤ 1`. Proof: with `O = ⟨Z⟩Z + ⟨X⟩X` and `c = ⟨Z⟩² + ⟨X⟩²`, `O² = c` and `⟨O⟩ = c`, so
  `0 ≤ ‖Oψ − cψ‖² = c − c²`.
* `variance_eq`, **`uncertainty_sum`**: the variances are `1 − ⟨Z⟩²` and `1 − ⟨X⟩²`, so `ΔZ² + ΔX² ≥ 1`;
  **`uncertainty_product`**: `ΔZ² ΔX² ≥ ⟨Z⟩²⟨X⟩²`, the Robertson–Schrödinger form with the anticommutator term zero.
* **`definite_unbiased`**: a state with a definite `Z` (`Zψ = ±ψ`) has `⟨X⟩ = 0`: sharp in one direction, completely blurred in
  the perpendicular one.
* **On the golden qubit** (`Z = (2A + 1)/√5`, `X` the Galois swap, `GoldenBell.lean`): `golden_uncertainty`; `golden_circle`:
  every real unit state lies exactly on the circle `⟨Z⟩² + ⟨X⟩² = 1`; `golden_energy_unbiased`: the golden eigenvector of `B₂(167)`
  (`T₂ = φ⁻¹`) has `⟨X⟩ = 0`. A state of definite flip energy carries no information about the Galois swap, and by `T4_eq_conj`
  that swap is what one dimension up does (`T₄ = X T₂ X`).

**Triviality check.** `anticomm_uncertainty` is the Clifford-algebra form of the uncertainty principle and holds for any such pair;
the content here is that `B₂(167)`'s own golden block supplies the pair. Not here: the position–momentum relation
`Δx Δp ≥ ħ/2`, which needs an infinite-dimensional carrier (a commutator `[x, p] = iħ` has no finite-dimensional solution); the
complex states of the qubit (a third Pauli matrix `Y = −iZX` would give the Bloch ball).
-/

set_option autoImplicit false

namespace RH.MeasurementFrobenius

open Matrix

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {Z X : Matrix n n ℝ}

/-- **The geometric uncertainty principle**: for anticommuting symmetric involutions `Z`, `X` and every real unit state,
`⟨Z⟩² + ⟨X⟩² ≤ 1`. -/
theorem anticomm_uncertainty (hZt : Zᵀ = Z) (hXt : Xᵀ = X) (hZ : Z * Z = 1) (hX : X * X = 1)
    (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    (ψ ⬝ᵥ (Z *ᵥ ψ)) ^ 2 + (ψ ⬝ᵥ (X *ᵥ ψ)) ^ 2 ≤ 1 := by
  set a := ψ ⬝ᵥ (Z *ᵥ ψ) with ha
  set b := ψ ⬝ᵥ (X *ᵥ ψ) with hb
  set O : Matrix n n ℝ := a • Z + b • X with hO
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hZX
  have hOO : O * O = (a ^ 2 + b ^ 2) • (1 : Matrix n n ℝ) := by
    rw [hO]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hZ, hX, hXZ, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hOt : Oᵀ = O := by
    rw [hO, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hZt, hXt]
  have hval : ψ ⬝ᵥ (O *ᵥ ψ) = a ^ 2 + b ^ 2 := by
    rw [hO, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hval' : (O *ᵥ ψ) ⬝ᵥ ψ = a ^ 2 + b ^ 2 := by rw [dotProduct_comm]; exact hval
  have hnorm : (O *ᵥ ψ) ⬝ᵥ (O *ᵥ ψ) = a ^ 2 + b ^ 2 := by
    calc (O *ᵥ ψ) ⬝ᵥ (O *ᵥ ψ) = (Oᵀ *ᵥ ψ) ⬝ᵥ (O *ᵥ ψ) := by rw [hOt]
      _ = (ψ ᵥ* O) ⬝ᵥ (O *ᵥ ψ) := by rw [Matrix.mulVec_transpose]
      _ = ψ ⬝ᵥ (O *ᵥ (O *ᵥ ψ)) := (Matrix.dotProduct_mulVec ψ O (O *ᵥ ψ)).symm
      _ = ψ ⬝ᵥ ((O * O) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = a ^ 2 + b ^ 2 := by
        rw [hOO, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hψ, smul_eq_mul, mul_one]
  have hpos : 0 ≤ (O *ᵥ ψ - (a ^ 2 + b ^ 2) • ψ) ⬝ᵥ (O *ᵥ ψ - (a ^ 2 + b ^ 2) • ψ) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hnorm, hval, hval', hψ,
    smul_eq_mul] at hpos
  nlinarith [hpos, sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2 + b ^ 2 - 1)]

/-- The variance of an observable in a state: `⟨Z²⟩ − ⟨Z⟩²`. -/
def variance (Z : Matrix n n ℝ) (ψ : n → ℝ) : ℝ := ψ ⬝ᵥ ((Z * Z) *ᵥ ψ) - (ψ ⬝ᵥ (Z *ᵥ ψ)) ^ 2

theorem variance_eq (hZ : Z * Z = 1) (ψ : n → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    variance Z ψ = 1 - (ψ ⬝ᵥ (Z *ᵥ ψ)) ^ 2 := by
  rw [variance, hZ, Matrix.one_mulVec, hψ]

/-- **The uncertainties add to at least one**: `ΔZ² + ΔX² ≥ 1`. -/
theorem uncertainty_sum (hZt : Zᵀ = Z) (hXt : Xᵀ = X) (hZ : Z * Z = 1) (hX : X * X = 1)
    (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    1 ≤ variance Z ψ + variance X ψ := by
  rw [variance_eq hZ ψ hψ, variance_eq hX ψ hψ]
  linarith [anticomm_uncertainty hZt hXt hZ hX hZX ψ hψ]

/-- **The product form**: `ΔZ² ΔX² ≥ ⟨Z⟩²⟨X⟩²` (Robertson–Schrödinger, with the anticommutator term zero). -/
theorem uncertainty_product (hZt : Zᵀ = Z) (hXt : Xᵀ = X) (hZ : Z * Z = 1) (hX : X * X = 1)
    (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    ((ψ ⬝ᵥ (Z *ᵥ ψ)) * (ψ ⬝ᵥ (X *ᵥ ψ))) ^ 2 ≤ variance Z ψ * variance X ψ := by
  rw [variance_eq hZ ψ hψ, variance_eq hX ψ hψ]
  have h := anticomm_uncertainty hZt hXt hZ hX hZX ψ hψ
  nlinarith [h]

/-- **Sharp in one direction, blurred in the other**: a state with `Zψ = ψ` has `⟨X⟩ = 0`. -/
theorem definite_unbiased (hZt : Zᵀ = Z) (hXt : Xᵀ = X) (hZ : Z * Z = 1) (hX : X * X = 1)
    (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) (hdef : Z *ᵥ ψ = ψ) :
    ψ ⬝ᵥ (X *ᵥ ψ) = 0 := by
  have h := anticomm_uncertainty hZt hXt hZ hX hZX ψ hψ
  rw [hdef, hψ] at h
  nlinarith [sq_nonneg (ψ ⬝ᵥ (X *ᵥ ψ))]

end General

/-! ## On the golden qubit -/

theorem gZ_transpose : gZᵀ = gZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gZ, gZc, gM]

theorem gX_transpose : gXᵀ = gX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gX, gXc, gN]

/-- **The golden qubit's uncertainty principle**: `⟨Z⟩² + ⟨X⟩² ≤ 1` for every real unit state. -/
theorem golden_uncertainty (ψ : Fin 2 → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    (ψ ⬝ᵥ (gZ *ᵥ ψ)) ^ 2 + (ψ ⬝ᵥ (gX *ᵥ ψ)) ^ 2 ≤ 1 :=
  anticomm_uncertainty gZ_transpose gX_transpose Z_sq X_sq Z_anticomm_X ψ hψ

private theorem circle_c {c : ℝ} (hc : c * c = 5⁻¹) (ψ : Fin 2 → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    (ψ ⬝ᵥ (gZc c *ᵥ ψ)) ^ 2 + (ψ ⬝ᵥ (gXc c *ᵥ ψ)) ^ 2 = 1 := by
  have hψ' : ψ 0 * ψ 0 + ψ 1 * ψ 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hψ
  simp [gZc, gXc, gM, gN, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  linear_combination (5 * (ψ 0 * ψ 0 + ψ 1 * ψ 1) ^ 2) * hc + (ψ 0 * ψ 0 + ψ 1 * ψ 1 + 1) * hψ'

/-- **Every real state of the golden qubit lies on the circle** `⟨Z⟩² + ⟨X⟩² = 1`. -/
theorem golden_circle (ψ : Fin 2 → ℝ) (hψ : ψ ⬝ᵥ ψ = 1) :
    (ψ ⬝ᵥ (gZ *ᵥ ψ)) ^ 2 + (ψ ⬝ᵥ (gX *ᵥ ψ)) ^ 2 = 1 := by
  have h5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  exact circle_c h5 ψ hψ

/-- **A state of definite flip energy is blind to the Galois swap**: on the golden eigenvector `(φ, −1)` of `B₂(167)`'s odd block
(`T₂ = φ⁻¹`), `⟨X⟩ = 0`. -/
theorem golden_energy_unbiased : goldVec ⬝ᵥ (gX *ᵥ goldVec) = 0 := by
  simp [gX, gXc, gN, goldVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  linear_combination (2 * (Real.sqrt 5)⁻¹) * Real.goldenRatio_sq

end RH.MeasurementFrobenius
