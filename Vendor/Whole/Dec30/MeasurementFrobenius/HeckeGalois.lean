import Vendor.Whole.Dec30.MeasurementFrobenius.GoldenBell
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# One dimension up is the Galois swap: `T₄ = X T₂ X` on the golden qubit, and the whole tower at 2

Tom, 2026-12-30: "I think quantum fluctuations is just resonating across dimensions holonomy"; "prove T4 = X T2 X in lean and
wire it".

The Hecke operators at the powers of `2` are Hecke's recursion in `T₂`: `T₁ = 1`, `T₂`, `T_{2^{k+2}} = T₂ T_{2^{k+1}} − 2 T_{2^k}`
(`heckePowM`; on an eigenvalue it is `RH.BoostRotation.heckePow`, the recursion `RH.CMCorners` uses for `B(4)`, `B(8)`).

* **The golden plane carries the whole tower.** `B₂(167)` acts on the Frobenius-odd plane `(gold1, gold2)` by the golden block
  `A` (`brandt_goldenR`), so every `T_{2^k}` does, by `heckePowM 2 A k` (`heckePowM_intertwine`, `tower_goldenR`).
* **`T₄ = X T₂ X`.** On the plane `T₄ = A² − 2 = −1 − A` (`T4_golden`), and `X A X = −1 − A` with `X = N/√5` the Galois swap of
  the golden qubit (`T4_eq_conj`); on `B₂(167)` itself, `T₄ R = R (X A X)` (`T4_brandt`): going up one power of `2` is
  conjugation by the swap `1/φ ↔ −φ`. One more step, `T₈ = −(2A + 1) = −√5 Z` (`T8_golden`, `T8_eq_Z`).
* **The resonance of the holonomy angle.** On the golden eigenvector, `A v = φ⁻¹ v` with `φ⁻¹ = 2√2 cos θ`, and then
  `T_{2^k} v = √2ᵏ χ_k(θ) v`, `χ_k` the character of the `(k+1)`-dimensional representation of `SU(2)` (`golden_resonance`, from
  `RH.BoostRotation.heckePow_rotation`): one angle `θ` resonates through every dimension `k + 1`.

What the theorems say: the Hecke tower at `2` acts on the matter qubit as a single rotation angle read in every dimension, and the
step from dimension 2 to dimension 3 (`T₂ → T₄`) is the Galois swap `X`, the qubit's Pauli `X`. The reading of this as quantum
fluctuation is Tom's and is not proved.

**Triviality check.** `T4_golden` is `A² + A = 1`; `T4_eq_conj` is `N A N = 5(−1 − A)` (`GoldenBell.N_conj_A`) divided by
`√5²`; the content is that these are `B₂(167)`'s operators on its odd plane, through `brandt_goldenR` (the kernel's check of
the 15-cell literal) and Hecke's recursion. Not here: that Hecke's recursion holds for the tree's `B(2^k)` defined from the
quaternion order (the tree builds `B(4)`, `B(8)` from it in `RH.CMCorners`, citing Hecke).
-/

set_option autoImplicit false

namespace RH.MeasurementFrobenius

open Matrix RH.Connect.BrandtGolden

/-! ## Hecke's recursion on matrices -/

/-- **Hecke's recursion at one prime, on matrices**: `1`, `T`, `T · H_{k+1} − q · H_k`. -/
def heckePowM {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (q : R) (T : Matrix n n R) : ℕ → Matrix n n R
  | 0 => 1
  | 1 => T
  | k + 2 => T * heckePowM q T (k + 1) - q • heckePowM q T k

section Tower

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]

/-- **The tower follows an intertwiner**: if `B R = R A`, then `H_k(B) R = R H_k(A)` for every `k`. -/
theorem heckePowM_intertwine (q : R) {B : Matrix n n R} {A : Matrix m m R} {P : Matrix n m R} (h : B * P = P * A) :
    ∀ k, heckePowM q B k * P = P * heckePowM q A k
  | 0 => by simp [heckePowM]
  | 1 => by simpa [heckePowM] using h
  | k + 2 => by
    have h1 := heckePowM_intertwine q h (k + 1)
    have h0 := heckePowM_intertwine q h k
    show (B * heckePowM q B (k + 1) - q • heckePowM q B k) * P =
      P * (A * heckePowM q A (k + 1) - q • heckePowM q A k)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, h0]

end Tower

/-- **The tower on an eigenvector is `RH.BoostRotation.heckePow` of the eigenvalue.** -/
theorem heckePowM_mulVec_eigen {n : Type*} [Fintype n] [DecidableEq n] (q : ℝ) {T : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (h : T *ᵥ v = lam • v) : ∀ k, heckePowM q T k *ᵥ v = RH.BoostRotation.heckePow q lam k • v
  | 0 => by simp [heckePowM, RH.BoostRotation.heckePow]
  | 1 => by simpa [heckePowM, RH.BoostRotation.heckePow] using h
  | k + 2 => by
    have h1 := heckePowM_mulVec_eigen q h (k + 1)
    have h0 := heckePowM_mulVec_eigen q h k
    simp only [heckePowM, RH.BoostRotation.heckePow, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, h1, h0,
      Matrix.mulVec_smul, h, smul_smul, sub_smul]
    rw [mul_comm lam]

/-! ## The golden plane carries the tower -/

/-- The golden plane: the `15 × 2` matrix with columns `gold1 = e₄ − e₆`, `gold2 = e₇ − e₈`. -/
def goldenR : Matrix (Fin 15) (Fin 2) ℤ := Matrix.of fun i j => if j = 0 then gold1 i else gold2 i

/-- **`B₂(167)` acts on the golden plane by the golden block**: `B R = R A`. -/
theorem brandt_goldenR : brandt167 * goldenR = goldenR * goldBlock := by
  decide +kernel

/-- **Every `T_{2^k}` acts on the golden plane by `H_k(A)`.** -/
theorem tower_goldenR (k : ℕ) : heckePowM 2 brandt167 k * goldenR = goldenR * heckePowM 2 goldBlock k :=
  heckePowM_intertwine 2 brandt_goldenR k

/-! ## `T₄ = X T₂ X` and `T₈ = −√5 Z` -/

/-- **`T₄` on the golden plane is `−1 − A`** (`A² + A = 1`). -/
theorem T4_golden : heckePowM 2 goldBlock 2 = -1 - goldBlock := by
  decide +kernel

/-- **`T₈` on the golden plane is `−(2A + 1)`.** -/
theorem T8_golden : heckePowM 2 goldBlock 3 = -(2 • goldBlock + 1) := by
  decide +kernel

/-- The golden block over `ℝ`. -/
def gAr : Matrix (Fin 2) (Fin 2) ℝ := goldBlock.map (Int.castRingHom ℝ)

theorem gAr_eq : gAr = gA.map (Rat.cast) := by
  ext i j
  simp [gAr, gA]

private theorem castR_neg_one_sub : (-1 - goldBlock).map (Int.castRingHom ℝ) = -1 - gAr := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gAr, goldBlock]

/-- **One dimension up is the Galois swap**: `X A X = −1 − A`, so `T₄ = X T₂ X` on the golden qubit. -/
theorem T4_eq_conj : (heckePowM 2 goldBlock 2).map (Int.castRingHom ℝ) = gX * gAr * gX := by
  rw [T4_golden, castR_neg_one_sub]
  have hN : gN * gA * gN = (5 : ℚ) • (-1 - gA) := N_conj_A
  have hNr : (gN * gA * gN).map (Rat.cast : ℚ → ℝ) = ((5 : ℚ) • (-1 - gA)).map (Rat.cast) := by rw [hN]
  have hmap : ∀ P Q : Matrix (Fin 2) (Fin 2) ℚ, (P * Q).map (Rat.cast : ℚ → ℝ) = P.map (Rat.cast) * Q.map (Rat.cast) :=
    fun P Q => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [hmap, hmap] at hNr
  have hX : gX = (Real.sqrt 5)⁻¹ • gN.map (Rat.cast : ℚ → ℝ) := rfl
  rw [hX, gAr_eq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hNr]
  have h5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [h5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gA]

/-- **`T₄ = X T₂ X` on `B₂(167)`'s golden plane**: `T₄ R = R (X A X)`. -/
theorem T4_brandt :
    (heckePowM 2 brandt167 2).map (Int.castRingHom ℝ) * goldenR.map (Int.castRingHom ℝ) =
      goldenR.map (Int.castRingHom ℝ) * (gX * gAr * gX) := by
  rw [← T4_eq_conj, ← Matrix.map_mul, ← Matrix.map_mul, tower_goldenR]

/-- **`T₈ = −√5 Z` on the golden qubit.** -/
theorem T8_eq_Z : (heckePowM 2 goldBlock 3).map (Int.castRingHom ℝ) = -(Real.sqrt 5 • gZ) := by
  rw [T8_golden]
  have hs : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hZ : gZ = (Real.sqrt 5)⁻¹ • gM.map (Rat.cast : ℚ → ℝ) := rfl
  rw [hZ, smul_smul, hs, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goldBlock, gM]

/-! ## The resonance of the holonomy angle through every dimension -/

/-- The golden eigenvector `(φ, −1)`, eigenvalue `φ⁻¹`. -/
noncomputable def goldVec : Fin 2 → ℝ := ![Real.goldenRatio, -1]

private theorem inv_gold : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination Real.goldenRatio_sq

theorem gAr_goldVec : gAr *ᵥ goldVec = Real.goldenRatio⁻¹ • goldVec := by
  rw [inv_gold]
  funext i
  fin_cases i <;> simp [gAr, goldBlock, goldVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    nlinarith [Real.goldenRatio_sq]

/-- The holonomy angle of the golden mode: `φ⁻¹ = 2√2 cos θ`. -/
noncomputable def goldAngle : ℝ := Real.arccos (Real.goldenRatio⁻¹ / (2 * Real.sqrt 2))

theorem gold_eq_cos : Real.goldenRatio⁻¹ = 2 * Real.sqrt 2 * Real.cos goldAngle := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hge : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv0 : 0 < Real.goldenRatio⁻¹ := inv_pos.2 Real.goldenRatio_pos
  have hinv1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hx1 : Real.goldenRatio⁻¹ / (2 * Real.sqrt 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hx0 : -1 ≤ Real.goldenRatio⁻¹ / (2 * Real.sqrt 2) := by
    have : 0 ≤ Real.goldenRatio⁻¹ / (2 * Real.sqrt 2) := by positivity
    linarith
  rw [goldAngle, Real.cos_arccos hx0 hx1]
  field_simp

/-- **One angle resonates through every dimension**: on the golden eigenvector, `T_{2^k}` acts by `√2ᵏ χ_k(θ)`, the character of
the `(k+1)`-dimensional representation of `SU(2)` at the holonomy angle `θ` of the golden mode. -/
theorem golden_resonance (k : ℕ) :
    heckePowM 2 gAr k *ᵥ goldVec = (Real.sqrt 2 ^ k * RH.BoostRotation.su2Char k goldAngle) • goldVec := by
  rw [heckePowM_mulVec_eigen 2 gAr_goldVec k, gold_eq_cos,
    RH.BoostRotation.heckePow_rotation (by norm_num : (0 : ℝ) ≤ 2) goldAngle k]

end RH.MeasurementFrobenius
