import Mathlib

/-!
# Optimal embeddings at a split place: two-by-two matrices over a valuation ring

Let `F` be a field, `O` a valuation subring of `F` (in use, `ℚ_ℓ` and `ℤ_ℓ`), and `H` a `2 × 2` matrix over `F` (in use,
the image of an element `Θ` of a quaternion algebra with `Θ² = tΘ − n`). For a vector `w` and a matrix `M`, `colPair M w`
is the matrix with columns `w` and `M w`.

* `exists_eq_smul_add_smul_mul_mul`: if `X⁻¹ H X` and `Y⁻¹ H Y` are integral and vectors `w`, `w'` make
  `det [w | X⁻¹ H X w]` and `det [w' | Y⁻¹ H Y w']` units, then `Y = (α + β H) X U` with `U ∈ GL₂(O)`. This is the
  transitivity of `F[H]^×` on the optimal embeddings at a split place: the lattices `Y O²` and `X O²` differ by an element
  of `F[H]`.
* `mem_of_smul_add_smul_mem`: if `M` is integral, `det [w | M w]` is a unit and `w` has a coordinate `1`, then `s + t M`
  integral forces `s, t ∈ O`: the order `O[H]` is the whole of `F[H]` inside the conjugate of `M₂(O)`.
* `exists_colPair_of_disc`: for `M` integral with trace `t` and determinant `n`, if `t² − 4n` is a unit then one of the
  vectors `e₁`, `e₂`, `e₁ + e₂` makes `det [w | M w]` a unit. `exists_colPair_two_of_one_mod_four` is the same at the place
  `2` for `t = 0`, `n = p ≡ 1 mod 4`, and `exists_colPair_two_of_not_half` for `t = 0`, `n = p` odd when `(M + 1)/2` is not
  integral.
* `exists_unit_class_two`: at the place `2`, a unit `s + tΘ` of `O[Θ]`, `Θ² = Θ − n`, is `c (x + yΘ)` with `c ∈ {1, Θ,
  1 − Θ}`, `y ∈ 2O` and `x + yΘ` a unit; only `c = 1` occurs when `n` is even.

On the proof path: these are the local steps of the Deuring–Eichler count (`DeuringEichler.lean`) at the places where the
quaternion algebra splits.
-/

set_option autoImplicit false

open Matrix

namespace RH.OggTheorem

section LocalMatrix

variable {F : Type*} [Field F] (O : ValuationSubring F)

/-- The matrix with columns `w` and `M w`. On the proof path: `det [w | M w]` is a unit exactly when `w` generates
`O²` over `O[M]`. -/
def colPair (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![w 0, (M *ᵥ w) 0; w 1, (M *ᵥ w) 1]

/-- `det [x | y]` for two vectors of `F²`. On the proof path: Cramer's rule in `F²`. -/
def det2 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

theorem det_colPair (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) :
    (colPair M w).det = det2 w (M *ᵥ w) := by
  simp only [colPair, det2, Matrix.det_fin_two_of]
  ring

theorem colPair_apply_zero (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) (i : Fin 2) :
    colPair M w i 0 = w i := by
  fin_cases i <;> rfl

theorem colPair_apply_one (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) (i : Fin 2) :
    colPair M w i 1 = (M *ᵥ w) i := by
  fin_cases i <;> rfl

/-- **Cramer's rule in `F²`.** On the proof path: the vector `Y w'` in the basis `X w`, `H X w`. -/
theorem cramer (u v u' : Fin 2 → F) (hD : det2 u v ≠ 0) :
    u' = (det2 u' v / det2 u v) • u + (det2 u u' / det2 u v) • v := by
  have key : ∀ i, det2 u v * u' i = det2 u' v * u i + det2 u u' * v i := by
    intro i
    fin_cases i <;> simp [det2] <;> ring
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD, ← key i]
  ring

theorem mul_colPair (A M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) :
    A * colPair M w = !![(A *ᵥ w) 0, (A *ᵥ (M *ᵥ w)) 0; (A *ᵥ w) 1, (A *ᵥ (M *ᵥ w)) 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colPair, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A unit of `O`: valuation `1`. -/
theorem mem_of_valuation_eq_one {x : F} (h : O.valuation x = 1) : x ∈ O :=
  (O.valuation_le_one_iff x).1 h.le

theorem inv_mem_of_valuation_eq_one {x : F} (h : O.valuation x = 1) : x⁻¹ ∈ O := by
  apply (O.valuation_le_one_iff _).1
  rw [map_inv₀, h, inv_one]

theorem ne_zero_of_valuation_eq_one {x : F} (h : O.valuation x = 1) : x ≠ 0 := by
  rintro rfl
  simp at h

/-- The inverse of `[w | M w]` when its determinant is a unit: `det⁻¹ • adj`. -/
def colPairInv (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  ((colPair M w).det)⁻¹ • (colPair M w).adjugate

theorem colPair_mul_colPairInv (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) (h : (colPair M w).det ≠ 0) :
    colPair M w * colPairInv M w = 1 := by
  rw [colPairInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem colPairInv_mul_colPair (M : Matrix (Fin 2) (Fin 2) F) (w : Fin 2 → F) (h : (colPair M w).det ≠ 0) :
    colPairInv M w * colPair M w = 1 := by
  rw [colPairInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem mulVec_mem (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (w : Fin 2 → F)
    (hw : ∀ i, w i ∈ O) (i : Fin 2) : (M *ᵥ w) i ∈ O := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact add_mem (mul_mem (hM _ _) (hw _)) (mul_mem (hM _ _) (hw _))

theorem colPair_integral (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (w : Fin 2 → F)
    (hw : ∀ i, w i ∈ O) : ∀ i j, colPair M w i j ∈ O := by
  intro i j
  match j with
  | 0 => rw [colPair_apply_zero]; exact hw i
  | 1 => rw [colPair_apply_one]; exact mulVec_mem O M hM w hw i

theorem adjugate_integral (A : Matrix (Fin 2) (Fin 2) F) (hA : ∀ i j, A i j ∈ O) : ∀ i j, A.adjugate i j ∈ O := by
  rw [Matrix.adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hA]

theorem colPairInv_integral (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (w : Fin 2 → F)
    (hw : ∀ i, w i ∈ O) (hδ : O.valuation (colPair M w).det = 1) : ∀ i j, colPairInv M w i j ∈ O := by
  intro i j
  rw [colPairInv, Matrix.smul_apply, smul_eq_mul]
  exact mul_mem (inv_mem_of_valuation_eq_one O hδ) (adjugate_integral O _ (colPair_integral O M hM w hw) i j)

/-- **Transitivity of `F[H]^×` at a split place.** If `X⁻¹ H X` and `Y⁻¹ H Y` are integral and `w`, `w'` make
`det [w | X⁻¹ H X w]` and `det [w' | Y⁻¹ H Y w']` units, then `Y = (α + β H) X U` with `U` integral with integral inverse.
On the proof path: two lattices of a split place both stable under `Θ`, with `O[Θ]` optimal in each, differ by an element
of `F[Θ]^×`. -/
theorem exists_eq_smul_add_smul_mul_mul (H X Xi Y Yi : Matrix (Fin 2) (Fin 2) F)
    (hX : Xi * X = 1) (hX' : X * Xi = 1) (hY : Yi * Y = 1) (hY' : Y * Yi = 1)
    (w w' : Fin 2 → F) (hw : ∀ i, w i ∈ O) (hw' : ∀ i, w' i ∈ O)
    (hM : ∀ i j, (Xi * H * X) i j ∈ O) (hM' : ∀ i j, (Yi * H * Y) i j ∈ O)
    (hδ : O.valuation (colPair (Xi * H * X) w).det = 1) (hδ' : O.valuation (colPair (Yi * H * Y) w').det = 1) :
    ∃ α β : F, ∃ U Ui : Matrix (Fin 2) (Fin 2) F, (∀ i j, U i j ∈ O) ∧ (∀ i j, Ui i j ∈ O) ∧
      U * Ui = 1 ∧ Ui * U = 1 ∧ Y = (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H) * X * U := by
  set M := Xi * H * X with hMdef
  set M' := Yi * H * Y with hM'def
  have hXM : X * M = H * X := by rw [hMdef, ← mul_assoc, ← mul_assoc, hX', one_mul]
  have hYM : Y * M' = H * Y := by rw [hM'def, ← mul_assoc, ← mul_assoc, hY', one_mul]
  set u := X *ᵥ w with hu
  set u' := Y *ᵥ w' with hu'
  have hQ : X * colPair M w = colPair H u := by
    rw [mul_colPair, Matrix.mulVec_mulVec, hXM, ← Matrix.mulVec_mulVec]
    rfl
  have hQ' : Y * colPair M' w' = colPair H u' := by
    rw [mul_colPair, Matrix.mulVec_mulVec, hYM, ← Matrix.mulVec_mulVec]
    rfl
  clear_value u u'
  have hdetX : X.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hX'
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hP0 : (colPair M w).det ≠ 0 := ne_zero_of_valuation_eq_one O hδ
  have hP0' : (colPair M' w').det ≠ 0 := ne_zero_of_valuation_eq_one O hδ'
  have hD : det2 u (H *ᵥ u) ≠ 0 := by
    rw [← det_colPair, ← hQ, Matrix.det_mul]
    exact mul_ne_zero hdetX hP0
  set α := det2 u' (H *ᵥ u) / det2 u (H *ᵥ u)
  set β := det2 u u' / det2 u (H *ᵥ u)
  set K : Matrix (Fin 2) (Fin 2) F := α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H with hK
  have hKu : K *ᵥ u = u' := by
    rw [hK, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (cramer u (H *ᵥ u) u' hD).symm
  have hKH : K * H = H * K := by
    rw [hK, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one]
  have hKHu : K *ᵥ (H *ᵥ u) = H *ᵥ u' := by
    rw [Matrix.mulVec_mulVec, hKH, ← Matrix.mulVec_mulVec, hKu]
  have hKQ : K * colPair H u = colPair H u' := by
    rw [mul_colPair, hKHu, hKu]
    rfl
  refine ⟨α, β, colPair M w * colPairInv M' w', colPair M' w' * colPairInv M w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (colPair_integral O M hM w hw _ _) (colPairInv_integral O M' hM' w' hw' hδ' _ _))
      (mul_mem (colPair_integral O M hM w hw _ _) (colPairInv_integral O M' hM' w' hw' hδ' _ _))
  · intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (colPair_integral O M' hM' w' hw' _ _) (colPairInv_integral O M hM w hw hδ _ _))
      (mul_mem (colPair_integral O M' hM' w' hw' _ _) (colPairInv_integral O M hM w hw hδ _ _))
  · rw [mul_assoc, ← mul_assoc (colPairInv M' w'), colPairInv_mul_colPair M' w' hP0', one_mul,
      colPair_mul_colPairInv M w hP0]
  · rw [mul_assoc, ← mul_assoc (colPairInv M w), colPairInv_mul_colPair M w hP0, one_mul,
      colPair_mul_colPairInv M' w' hP0']
  · calc Y = Y * colPair M' w' * colPairInv M' w' := by
          rw [mul_assoc, colPair_mul_colPairInv M' w' hP0', mul_one]
      _ = K * (X * colPair M w) * colPairInv M' w' := by rw [hQ', hQ, hKQ]
      _ = K * X * (colPair M w * colPairInv M' w') := by simp only [mul_assoc]

/-- **`O[M]` is optimal.** If `M` is integral, `det [w | M w]` is a unit and `w` has a coordinate equal to `1`, then
`s + t M` integral forces `s, t ∈ O`. On the proof path: an element of `F[Θ]` that preserves the local lattice lies in
`O[Θ]`. -/
theorem mem_of_smul_add_smul_mem (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (w : Fin 2 → F)
    (hw : ∀ i, w i ∈ O) (hw1 : w 0 = 1 ∨ w 1 = 1) (hδ : O.valuation (colPair M w).det = 1) (s t : F)
    (hst : ∀ i j, (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • M) i j ∈ O) : s ∈ O ∧ t ∈ O := by
  set N := s • (1 : Matrix (Fin 2) (Fin 2) F) + t • M with hN
  have hdetN : (colPair N w).det = t * (colPair M w).det := by
    rw [det_colPair, det_colPair, hN, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hNint := colPair_integral O N hst w hw
  have hdetint : (colPair N w).det ∈ O := by
    rw [Matrix.det_fin_two]
    exact sub_mem (mul_mem (hNint _ _) (hNint _ _)) (mul_mem (hNint _ _) (hNint _ _))
  have ht : t ∈ O := by
    have : t = (colPair N w).det * ((colPair M w).det)⁻¹ := by
      rw [hdetN, mul_assoc, mul_inv_cancel₀ (ne_zero_of_valuation_eq_one O hδ), mul_one]
    rw [this]
    exact mul_mem hdetint (inv_mem_of_valuation_eq_one O hδ)
  refine ⟨?_, ht⟩
  have hMw : ∀ i, (M *ᵥ w) i ∈ O := mulVec_mem O M hM w hw
  have hNw : ∀ i, (N *ᵥ w) i ∈ O := mulVec_mem O N hst w hw
  have hsw : ∀ i, s * w i = (N *ᵥ w) i - t * (M *ᵥ w) i := fun i => by
    rw [hN, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rcases hw1 with h | h
  · have := hsw 0
    rw [h, mul_one] at this
    rw [this]
    exact sub_mem (hNw 0) (mul_mem ht (hMw 0))
  · have := hsw 1
    rw [h, mul_one] at this
    rw [this]
    exact sub_mem (hNw 1) (mul_mem ht (hMw 1))

/-- The three test vectors `e₁`, `e₂`, `e₁ + e₂` give the determinants `c`, `−b` and `c + d − a − b` of
`M = [[a, b], [c, d]]`. -/
theorem det_colPair_e1 (M : Matrix (Fin 2) (Fin 2) F) : (colPair M ![1, 0]).det = M 1 0 := by
  simp [det_colPair, det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem det_colPair_e2 (M : Matrix (Fin 2) (Fin 2) F) : (colPair M ![0, 1]).det = -M 0 1 := by
  simp [det_colPair, det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem det_colPair_e12 (M : Matrix (Fin 2) (Fin 2) F) :
    (colPair M ![1, 1]).det = M 1 0 + M 1 1 - M 0 0 - M 0 1 := by
  simp [det_colPair, det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- A test vector with a unit determinant, as the conclusion of the three lemmas below. -/
def HasUnitColPair (M : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ w : Fin 2 → F, (∀ i, w i ∈ O) ∧ (w 0 = 1 ∨ w 1 = 1) ∧ O.valuation (colPair M w).det = 1

theorem hasUnitColPair_of (M : Matrix (Fin 2) (Fin 2) F)
    (h : O.valuation (M 1 0) = 1 ∨ O.valuation (M 0 1) = 1 ∨ O.valuation (M 1 0 + M 1 1 - M 0 0 - M 0 1) = 1) :
    HasUnitColPair O M := by
  rcases h with h | h | h
  · exact ⟨![1, 0], fun i => by fin_cases i <;> simp, Or.inl rfl, by rw [det_colPair_e1]; exact h⟩
  · exact ⟨![0, 1], fun i => by fin_cases i <;> simp, Or.inr rfl, by rw [det_colPair_e2, Valuation.map_neg]; exact h⟩
  · exact ⟨![1, 1], fun i => by fin_cases i <;> simp, Or.inl rfl, by rw [det_colPair_e12]; exact h⟩

theorem valuation_lt_one_of_mem {x : F} (hx : x ∈ O) (h : O.valuation x ≠ 1) : O.valuation x < 1 :=
  lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hx) h

/-- **A unit discriminant gives a unit test determinant.** For `M` integral with `tr M = t`, `det M = n` and `t² − 4n` a
unit, one of `e₁`, `e₂`, `e₁ + e₂` makes `det [w | M w]` a unit: otherwise `c`, `b`, `d − a` are non-units and so is
`(d − a)² + 4bc = t² − 4n`. On the proof path: every place that does not divide the discriminant of `ℤ[Θ]`. -/
theorem hasUnitColPair_of_disc (t n : F) (hdisc : O.valuation (t ^ 2 - 4 * n) = 1)
    (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (htr : M 0 0 + M 1 1 = t)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n) : HasUnitColPair O M := by
  apply hasUnitColPair_of
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hb, hs⟩ := hcon
  have hc' := valuation_lt_one_of_mem O (hM 1 0) hc
  have hb' := valuation_lt_one_of_mem O (hM 0 1) hb
  have hs' := valuation_lt_one_of_mem O (sub_mem (sub_mem (add_mem (hM 1 0) (hM 1 1)) (hM 0 0)) (hM 0 1)) hs
  have hda : O.valuation (M 1 1 - M 0 0) < 1 := by
    have : M 1 1 - M 0 0 = (M 1 0 + M 1 1 - M 0 0 - M 0 1) - M 1 0 + M 0 1 := by ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hb')
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs' hc')
  have hkey : t ^ 2 - 4 * n = (M 1 1 - M 0 0) ^ 2 + 4 * (M 0 1 * M 1 0) := by
    rw [← htr, ← hdet]
    ring
  have h4mem : (4 : F) ∈ O := by simp
  have hlt : O.valuation ((M 1 1 - M 0 0) ^ 2 + 4 * (M 0 1 * M 1 0)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]
      exact pow_lt_one₀ zero_le hda two_ne_zero
    · have : O.valuation (4 * (M 0 1 * M 1 0)) ≤ O.valuation (M 0 1) := by
        rw [show (4 : F) * (M 0 1 * M 1 0) = M 0 1 * (4 * M 1 0) by ring, map_mul]
        exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mul_mem h4mem (hM 1 0)))
      exact lt_of_le_of_lt this hb'
  rw [← hkey, hdisc] at hlt
  exact lt_irrefl _ hlt

/-- `v(2x) ≤ v(2)` for `x ∈ O`. -/
theorem valuation_two_mul_le {x : F} (hx : x ∈ O) : O.valuation (2 * x) ≤ O.valuation 2 := by
  rw [map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)

/-- **The place `2` for `ℤ[√−p]`, `p ≡ 1 mod 4`.** Let `O` have residue field `𝔽₂` with `2O` its maximal ideal, `n` a unit
with `(n + 1)/2` a unit. For `M` integral with `tr M = 0`, `det M = n`, one of `e₁`, `e₂` makes `det [w | M w]` a unit:
otherwise `b, c ∈ 2O` and `−a² ≡ n mod 4`, which `a ∈ 2O` and `a ∈ 1 + 2O` both rule out. On the proof path: the place `2`
when `p ≡ 1 mod 4`, where `ℤ[√−p]` is the ring of integers and `2` ramifies. -/
theorem hasUnitColPair_two_of_one_mod_four (h20 : (2 : F) ≠ 0) (h2 : O.valuation (2 : F) < 1)
    (hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1)
    (hdiv : ∀ x ∈ O, O.valuation x < 1 → x / 2 ∈ O) (n : F) (hn : O.valuation n = 1)
    (hn1 : O.valuation ((n + 1) / 2) = 1)
    (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (htr : M 0 0 + M 1 1 = 0)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n) : HasUnitColPair O M := by
  apply hasUnitColPair_of
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hb, -⟩ := hcon
  have hc' := hdiv _ (hM 1 0) (valuation_lt_one_of_mem O (hM 1 0) hc)
  have hb' := hdiv _ (hM 0 1) (valuation_lt_one_of_mem O (hM 0 1) hb)
  have hd : M 1 1 = -M 0 0 := by linear_combination htr
  rcases hres _ (hM 0 0) with ha | ha
  · have ha' := hdiv _ (hM 0 0) ha
    have hnform : n = 2 * (-2 * (M 0 0 / 2) ^ 2 - 2 * (M 0 1 / 2) * (M 1 0 / 2)) := by
      rw [← hdet, hd]; field_simp
    have hmem : -2 * (M 0 0 / 2) ^ 2 - 2 * (M 0 1 / 2) * (M 1 0 / 2) ∈ O := by
      have h2m : (2 : F) ∈ O := by simp
      exact sub_mem (mul_mem (neg_mem h2m) (pow_mem ha' 2)) (mul_mem (mul_mem h2m hb') hc')
    have := valuation_two_mul_le O hmem
    rw [← hnform, hn] at this
    exact absurd (lt_of_le_of_lt this h2) (lt_irrefl _)
  · have ha' := hdiv _ (sub_mem (hM 0 0) O.one_mem) ha
    have hnform : (n + 1) / 2 = 2 * (-((M 0 0 - 1) / 2) - ((M 0 0 - 1) / 2) ^ 2 - (M 0 1 / 2) * (M 1 0 / 2)) := by
      rw [← hdet, hd]; field_simp; ring
    have hmem : -((M 0 0 - 1) / 2) - ((M 0 0 - 1) / 2) ^ 2 - (M 0 1 / 2) * (M 1 0 / 2) ∈ O :=
      sub_mem (sub_mem (neg_mem ha') (pow_mem ha' 2)) (mul_mem hb' hc')
    have := valuation_two_mul_le O hmem
    rw [← hnform, hn1] at this
    exact absurd (lt_of_le_of_lt this h2) (lt_irrefl _)

/-- **The place `2` for `ℤ[√−p]` when `(1 + √−p)/2` is not integral.** With `O` as above, `n` a unit, `M` integral with
`tr M = 0`, `det M = n` and `(M + 1)/2` not integral, one of `e₁`, `e₂` makes `det [w | M w]` a unit: otherwise `b, c ∈ 2O`,
`a ∉ 2O` (else `n ∈ 2O`), so `a ∈ 1 + 2O` and `(M + 1)/2` is integral. On the proof path: the lattices at `p ≡ 3 mod 4`
whose ring at `2` is `ℤ₂[√−p]` and not the ring of integers. -/
theorem hasUnitColPair_two_of_not_half (h20 : (2 : F) ≠ 0)
    (hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1)
    (hdiv : ∀ x ∈ O, O.valuation x < 1 → x / 2 ∈ O) (n : F) (hn : O.valuation n = 1)
    (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O) (htr : M 0 0 + M 1 1 = 0)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n)
    (hnot : ¬ ∀ i j, (M + 1) i j / 2 ∈ O) : HasUnitColPair O M := by
  apply hasUnitColPair_of
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hb, -⟩ := hcon
  have hc1 := valuation_lt_one_of_mem O (hM 1 0) hc
  have hb1 := valuation_lt_one_of_mem O (hM 0 1) hb
  have hc' := hdiv _ (hM 1 0) hc1
  have hb' := hdiv _ (hM 0 1) hb1
  have hd : M 1 1 = -M 0 0 := by linear_combination htr
  rcases hres _ (hM 0 0) with ha | ha
  · have hnform : n = -(M 0 0) ^ 2 - M 0 1 * M 1 0 := by rw [← hdet, hd]; ring
    have hlt : O.valuation (-(M 0 0) ^ 2 - M 0 1 * M 1 0) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_neg, map_pow]
        exact pow_lt_one₀ zero_le ha two_ne_zero
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hM 1 0))) hb1
    rw [← hnform, hn] at hlt
    exact lt_irrefl _ hlt
  · have ha' := hdiv _ (sub_mem (hM 0 0) O.one_mem) ha
    apply hnot
    intro i j
    fin_cases i <;> fin_cases j
    · have : ((M + 1) 0 0) / 2 = (M 0 0 - 1) / 2 + 1 := by simp; field_simp; ring
      simp only [Fin.zero_eta, Fin.isValue] at this ⊢
      rw [this]; exact add_mem ha' O.one_mem
    · have : ((M + 1) 0 1) / 2 = M 0 1 / 2 := by simp
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at this ⊢
      rw [this]; exact hb'
    · have : ((M + 1) 1 0) / 2 = M 1 0 / 2 := by simp
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at this ⊢
      rw [this]; exact hc'
    · have : ((M + 1) 1 1) / 2 = -((M 0 0 - 1) / 2) := by simp [hd]; field_simp; ring
      simp only [Fin.isValue, Fin.mk_one] at this ⊢
      rw [this]; exact neg_mem ha'

/-- **Units of `O[Θ]` at the place `2`, `Θ² = Θ − n`.** For `s, t ∈ O` with `s² + st + nt²` a unit: either `t ∈ 2O`
(`s + tΘ` already lies in `O + 2OΘ = O[2Θ − 1]`), or `n` is a unit and `s ∈ 2O` (`s + tΘ ∈ Θ · O[2Θ − 1]`), or `n` is a
unit and `s + t ∈ 2O` (`s + tΘ ∈ (1 − Θ) · O[2Θ − 1]`). When `n ∈ 2O` only the first case occurs. On the proof path: the
lattices over a fixed `𝒪_K`-lattice at `p ≡ 3 mod 4` are at most three, and one when `p ≡ 7 mod 8`. -/
theorem unit_class_two (h2 : O.valuation (2 : F) < 1)
    (hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1) (n : F) (hnO : n ∈ O)
    (s t : F) (hs : s ∈ O) (ht : t ∈ O) (hN : O.valuation (s ^ 2 + s * t + n * t ^ 2) = 1) :
    O.valuation t < 1 ∨ (O.valuation n = 1 ∧ O.valuation s < 1) ∨ (O.valuation n = 1 ∧ O.valuation (s + t) < 1) := by
  rcases hres t ht with ht0 | ht1
  · exact Or.inl ht0
  right
  have hsle := (O.valuation_le_one_iff s).2 hs
  have htle := (O.valuation_le_one_iff t).2 ht
  rcases hres s hs with hs0 | hs1
  · left
    refine ⟨?_, hs0⟩
    by_contra hn
    have hn' := valuation_lt_one_of_mem O hnO hn
    have : O.valuation (s ^ 2 + s * t + n * t ^ 2) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_pow]; exact pow_lt_one₀ zero_le hs0 two_ne_zero
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' htle) hs0
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (by rw [map_pow]; exact pow_le_one₀ zero_le htle)) hn'
    rw [hN] at this
    exact lt_irrefl _ this
  · right
    have hst : O.valuation (s + t) < 1 := by
      have : s + t = (s - 1) + (t - 1) + 2 := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt hs1 ht1)) h2)
    refine ⟨?_, hst⟩
    by_contra hn
    have hn' := valuation_lt_one_of_mem O hnO hn
    have : O.valuation (s ^ 2 + s * t + n * t ^ 2) < 1 := by
      have heq : s ^ 2 + s * t + n * t ^ 2 = s * (s + t) + n * t ^ 2 := by ring
      rw [heq]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hsle) hst
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (by rw [map_pow]; exact pow_le_one₀ zero_le htle)) hn'
    rw [hN] at this
    exact lt_irrefl _ this

/-- Integral `2 × 2` matrices. -/
def IsIntMat (A : Matrix (Fin 2) (Fin 2) F) : Prop := ∀ i j, A i j ∈ O

theorem isIntMat_mul {A C : Matrix (Fin 2) (Fin 2) F} (hA : IsIntMat O A) (hC : IsIntMat O C) :
    IsIntMat O (A * C) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hA _ _) (hC _ _)) (mul_mem (hA _ _) (hC _ _))

theorem isIntMat_add {A C : Matrix (Fin 2) (Fin 2) F} (hA : IsIntMat O A) (hC : IsIntMat O C) :
    IsIntMat O (A + C) := fun i j => add_mem (hA i j) (hC i j)

theorem isIntMat_smul {A : Matrix (Fin 2) (Fin 2) F} {s : F} (hs : s ∈ O) (hA : IsIntMat O A) :
    IsIntMat O (s • A) := fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_mem hs (hA i j)

theorem isIntMat_one : IsIntMat O (1 : Matrix (Fin 2) (Fin 2) F) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact O.one_mem
  · exact O.zero_mem

theorem isIntMat_smul_one_add_smul {M : Matrix (Fin 2) (Fin 2) F} {s t : F} (hs : s ∈ O) (ht : t ∈ O)
    (hM : IsIntMat O M) : IsIntMat O (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • M) :=
  isIntMat_add O (isIntMat_smul O hs (isIntMat_one O)) (isIntMat_smul O ht hM)

theorem det_mem_of_isIntMat {A : Matrix (Fin 2) (Fin 2) F} (hA : IsIntMat O A) : A.det ∈ O := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (hA _ _) (hA _ _)) (mul_mem (hA _ _) (hA _ _))

/-- `det (s + t M) = s² + s t tr M + t² det M`. -/
theorem det_smul_one_add_smul (M : Matrix (Fin 2) (Fin 2) F) (s t : F) :
    (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • M).det =
      s ^ 2 + s * t * (M 0 0 + M 1 1) + t ^ 2 * M.det := by
  simp [Matrix.det_fin_two]
  ring

/-- A matrix with integral entries and unit determinant has an integral inverse. -/
theorem isIntMat_inv_of_det {A : Matrix (Fin 2) (Fin 2) F} (hA : IsIntMat O A) (hd : O.valuation A.det = 1) :
    IsIntMat O ((A.det)⁻¹ • A.adjugate) ∧ A * ((A.det)⁻¹ • A.adjugate) = 1 ∧ ((A.det)⁻¹ • A.adjugate) * A = 1 := by
  have h0 := ne_zero_of_valuation_eq_one O hd
  refine ⟨isIntMat_smul O (inv_mem_of_valuation_eq_one O hd) (adjugate_integral O A hA), ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h0, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- `det (P + ℓ Q) − det P ∈ ℓ O` for integral `P`, `Q`. -/
theorem det_add_smul_sub (P Q : Matrix (Fin 2) (Fin 2) F) (ℓ : F) :
    (P + ℓ • Q).det = P.det + ℓ * (P 0 0 * Q 1 1 + Q 0 0 * P 1 1 - P 0 1 * Q 1 0 - Q 0 1 * P 1 0 +
      ℓ * Q.det) := by
  simp [Matrix.det_fin_two]
  ring

/-- **The key step at a split place.** Let `X⁻¹ H X` and `Y⁻¹ H Y` be integral with trace `t`, determinant `n` and unit
test vectors, `X⁻¹ Y` integral but `Y⁻¹ X` not (so `Y M₂(O) ⊊ X M₂(O)`). Then there are integers `c, d` with
`c² + tcd + nd²` in the maximal ideal such that `Y M₂(O) ⊆ (c + dH) X M₂(O) + ℓ X M₂(O)`, and `X` is not in the right-hand
side. On the proof path: a lattice strictly inside another, both stable under `Θ`, lies inside `𝔩 · I` for the ideal
`𝔩 = (c + dθ, ℓ)` of `𝒪_K`, which is strictly smaller than `I`. -/
theorem key_split (ℓ : F) (hℓ0 : ℓ ≠ 0) (hℓ : O.valuation ℓ < 1)
    (hdiv : ∀ x ∈ O, O.valuation x < 1 → x / ℓ ∈ O) (hres : ∀ x ∈ O, ∃ m : ℤ, O.valuation (x - m) < 1)
    (H X Xi Y Yi : Matrix (Fin 2) (Fin 2) F)
    (hX : Xi * X = 1) (hX' : X * Xi = 1) (hY : Yi * Y = 1) (hY' : Y * Yi = 1) (t n : ℤ)
    (htr : (Xi * H * X) 0 0 + (Xi * H * X) 1 1 = t) (hdet : (Xi * H * X).det = n)
    (hM : IsIntMat O (Xi * H * X)) (hM' : IsIntMat O (Yi * H * Y))
    (hw : HasUnitColPair O (Xi * H * X)) (hw' : HasUnitColPair O (Yi * H * Y))
    (hle : IsIntMat O (Xi * Y)) (hne : ¬ IsIntMat O (Yi * X)) :
    ∃ c d : ℤ, O.valuation ((c ^ 2 + t * c * d + n * d ^ 2 : ℤ) : F) < 1 ∧
      (∀ A, IsIntMat O A → ∃ A₁ A₂, IsIntMat O A₁ ∧ IsIntMat O A₂ ∧
        Y * A = ((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • H) * X * A₁ + ℓ • (X * A₂)) ∧
      ¬ ∃ A₁ A₂, IsIntMat O A₁ ∧ IsIntMat O A₂ ∧
        X = ((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • H) * X * A₁ + ℓ • (X * A₂) := by
  obtain ⟨w, hwO, hw1, hδ⟩ := hw
  obtain ⟨w', hwO', -, hδ'⟩ := hw'
  obtain ⟨α, β, U, Ui, hU, hUi, hUU, hUiU, hYeq⟩ :=
    exists_eq_smul_add_smul_mul_mul O H X Xi Y Yi hX hX' hY hY' w w' hwO hwO' hM hM' hδ hδ'
  set M := Xi * H * X with hMdef
  have hKX : (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H) * X = X * (α • 1 + β • M) := by
    rw [hMdef, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one,
      ← mul_assoc, ← mul_assoc, hX', one_mul]
  have hXiY : Xi * Y = (α • 1 + β • M) * U := by
    rw [hYeq, ← mul_assoc, hKX, ← mul_assoc, hX, one_mul]
  have hαβint : IsIntMat O (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • M) := by
    have : α • (1 : Matrix (Fin 2) (Fin 2) F) + β • M = Xi * Y * Ui := by
      rw [hXiY, mul_assoc, hUU, mul_one]
    rw [this]
    exact isIntMat_mul O hle hUi
  obtain ⟨hα, hβ⟩ := mem_of_smul_add_smul_mem O M hM w hwO hw1 hδ α β hαβint
  have hNk : (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • M).det = α ^ 2 + t * α * β + n * β ^ 2 := by
    rw [det_smul_one_add_smul, htr, hdet]; ring
  have hNklt : O.valuation (α ^ 2 + t * α * β + n * β ^ 2) < 1 := by
    have hmem : α ^ 2 + t * α * β + n * β ^ 2 ∈ O := by
      rw [← hNk]; exact det_mem_of_isIntMat O hαβint
    refine valuation_lt_one_of_mem O hmem fun h1 => hne ?_
    rw [← hNk] at h1
    obtain ⟨hinv, hinv1, -⟩ := isIntMat_inv_of_det O hαβint h1
    set Kinv := ((α • (1 : Matrix (Fin 2) (Fin 2) F) + β • M).det)⁻¹ • (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • M).adjugate
    have hYX : Yi * X = Ui * Kinv := by
      have hY2 : Y = X * (α • 1 + β • M) * U := by rw [hYeq, hKX]
      calc Yi * X = Yi * X * ((α • 1 + β • M) * U * Ui * Kinv) := by
            rw [mul_assoc (α • 1 + β • M) U Ui, hUU, mul_one, hinv1, mul_one]
        _ = Yi * (X * (α • 1 + β • M) * U) * Ui * Kinv := by simp only [mul_assoc]
        _ = Ui * Kinv := by rw [← hY2, hY, one_mul]
    rw [hYX]
    exact isIntMat_mul O hUi hinv
  obtain ⟨c, hc⟩ := hres α hα
  obtain ⟨d, hd⟩ := hres β hβ
  have hcO : ((c : ℤ) : F) ∈ O := by simp
  have hdO : ((d : ℤ) : F) ∈ O := by simp
  have htO : ((t : ℤ) : F) ∈ O := by simp
  have hnO : ((n : ℤ) : F) ∈ O := by simp
  have hσ := hdiv _ (sub_mem hα hcO) hc
  have hτ := hdiv _ (sub_mem hβ hdO) hd
  have hN : O.valuation ((c ^ 2 + t * c * d + n * d ^ 2 : ℤ) : F) < 1 := by
    have hdiff : ((c ^ 2 + t * c * d + n * d ^ 2 : ℤ) : F) = (α ^ 2 + t * α * β + n * β ^ 2) +
        ((c - α) * (c + α) + t * ((c - α) * d + α * (d - β)) + n * ((d - β) * (d + β))) := by
      push_cast; ring
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hNklt ?_)
    have hca : O.valuation ((c : F) - α) < 1 := by rw [← Valuation.map_neg, neg_sub]; exact hc
    have hdb : O.valuation ((d : F) - β) < 1 := by rw [← Valuation.map_neg, neg_sub]; exact hd
    have hle1 : ∀ x ∈ O, O.valuation x ≤ 1 := fun x hx => (O.valuation_le_one_iff x).2 hx
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt ?_ ?_)) ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle1 _ (add_mem hcO hα))) hca
    · rw [map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' (hle1 _ htO)) ?_
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle1 _ hdO)) hca
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle1 _ hα)) hdb
    · rw [map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' (hle1 _ hnO)) ?_
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle1 _ (add_mem hdO hβ))) hdb
  refine ⟨c, d, hN, ?_, ?_⟩
  · intro A hA
    refine ⟨U * A, (((α - c) / ℓ) • (1 : Matrix (Fin 2) (Fin 2) F) + ((β - d) / ℓ) • M) * U * A,
      isIntMat_mul O hU hA, isIntMat_mul O (isIntMat_mul O (isIntMat_smul_one_add_smul O hσ hτ hM) hU) hA, ?_⟩
    have hsplit : α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H = ((c : F) • 1 + (d : F) • H) +
        ℓ • (((α - c) / ℓ) • 1 + ((β - d) / ℓ) • H) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hℓ0, mul_div_cancel₀ _ hℓ0, sub_smul, sub_smul]
      abel
    have hXM : (((α - c) / ℓ) • (1 : Matrix (Fin 2) (Fin 2) F) + ((β - d) / ℓ) • H) * X =
        X * (((α - c) / ℓ) • 1 + ((β - d) / ℓ) • M) := by
      rw [hMdef, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one,
        ← mul_assoc, ← mul_assoc, hX', one_mul]
    rw [hYeq, hsplit, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hXM, add_mul, smul_mul_assoc]
    simp only [mul_assoc]
  · rintro ⟨A₁, A₂, hA₁, hA₂, hXeq⟩
    have hKM : Xi * ((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • H) * X = (c : F) • 1 + (d : F) • M := by
      rw [hMdef, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hX, mul_smul_comm, smul_mul_assoc]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) F) = ((c : F) • 1 + (d : F) • M) * A₁ + ℓ • A₂ := by
      have : Xi * X = Xi * (((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • H) * X * A₁ + ℓ • (X * A₂)) :=
        congrArg (fun Z => Xi * Z) hXeq
      rw [hX, mul_add, mul_smul_comm, ← mul_assoc Xi X A₂, hX, one_mul, ← mul_assoc, ← mul_assoc, hKM] at this
      exact this
    have hPint : IsIntMat O (((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • M) * A₁) :=
      isIntMat_mul O (isIntMat_smul_one_add_smul O hcO hdO hM) hA₁
    have hdetP : (((c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • M) * A₁).det =
        ((c ^ 2 + t * c * d + n * d ^ 2 : ℤ) : F) * A₁.det := by
      rw [Matrix.det_mul, det_smul_one_add_smul, htr, hdet]; push_cast; ring
    have hlt : O.valuation (1 : F) < 1 := by
      have hdet1 := congrArg Matrix.det h1
      rw [Matrix.det_one, det_add_smul_sub, hdetP] at hdet1
      rw [hdet1]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
          (det_mem_of_isIntMat O hA₁))) hN
      · rw [map_mul]
        refine lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)) hℓ
        refine add_mem (sub_mem (sub_mem (add_mem (mul_mem (hPint _ _) (hA₂ _ _)) (mul_mem (hA₂ _ _) (hPint _ _)))
          (mul_mem (hPint _ _) (hA₂ _ _))) (mul_mem (hA₂ _ _) (hPint _ _))) (mul_mem ?_ (det_mem_of_isIntMat O hA₂))
        exact (O.valuation_le_one_iff _).1 hℓ.le
    simp at hlt

/-- **Trace and determinant of a non-scalar root.** If `M² = t M − n` and `M` is not scalar then `tr M = t` and
`det M = n` (Cayley–Hamilton). On the proof path: the image of `Θ` at a split place has the trace and norm of `θ`. -/
theorem trace_det_of_sq (M : Matrix (Fin 2) (Fin 2) F) (t n : F)
    (hM : M * M = t • M - n • (1 : Matrix (Fin 2) (Fin 2) F)) (hns : ∀ c : F, M ≠ c • 1) :
    M 0 0 + M 1 1 = t ∧ M.det = n := by
  have hCH : M * M = (M 0 0 + M 1 1) • M - M.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have h : (t - (M 0 0 + M 1 1)) • M = (n - M.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have := hM.symm.trans hCH
    rw [sub_smul, sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.1 this
  by_cases ht : t - (M 0 0 + M 1 1) = 0
  · refine ⟨by linear_combination -ht, ?_⟩
    rw [ht, zero_smul] at h
    have h00 := congrArg (fun A => A 0 0) h
    simp at h00
    linear_combination h00
  · exfalso
    apply hns ((n - M.det) / (t - (M 0 0 + M 1 1)))
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- `(s + tH)(x + yH) = (sx − tyn) + (sy + tx + ty) H` when `H² = H − n`. -/
theorem smul_add_smul_mul (H : Matrix (Fin 2) (Fin 2) F) (n : F)
    (hH : H * H = H - n • (1 : Matrix (Fin 2) (Fin 2) F)) (s t x y : F) :
    (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • H) * (x • 1 + y • H) =
      (s * x - t * y * n) • 1 + (s * y + t * x + t * y) • H := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    one_mul, one_mul, mul_one, hH, smul_sub, smul_smul, add_smul, add_smul, sub_smul, mul_smul, mul_smul]
  abel

/-- **Two lattices of `ℤ₂[√−p]` type over the same `𝒪`-lattice.** At the place `2`, for `p ≡ 3 mod 4`: let `H` be the image of
`Θ = (1 + √−p)/2`, `H² = H − n`, `W = 2H − 1`, and `Y₁, Y₂` with `Yᵢ⁻¹ W Yᵢ` integral and `Yᵢ⁻¹ H Yᵢ` not integral, both
spanning `X M₂(O)` together with `H Yᵢ M₂(O)`, where `X⁻¹ H X` is integral. Then `Y₂ = c Y₁ U` with `U ∈ GL₂(O)` and
`c ∈ {1, H, 1 − H}`, and `c = 1` when `n ∈ 2O`. On the proof path: the right ideals of type `ℤ[√−p]` under a fixed
`𝒪_K`-stable right ideal are at most three, one when `p ≡ 7 mod 8`. -/
theorem fib_two (h20 : (2 : F) ≠ 0) (h2 : O.valuation (2 : F) < 1)
    (hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1)
    (hdiv : ∀ x ∈ O, O.valuation x < 1 → x / 2 ∈ O) (n : F) (hnO : n ∈ O)
    (H X Xi Y₁ Y₁i Y₂ Y₂i : Matrix (Fin 2) (Fin 2) F)
    (hXi : Xi * X = 1) (hX' : X * Xi = 1) (hY₁ : Y₁i * Y₁ = 1) (hY₁' : Y₁ * Y₁i = 1)
    (hY₂ : Y₂i * Y₂ = 1) (hY₂' : Y₂ * Y₂i = 1)
    (hH : H * H = H - n • (1 : Matrix (Fin 2) (Fin 2) F))
    (hM₁ : IsIntMat O (Y₁i * (2 • H - 1) * Y₁)) (hM₂ : IsIntMat O (Y₂i * (2 • H - 1) * Y₂))
    (htr₁ : (Y₁i * (2 • H - 1) * Y₁) 0 0 + (Y₁i * (2 • H - 1) * Y₁) 1 1 = 0)
    (hdet₁ : (Y₁i * (2 • H - 1) * Y₁).det = 4 * n - 1)
    (htr₂ : (Y₂i * (2 • H - 1) * Y₂) 0 0 + (Y₂i * (2 • H - 1) * Y₂) 1 1 = 0)
    (hdet₂ : (Y₂i * (2 • H - 1) * Y₂).det = 4 * n - 1)
    (hp : O.valuation (4 * n - 1) = 1)
    (hns₁ : ¬ IsIntMat O (Y₁i * H * Y₁)) (hns₂ : ¬ IsIntMat O (Y₂i * H * Y₂))
    (hXH : IsIntMat O (Xi * H * X)) (hwX : HasUnitColPair O (Xi * H * X))
    (hspan₁ : ∀ A, IsIntMat O A → ∃ B C, IsIntMat O B ∧ IsIntMat O C ∧ X * A = Y₁ * B + H * Y₁ * C)
    (hspan₁' : ∀ B C, IsIntMat O B → IsIntMat O C → ∃ A, IsIntMat O A ∧ Y₁ * B + H * Y₁ * C = X * A)
    (hspan₂ : ∀ A, IsIntMat O A → ∃ B C, IsIntMat O B ∧ IsIntMat O C ∧ X * A = Y₂ * B + H * Y₂ * C)
    (hspan₂' : ∀ B C, IsIntMat O B → IsIntMat O C → ∃ A, IsIntMat O A ∧ Y₂ * B + H * Y₂ * C = X * A) :
    ∃ c : Matrix (Fin 2) (Fin 2) F, (c = 1 ∨ c = H ∨ c = 1 - H) ∧ (O.valuation n < 1 → c = 1) ∧
      ∃ U Ui : Matrix (Fin 2) (Fin 2) F, IsIntMat O U ∧ IsIntMat O Ui ∧ U * Ui = 1 ∧ Ui * U = 1 ∧
        Y₂ = c * Y₁ * U := by
  set W : Matrix (Fin 2) (Fin 2) F := 2 • H - 1 with hW
  -- the half-integrality test for `(M + 1)/2`
  have hhalf : ∀ (Z Zi : Matrix (Fin 2) (Fin 2) F), Zi * Z = 1 → ¬ IsIntMat O (Zi * H * Z) →
      ¬ ∀ i j, (Zi * W * Z + 1) i j / 2 ∈ O := by
    intro Z Zi hZ hns hall
    apply hns
    intro i j
    have : (Zi * H * Z) i j = (Zi * W * Z + 1) i j / 2 := by
      have hWZ : Zi * W * Z + 1 = (2 : F) • (Zi * H * Z) := by
        rw [hW, mul_sub, sub_mul, mul_one, hZ, sub_add_cancel, ← nsmul_eq_smul_cast F 2, mul_smul_comm, smul_mul_assoc]
      rw [hWZ, Matrix.smul_apply, smul_eq_mul]
      field_simp
    rw [this]; exact hall i j
  have hw₁ := hasUnitColPair_two_of_not_half O h20 hres hdiv _ hp _ hM₁ htr₁
    (by rw [Matrix.det_fin_two] at hdet₁; exact hdet₁) (hhalf Y₁ Y₁i hY₁ hns₁)
  have hw₂ := hasUnitColPair_two_of_not_half O h20 hres hdiv _ hp _ hM₂ htr₂
    (by rw [Matrix.det_fin_two] at hdet₂; exact hdet₂) (hhalf Y₂ Y₂i hY₂ hns₂)
  obtain ⟨w₁, hw₁O, -, hδ₁⟩ := hw₁
  obtain ⟨w₂, hw₂O, -, hδ₂⟩ := hw₂
  obtain ⟨α, β, U, Ui, hU, hUi, hUU, hUiU, hYeq⟩ :=
    exists_eq_smul_add_smul_mul_mul O W Y₁ Y₁i Y₂ Y₂i hY₁ hY₁' hY₂ hY₂' w₁ w₂ hw₁O hw₂O hM₁ hM₂ hδ₁ hδ₂
  -- `k = α + βW = s + tH`
  set s := α - β
  set t := 2 * β
  have hk : α • (1 : Matrix (Fin 2) (Fin 2) F) + β • W = s • 1 + t • H := by
    rw [hW, smul_sub, smul_one_eq_diagonal, sub_smul, mul_smul]
    simp only [s, t, ← nsmul_eq_smul_cast F 2, two_smul, smul_add]
    abel
  set k := s • (1 : Matrix (Fin 2) (Fin 2) F) + t • H with hkdef
  rw [hk] at hYeq
  have hkH : k * H = H * k := by
    rw [hkdef, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one]
  -- `k` and its inverse preserve `X M₂(O)`
  set ki := Y₁ * U * Y₂i with hkidef
  have hkki : k * ki = 1 := by
    rw [hkidef, ← mul_assoc, ← mul_assoc]
    have : k * Y₁ * U = Y₂ := hYeq.symm
    rw [this, hY₂']
  have hkik : ki * k = 1 := by
    have h1 : k * (ki * k) = k := by rw [← mul_assoc, hkki, one_mul]
    have hdk : k.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hkki
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hinv : IsUnit k := (Matrix.isUnit_iff_isUnit_det k).2 (Ne.isUnit hdk)
    exact (hinv.mul_left_cancel (by rw [h1, mul_one]))
  have hkiH : ki * H = H * ki := by
    calc ki * H = ki * H * (k * ki) := by rw [hkki, mul_one]
      _ = ki * (H * k) * ki := by simp only [mul_assoc]
      _ = ki * (k * H) * ki := by rw [hkH]
      _ = H * ki := by rw [← mul_assoc, ← mul_assoc, hkik, one_mul]
  have hY₂k : Y₂ = k * Y₁ * U := hYeq
  have hY₁k : Y₁ = ki * Y₂ * Ui := by
    rw [hY₂k, ← mul_assoc, ← mul_assoc, hkik, one_mul, mul_assoc, hUU, mul_one]
  have hpres : ∀ (κ Y Y' V : Matrix (Fin 2) (Fin 2) F), κ * H = H * κ → Y' = κ * Y * V → IsIntMat O V →
      (∀ A, IsIntMat O A → ∃ B C, IsIntMat O B ∧ IsIntMat O C ∧ X * A = Y * B + H * Y * C) →
      (∀ B C, IsIntMat O B → IsIntMat O C → ∃ A, IsIntMat O A ∧ Y' * B + H * Y' * C = X * A) →
      IsIntMat O (Xi * κ * X) := by
    intro κ Y Y' V hκH hY' hV hsp hsp'
    obtain ⟨B, C, hB, hC, hXA⟩ := hsp 1 (isIntMat_one O)
    rw [mul_one] at hXA
    obtain ⟨Vi, hVi, hVVi, hViV⟩ : ∃ Vi, IsIntMat O Vi ∧ V * Vi = 1 ∧ Vi * V = 1 := by
      exact ⟨_, _, _, _⟩
    sorry
  sorry

end LocalMatrix

end RH.OggTheorem
