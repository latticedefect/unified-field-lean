import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Real.Sqrt

/-!
# Hyperbolic five-space and the quaternionic matrices acting on it

A `2 × 2` Hermitian matrix over Hamilton's quaternions, `X = [[α, q], [q̄, β]]` with `α, β` real, has the determinant
`δ X = αβ − |q|²` (`delta`), a Lorentzian form of signature `(1, 5)`. A point `(z, t)` of `ℍ⁵ = {z ∈ ℍ, t > 0}` is the
Hermitian matrix `[[(|z|² + t²)/t, z/t], [z̄/t, 1/t]]` of determinant `1` (`herm`, `delta_herm`). A quaternionic matrix `S`
acts by `X ↦ S X S†`, read back as a point (`act`), as in Feingold–Kleinschmidt–Nicolai (arXiv:0805.3018, §2–§3).

* `delta_cong`: `δ(S X S†) = δ(S S†) · δ X` for every Hermitian `X`. `S` is a product of elementary matrices
  (`factor_ne`), each of which scales `δ` (`scales_upper`, `scales_lower`, `scales_diag2`, `scales_swap2`).
* `herm_act`: the image of `P` is `S · herm P · S†` divided by `√δ(S S†)`.
* `act_mul`, `act_one`, `act_neg`: an action of the matrices with `δ(S S†) > 0`, through which `±S` act alike.
* `coshDist_eq`, `coshDist_act`: `cosh` of the hyperbolic distance is `1 + (|z − w|² + (t − s)²)/(2ts)`, and every such
  matrix keeps it.

On the proof path: the space on which the quaternionic modular group and its Hecke operators act
(`RH.QuaternionRung.heckeOp`), the `ℍ⁵` rung of the ladder `ℍ₂, ℍ₃, ℍ₅, ℍ₉` (`RH.SelbergHalf.ladder_axes`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuaternionRung

open Matrix Quaternion
open scoped Quaternion Matrix

/-- `2 × 2` matrices over Hamilton's quaternions. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℍ[ℝ]

/-! ## 1. Hermitian matrices and their determinant -/

/-- The Hermitian matrix `[[α, q], [q̄, β]]`. -/
def mkH (α β : ℝ) (q : ℍ[ℝ]) : M2 := !![(α : ℍ[ℝ]), q; star q, (β : ℍ[ℝ])]

/-- **The determinant of a Hermitian matrix**, `δ X = x₀₀ x₁₁ − |x₀₁|²`. -/
def delta (X : M2) : ℝ := (X 0 0).re * (X 1 1).re - normSq (X 0 1)

theorem mkH_isHermitian (α β : ℝ) (q : ℍ[ℝ]) : (mkH α β q).IsHermitian :=
  IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [mkH, star_coe]

theorem delta_mkH (α β : ℝ) (q : ℍ[ℝ]) : delta (mkH α β q) = α * β - normSq q := by
  simp [delta, mkH]

theorem eq_mkH {X : M2} (hX : X.IsHermitian) : X = mkH (X 0 0).re (X 1 1).re (X 0 1) := by
  have h00 : star (X 0 0) = X 0 0 := by simpa using congrFun (congrFun hX 0) 0
  have h11 : star (X 1 1) = X 1 1 := by simpa using congrFun (congrFun hX 1) 1
  have h10 : star (X 0 1) = X 1 0 := by simpa using congrFun (congrFun hX 1) 0
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact star_eq_self.1 h00
  · rfl
  · exact h10.symm
  · exact star_eq_self.1 h11

theorem delta_one : delta (1 : M2) = 1 := by simp [delta]

/-- The polar form of `δ`: `δ(X + Y) = δ X + δ Y + 2 · pair X Y`. -/
def pair (X Y : M2) : ℝ :=
  ((X 0 0).re * (Y 1 1).re + (Y 0 0).re * (X 1 1).re) / 2 - (X 0 1 * star (Y 0 1)).re

theorem delta_add (X Y : M2) : delta (X + Y) = delta X + delta Y + 2 * pair X Y := by
  simp only [delta, pair, Matrix.add_apply, re_add, normSq_add]
  ring

theorem pair_smul (c : ℝ) (X Y : M2) : pair (c • X) (c • Y) = c ^ 2 * pair X Y := by
  simp only [pair, Matrix.smul_apply, re_smul, smul_eq_mul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  ring

/-! ## 2. Elementary matrices scale `δ` -/

/-- `[[1, x], [0, 1]]`. -/
def upper (x : ℍ[ℝ]) : M2 := !![1, x; 0, 1]

/-- `[[1, 0], [y, 1]]`. -/
def lower (y : ℍ[ℝ]) : M2 := !![1, 0; y, 1]

/-- `[[u, 0], [0, v]]`. -/
def diag2 (u v : ℍ[ℝ]) : M2 := !![u, 0; 0, v]

/-- `[[0, 1], [1, 0]]`. -/
def swap2 : M2 := !![0, 1; 1, 0]

/-- `S` multiplies `δ` by `k` on every Hermitian matrix. -/
def Scales (S : M2) (k : ℝ) : Prop := ∀ X : M2, X.IsHermitian → delta (S * X * Sᴴ) = k * delta X

theorem Scales.mul {S T : M2} {k l : ℝ} (hS : Scales S k) (hT : Scales T l) : Scales (S * T) (k * l) := by
  intro X hX
  have e : S * T * X * (S * T)ᴴ = S * (T * X * Tᴴ) * Sᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hS (T * X * Tᴴ) (isHermitian_mul_mul_conjTranspose T hX), hT X hX]
  ring

theorem scales_upper (x : ℍ[ℝ]) : Scales (upper x) 1 := by
  intro X hX
  rw [eq_mkH hX]
  simp only [delta, upper, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, star_one, one_mul, zero_mul,
    mul_one, mul_zero, add_zero, zero_add, normSq_def', re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
    imK_mul, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe]
  ring

theorem scales_lower (y : ℍ[ℝ]) : Scales (lower y) 1 := by
  intro X hX
  rw [eq_mkH hX]
  simp only [delta, lower, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, star_one, one_mul, zero_mul,
    mul_one, mul_zero, add_zero, zero_add, normSq_def', re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
    imK_mul, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe]
  ring

theorem scales_swap2 : Scales swap2 1 := by
  intro X hX
  rw [eq_mkH hX]
  simp only [delta, swap2, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, star_one, one_mul, zero_mul,
    mul_one, mul_zero, add_zero, zero_add, re_coe, normSq_star]
  ring

theorem scales_diag2 (u v : ℍ[ℝ]) : Scales (diag2 u v) (normSq u * normSq v) := by
  intro X hX
  rw [eq_mkH hX]
  set α := (X 0 0).re
  set β := (X 1 1).re
  set q := X 0 1
  have e00 : ((diag2 u v * mkH α β q * (diag2 u v)ᴴ) 0 0).re = α * normSq u := by
    simp only [diag2, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, zero_mul, mul_zero, add_zero,
      zero_add]
    rw [← coe_commutes, mul_assoc, self_mul_star, ← coe_mul, re_coe]
  have e11 : ((diag2 u v * mkH α β q * (diag2 u v)ᴴ) 1 1).re = β * normSq v := by
    simp only [diag2, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, zero_mul, mul_zero, add_zero,
      zero_add]
    rw [← coe_commutes, mul_assoc, self_mul_star, ← coe_mul, re_coe]
  have e01 : (diag2 u v * mkH α β q * (diag2 u v)ᴴ) 0 1 = u * q * star v := by
    simp only [diag2, mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, head_cons, empty_val', cons_val_fin_one, head_fin_const, star_zero, zero_mul, mul_zero, add_zero,
      zero_add]
  rw [delta, e00, e11, e01, delta_mkH, map_mul, map_mul, normSq_star]
  ring

/-- **Gaussian elimination**: a matrix with `S₀₀ ≠ 0` is `lower · diag2 · upper`. -/
theorem factor_ne {S : M2} (ha : S 0 0 ≠ 0) :
    S = lower (S 1 0 * (S 0 0)⁻¹) * diag2 (S 0 0) (S 1 1 - S 1 0 * (S 0 0)⁻¹ * S 0 1) *
      upper ((S 0 0)⁻¹ * S 0 1) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [lower, diag2, upper, mul_apply, Fin.sum_univ_two, mul_assoc, ha]

theorem exists_scales_of_ne {S : M2} (ha : S 0 0 ≠ 0) : ∃ k, Scales S k := by
  rw [factor_ne ha]
  exact ⟨_, ((scales_lower _).mul (scales_diag2 _ _)).mul (scales_upper _)⟩

theorem scales_zero_col {S : M2} (ha : S 0 0 = 0) (hc : S 1 0 = 0) : Scales S 0 := by
  intro X hX
  rw [eq_mkH hX]
  set β := (X 1 1).re
  have e : ∀ i j, (S * mkH (X 0 0).re β (X 0 1) * Sᴴ) i j = S i 1 * β * star (S j 1) := by
    intro i j
    have hi : S i 0 = 0 := by fin_cases i <;> simpa
    have hj : S j 0 = 0 := by fin_cases j <;> simpa
    simp [mkH, mul_apply, Fin.sum_univ_two, hi, hj]
  rw [delta, e, e, e, zero_mul]
  have r : ∀ x : ℍ[ℝ], (x * β * star x).re = β * normSq x := fun x => by
    rw [← coe_commutes, mul_assoc, self_mul_star, ← coe_mul, re_coe]
  rw [r, r, map_mul, map_mul, normSq_star, normSq_coe]
  ring

theorem swap2_mul_swap2 : swap2 * swap2 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [swap2, mul_apply, Fin.sum_univ_two]

theorem exists_scales (S : M2) : ∃ k, Scales S k := by
  by_cases ha : S 0 0 = 0
  · by_cases hc : S 1 0 = 0
    · exact ⟨0, scales_zero_col ha hc⟩
    · have h' : (swap2 * S) 0 0 ≠ 0 := by simpa [swap2, mul_apply, Fin.sum_univ_two] using hc
      obtain ⟨k, hk⟩ := exists_scales_of_ne h'
      have h := scales_swap2.mul hk
      rw [← Matrix.mul_assoc, swap2_mul_swap2, Matrix.one_mul] at h
      exact ⟨_, h⟩
  · exact exists_scales_of_ne ha

/-- **`δ` is multiplicative**: `δ(S X S†) = δ(S S†) · δ X` for every Hermitian `X`. -/
theorem delta_cong (S X : M2) (hX : X.IsHermitian) : delta (S * X * Sᴴ) = delta (S * Sᴴ) * delta X := by
  obtain ⟨k, hk⟩ := exists_scales S
  have h1 := hk 1 isHermitian_one
  rw [Matrix.mul_one, delta_one, mul_one] at h1
  rw [hk X hX, h1]

theorem delta_mul_conj (S T : M2) : delta (S * T * (S * T)ᴴ) = delta (S * Sᴴ) * delta (T * Tᴴ) := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc S T, delta_cong _ _ (isHermitian_mul_conjTranspose_self T)]

theorem pair_cong (S X Y : M2) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    pair (S * X * Sᴴ) (S * Y * Sᴴ) = delta (S * Sᴴ) * pair X Y := by
  have h := delta_cong S (X + Y) (hX.add hY)
  rw [Matrix.mul_add, Matrix.add_mul, delta_add, delta_add, delta_cong S X hX, delta_cong S Y hY] at h
  linarith

/-! ## 3. Hyperbolic five-space -/

/-- A point `(z, t)` of `ℍ⁵`, `z ∈ ℍ`, `t > 0`. -/
@[ext]
structure Pt where
  z : ℍ[ℝ]
  t : ℝ
  pos : 0 < t

/-- The point as a Hermitian matrix of determinant `1`. -/
def herm (P : Pt) : M2 := mkH ((normSq P.z + P.t ^ 2) / P.t) P.t⁻¹ (P.t⁻¹ • P.z)

theorem herm_isHermitian (P : Pt) : (herm P).IsHermitian := mkH_isHermitian _ _ _

theorem delta_herm (P : Pt) : delta (herm P) = 1 := by
  have ht := P.pos.ne'
  rw [herm, delta_mkH, normSq_smul]
  field_simp
  ring

theorem nsq_pos {a : ℍ[ℝ]} (h : a ≠ 0) : 0 < normSq a :=
  lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.1 h))

/-- The `(1, 1)` entry of `S X S†` times `α` is a sum of squares. -/
theorem cong_11 (S : M2) (α β : ℝ) (q : ℍ[ℝ]) :
    α * ((S * mkH α β q * Sᴴ) 1 1).re =
      normSq (α • S 1 0 + S 1 1 * star q) + normSq (S 1 1) * (α * β - normSq q) := by
  simp only [mkH, mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    head_cons, empty_val', cons_val_fin_one, head_fin_const, normSq_def', re_add, imI_add, imJ_add, imK_add, re_mul,
    imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe, re_smul,
    imI_smul, imJ_smul, imK_smul, smul_eq_mul]
  ring

theorem cong_11_pos (S : M2) (P : Pt) (h : 0 < delta (S * Sᴴ)) : 0 < ((S * herm P * Sᴴ) 1 1).re := by
  have hα : 0 < (normSq P.z + P.t ^ 2) / P.t := div_pos (add_pos_of_nonneg_of_pos normSq_nonneg (pow_pos P.pos 2)) P.pos
  have key := cong_11 S ((normSq P.z + P.t ^ 2) / P.t) P.t⁻¹ (P.t⁻¹ • P.z)
  have hd : (normSq P.z + P.t ^ 2) / P.t * P.t⁻¹ - normSq (P.t⁻¹ • P.z) = 1 := by
    rw [← delta_mkH]; exact delta_herm P
  rw [hd, mul_one] at key
  have hrow : S 1 0 ≠ 0 ∨ S 1 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have : delta (S * Sᴴ) = 0 := by
      simp [delta, mul_apply, Fin.sum_univ_two, hc.1, hc.2]
    linarith
  have hpos : 0 < normSq (((normSq P.z + P.t ^ 2) / P.t) • S 1 0 + S 1 1 * star (P.t⁻¹ • P.z)) + normSq (S 1 1) := by
    rcases hrow with h0 | h1
    · by_cases h1 : S 1 1 = 0
      · rw [h1, zero_mul, add_zero, normSq_smul, map_zero, add_zero]
        exact mul_pos (pow_pos hα 2) (nsq_pos h0)
      · exact add_pos_of_nonneg_of_pos normSq_nonneg (nsq_pos h1)
    · exact add_pos_of_nonneg_of_pos normSq_nonneg (nsq_pos h1)
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos hα.le

/-- **The action**: for `δ(S S†) > 0`, `S · P` is the point of `Y = S · herm P · S†`, `z = Y₀₁/Y₁₁`, `t = √(δ Y)/Y₁₁`. -/
def act (S : M2) (P : Pt) : Pt :=
  if h : 0 < delta (S * Sᴴ) then
    { z := ((S * herm P * Sᴴ) 1 1).re⁻¹ • (S * herm P * Sᴴ) 0 1
      t := √(delta (S * herm P * Sᴴ)) / ((S * herm P * Sᴴ) 1 1).re
      pos := by
        refine div_pos (Real.sqrt_pos.2 ?_) (cong_11_pos S P h)
        rw [delta_cong _ _ (herm_isHermitian P), delta_herm, mul_one]
        exact h }
  else P

theorem mkH_smul (c α β : ℝ) (q : ℍ[ℝ]) : c • mkH α β q = mkH (c * α) (c * β) (c • q) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [mkH, smul_coe, Quaternion.star_smul]

/-- A Hermitian matrix of determinant `D > 0` with `Y₁₁ > 0`, read as a point, is `Y/√D`. -/
theorem herm_read (Y : M2) (hY : Y.IsHermitian) {D : ℝ} (hD : delta Y = D) (hDp : 0 < D) (hB : 0 < (Y 1 1).re)
    (pos : 0 < √D / (Y 1 1).re) : herm ⟨(Y 1 1).re⁻¹ • Y 0 1, √D / (Y 1 1).re, pos⟩ = (√D)⁻¹ • Y := by
  conv_rhs => rw [eq_mkH hY]
  rw [mkH_smul, herm]
  have hs : 0 < √D := Real.sqrt_pos.2 hDp
  have hs2 : √D ^ 2 = D := Real.sq_sqrt hDp.le
  have hN : normSq (Y 0 1) = (Y 0 0).re * (Y 1 1).re - √D ^ 2 := by rw [hs2, ← hD, delta]; ring
  have hBne := hB.ne'
  have hsne := hs.ne'
  congr 1
  · simp only
    rw [normSq_smul, hN]
    field_simp
    ring
  · simp only
    field_simp
  · simp only
    rw [smul_smul]
    congr 1
    field_simp

/-- **The image of a point**: `herm (S · P) = (√δ(S S†))⁻¹ • (S · herm P · S†)`. -/
theorem herm_act {S : M2} (h : 0 < delta (S * Sᴴ)) (P : Pt) :
    herm (act S P) = (√(delta (S * Sᴴ)))⁻¹ • (S * herm P * Sᴴ) := by
  have hY : (S * herm P * Sᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose S (herm_isHermitian P)
  have hD : delta (S * herm P * Sᴴ) = delta (S * Sᴴ) := by
    rw [delta_cong _ _ (herm_isHermitian P), delta_herm, mul_one]
  have hB := cong_11_pos S P h
  have hact : act S P = ⟨((S * herm P * Sᴴ) 1 1).re⁻¹ • (S * herm P * Sᴴ) 0 1,
      √(delta (S * Sᴴ)) / ((S * herm P * Sᴴ) 1 1).re, div_pos (Real.sqrt_pos.2 h) hB⟩ := by
    rw [act, dif_pos h]
    simp only [hD]
  rw [hact]
  exact herm_read _ hY hD h hB _

theorem herm_injective : Function.Injective herm := by
  intro P P' h
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [herm, mkH, of_apply, cons_val', cons_val_one, head_cons, cons_val_zero, empty_val', cons_val_fin_one,
    head_fin_const, coe_inj] at h11 h01
  have ht : P.t = P'.t := inv_injective h11
  rw [h11] at h01
  exact Pt.ext (smul_right_injective ℍ[ℝ] (inv_ne_zero P'.pos.ne') h01) ht

/-- **The action law**: `(S T) · P = S · (T · P)`. -/
theorem act_mul {S T : M2} (hS : 0 < delta (S * Sᴴ)) (hT : 0 < delta (T * Tᴴ)) (P : Pt) :
    act (S * T) P = act S (act T P) := by
  have hST : 0 < delta (S * T * (S * T)ᴴ) := by rw [delta_mul_conj]; positivity
  apply herm_injective
  rw [herm_act hST, herm_act hS, herm_act hT, delta_mul_conj, Real.sqrt_mul hS.le, mul_inv]
  have e : S * T * herm P * (S * T)ᴴ = S * (T * herm P * Tᴴ) * Sᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem act_one (P : Pt) : act 1 P = P := by
  apply herm_injective
  rw [herm_act (by simp [delta_one]), conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, delta_one,
    Real.sqrt_one, inv_one, one_smul]

theorem act_neg (S : M2) (P : Pt) : act (-S) P = act S P := by
  have e : ∀ X : M2, -S * X * (-S)ᴴ = S * X * Sᴴ := fun X => by simp [conjTranspose_neg]
  unfold act
  have e1 := e 1
  rw [Matrix.mul_one, Matrix.mul_one] at e1
  simp only [e, e1]

/-! ## 4. The hyperbolic distance -/

/-- `cosh` of the hyperbolic distance between two points, `pair (herm P) (herm P')`. -/
def coshDist (P P' : Pt) : ℝ := pair (herm P) (herm P')

/-- **The distance of `ℍ⁵`**: `cosh d = 1 + (|z − w|² + (t − s)²)/(2ts)`. -/
theorem coshDist_eq (P P' : Pt) :
    coshDist P P' = 1 + (normSq (P.z - P'.z) + (P.t - P'.t) ^ 2) / (2 * P.t * P'.t) := by
  have ht := P.pos.ne'
  have ht' := P'.pos.ne'
  have e1 : (P.t⁻¹ • P.z * star (P'.t⁻¹ • P'.z)).re = P.t⁻¹ * P'.t⁻¹ * (P.z * star P'.z).re := by
    rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, re_smul, smul_eq_mul]
  have e2 : normSq (P.z - P'.z) = normSq P.z + normSq P'.z - 2 * (P.z * star P'.z).re := by
    rw [sub_eq_add_neg, normSq_add, normSq_neg, star_neg, mul_neg, Quaternion.re_neg]
    ring
  simp only [coshDist, pair, herm, mkH, of_apply, cons_val', cons_val_zero, cons_val_one, head_cons, empty_val',
    cons_val_fin_one, head_fin_const, re_coe]
  rw [e1, e2]
  field_simp
  ring

/-- **The matrices with `δ(S S†) > 0` are isometries of `ℍ⁵`.** -/
theorem coshDist_act {S : M2} (hS : 0 < delta (S * Sᴴ)) (P P' : Pt) :
    coshDist (act S P) (act S P') = coshDist P P' := by
  rw [coshDist, herm_act hS, herm_act hS, pair_smul, pair_cong _ _ _ (herm_isHermitian P) (herm_isHermitian P'),
    inv_pow, Real.sq_sqrt hS.le, coshDist]
  field_simp

end RH.QuaternionRung
