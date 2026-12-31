import Vendor.Whole.Dec31.CurvatureGap.Basic

/-!
# The directions of `SU(N)`, and its curvature as a sum over them

* `pr W`, the part of a matrix in `su N`: half of `W − Wᴴ`, less its trace. `ip_pr`: an element of `su N` sees only that part.
* `xi a`, the parts of the matrix units `E_jk`, `i E_jk`: `2N²` directions of length at most one. **`frame_sum`**: `∑ ⟨Q, ξ_a⟩ ξ_a = pr Q`.
* **`curvature_sum`**: `∑ ‖[X, ξ_a]‖² = 2N ‖X‖²` for `X` in `su N`. A quarter of it is the Ricci curvature of `SU(N)` in the metric
  `Re Tr (X Yᴴ)`, `N/2`. (Remark: for a commuting group every term is zero.)
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem ip_zero_right (X : Mat N) : ip X 0 = 0 := by simp [ip]

theorem ip_neg_right (X Y : Mat N) : ip X (-Y) = -ip X Y := by
  rw [← neg_one_smul ℝ Y, ip_smul_right]; ring

theorem ip_sub_right (X Y Z : Mat N) : ip X (Y - Z) = ip X Y - ip X Z := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right]; ring

theorem ip_sum_right {ι : Type*} (s : Finset ι) (X : Mat N) (Y : ι → Mat N) : ip X (∑ a ∈ s, Y a) = ∑ a ∈ s, ip X (Y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_right, ih]

/-- Half of `W − Wᴴ`. -/
def sk : Mat N →ₗ[ℝ] Mat N where
  toFun W := (1 / 2 : ℝ) • (W - Wᴴ)
  map_add' V W := by rw [conjTranspose_add, ← smul_add]; congr 1; abel
  map_smul' c W := by
    rw [conjTranspose_smul, star_trivial, ← smul_sub, smul_comm]; rfl

theorem sk_apply (W : Mat N) : sk W = (1 / 2 : ℝ) • (W - Wᴴ) := rfl

/-- The part of a matrix in `su N`. -/
def pr : Mat N →ₗ[ℝ] Mat N where
  toFun W := sk W - ((sk W).trace * (N : ℂ)⁻¹) • (1 : Mat N)
  map_add' V W := by rw [map_add, trace_add, add_mul, add_smul]; abel
  map_smul' c W := by
    rw [map_smul, trace_smul, RingHom.id_apply, smul_sub, smul_mul_assoc, smul_assoc]

theorem pr_apply (W : Mat N) : pr W = sk W - ((sk W).trace * (N : ℂ)⁻¹) • (1 : Mat N) := rfl

theorem sk_star (W : Mat N) : (sk W)ᴴ = -sk W := by
  rw [sk_apply, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, star_trivial, ← smul_neg, neg_sub]

theorem pr_mem (hN : N ≠ 0) (W : Mat N) : pr W ∈ su N := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have ht : star (sk W).trace = -(sk W).trace := by rw [← trace_conjTranspose, sk_star, trace_neg]
  refine ⟨?_, ?_⟩
  · rw [pr_apply, conjTranspose_sub, sk_star, conjTranspose_smul, conjTranspose_one, star_mul', ht, star_inv₀]
    rw [show star (N : ℂ) = N from by simp, neg_mul, neg_smul]; abel
  · rw [pr_apply, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; ring

theorem ip_skew_star {X : Mat N} (hX : Xᴴ = -X) (W : Mat N) : ip X Wᴴ = -ip X W := by
  have h : (X * W).trace = -star (X * Wᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hX, mul_neg, trace_neg, neg_neg, trace_mul_comm]
  unfold ip
  rw [conjTranspose_conjTranspose, h, Complex.neg_re, Complex.star_def, Complex.conj_re]

theorem ip_scalar {X : Mat N} (hX : X.trace = 0) (c : ℂ) : ip X (c • (1 : Mat N)) = 0 := by
  unfold ip
  rw [conjTranspose_smul, conjTranspose_one, mul_smul_comm, mul_one, trace_smul, hX, smul_zero, Complex.zero_re]

/-- **An element of `su N` sees only the part in `su N`.** -/
theorem ip_pr {X : Mat N} (hX : X ∈ su N) (W : Mat N) : ip X (pr W) = ip X W := by
  rw [pr_apply, ip_sub_right, ip_scalar hX.2, sk_apply, ip_smul_right, ip_sub_right, ip_skew_star hX.1]; ring

theorem ip_pr_left (hN : N ≠ 0) (Q W : Mat N) : ip Q (pr W) = ip (pr Q) W := by
  rw [ip_comm, ← ip_pr (pr_mem hN W), ip_comm, ip_pr (pr_mem hN Q)]

theorem norm_pr_le (hN : N ≠ 0) (W : Mat N) : ‖pr W‖ ≤ ‖W‖ := by
  have h1 : ‖pr W‖ ^ 2 ≤ ‖pr W‖ * ‖W‖ := by
    rw [← ip_self, ip_pr (pr_mem hN W)]
    exact (le_abs_self _).trans (abs_ip_le _ _)
  rcases (norm_nonneg (pr W)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

theorem pr_of_mem (hN : N ≠ 0) {X : Mat N} (hX : X ∈ su N) : pr X = X := by
  have h : ‖pr X - X‖ ^ 2 = 0 := by
    have hm : pr X - X ∈ su N := (su N).sub_mem (pr_mem hN X) hX
    rw [← ip_self, ip_sub_right, ip_pr hm, sub_self]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))

/-! ## The directions -/

/-- The labels of the directions: a matrix entry, and real or imaginary. -/
abbrev Dir (N : ℕ) : Type := (Fin N × Fin N) × Bool

/-- The matrix units `E_jk` and `i E_jk`. -/
def unitE (a : Dir N) : Mat N := single a.1.1 a.1.2 (if a.2 then Complex.I else 1)

theorem ip_unitE (X : Mat N) (a : Dir N) : ip X (unitE a) = if a.2 then (X a.1.1 a.1.2).im else (X a.1.1 a.1.2).re := by
  obtain ⟨⟨j, k⟩, b⟩ := a
  have h : (X * (unitE ((j, k), b))ᴴ).trace = X j k * star (if b then Complex.I else 1) := by
    unfold unitE
    rw [conjTranspose_single, trace_mul_comm, trace_single_mul, smul_eq_mul, mul_comm]
  unfold ip
  rw [h]
  cases b <;> simp

theorem sum_unitE (X : Mat N) : ∑ a : Dir N, ip X (unitE a) • unitE a = X := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ip_unitE, if_true, Bool.false_eq_true, if_false]
  conv_rhs => rw [matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  unfold unitE
  simp only [if_true, Bool.false_eq_true, if_false, smul_single, ← single_add]
  congr 1
  apply Complex.ext <;> simp

theorem norm_unitE (a : Dir N) : ‖unitE a‖ = 1 := by
  have h : ‖unitE a‖ ^ 2 = 1 := by
    rw [← ip_self, ip_unitE]
    obtain ⟨⟨j, k⟩, b⟩ := a
    cases b <;> simp [unitE]
  nlinarith [norm_nonneg (unitE a)]

/-- **The directions of `SU(N)`.** -/
def xi (a : Dir N) : Mat N := pr (unitE a)

theorem xi_mem (hN : N ≠ 0) (a : Dir N) : xi a ∈ su N := pr_mem hN _

theorem norm_xi_le (hN : N ≠ 0) (a : Dir N) : ‖xi a‖ ≤ 1 := (norm_pr_le hN _).trans (norm_unitE a).le

/-- **The directions resolve `su N`.** -/
theorem frame_sum (hN : N ≠ 0) (Q : Mat N) : ∑ a : Dir N, ip Q (xi a) • xi a = pr Q := by
  unfold xi
  simp only [ip_pr_left hN Q]
  simp only [← map_smul]
  rw [← map_sum, sum_unitE, pr_of_mem hN (pr_mem hN Q)]

/-! ## The curvature -/

/-- The commutator. -/
def br (X Y : Mat N) : Mat N := X * Y - Y * X

theorem br_xi (X : Mat N) (a : Dir N) : br X (xi a) = br X (sk (unitE a)) := by
  unfold br xi
  rw [pr_apply, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]; abel

theorem parallelogram (P Q : Mat N) : ‖P - Q‖ ^ 2 + ‖P + Q‖ ^ 2 = 2 * ‖P‖ ^ 2 + 2 * ‖Q‖ ^ 2 := by
  have h1 := norm_add_sq P Q
  have h2 := norm_add_sq P (-Q)
  rw [ip_neg_right, norm_neg, ← sub_eq_add_neg] at h2
  linarith

theorem norm_I_smul (P : Mat N) : ‖Complex.I • P‖ = ‖P‖ := by rw [norm_smul, Complex.norm_I, one_mul]

/-- The two directions of one entry together. -/
theorem br_pair (X : Mat N) (j k : Fin N) :
    ‖br X (xi ((j, k), true))‖ ^ 2 + ‖br X (xi ((j, k), false))‖ ^ 2 =
      1 / 2 * (‖br X (single j k 1)‖ ^ 2 + ‖br X (single k j 1)‖ ^ 2) := by
  have hc : ∀ (c : ℝ) (Y : Mat N), br X (c • Y) = c • br X Y := fun c Y => by
    unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have hI : ∀ Y : Mat N, br X (Complex.I • Y) = Complex.I • br X Y := fun Y => by
    unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have hs : ∀ Y Z : Mat N, br X (Y - Z) = br X Y - br X Z := fun Y Z => by unfold br; rw [mul_sub, sub_mul]; abel
  have ha : ∀ Y Z : Mat N, br X (Y + Z) = br X Y + br X Z := fun Y Z => by unfold br; rw [mul_add, add_mul]; abel
  have e1 : sk (unitE ((j, k), false) : Mat N) = (1 / 2 : ℝ) • (single j k 1 - single k j 1) := by
    rw [sk_apply]; simp [unitE, conjTranspose_single]
  have e2 : sk (unitE ((j, k), true) : Mat N) = (1 / 2 : ℝ) • (Complex.I • (single j k 1 + single k j 1)) := by
    rw [sk_apply]
    congr 1
    simp only [unitE, if_true, conjTranspose_single, smul_add, smul_single, smul_eq_mul, mul_one]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, single_apply]
    split_ifs <;> simp
  rw [br_xi, br_xi, e1, e2, hc, hc, hI, hs, ha, norm_smul, norm_smul (1 / 2 : ℝ), norm_I_smul, mul_pow, mul_pow, ← mul_add,
    add_comm (‖br X (single j k 1) + _‖ ^ 2), parallelogram]
  norm_num; ring

theorem norm_sq_eq (X : Mat N) : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem br_single (X : Mat N) (j k : Fin N) :
    ‖br X (single j k 1)‖ ^ 2 = ∑ i, ‖X i j‖ ^ 2 + ∑ i, ‖X k i‖ ^ 2 - 2 * (X j j * star (X k k)).re := by
  have h := norm_add_sq (X * single j k 1) (-(single j k 1 * X))
  rw [← sub_eq_add_neg, norm_neg, ip_neg_right] at h
  have h1 : ‖X * single j k (1 : ℂ)‖ ^ 2 = ∑ i, ‖X i j‖ ^ 2 := by
    rw [norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [mul_single_apply_of_ne, hb]
    · simp
  have h2 : ‖single j k (1 : ℂ) * X‖ ^ 2 = ∑ i, ‖X k i‖ ^ 2 := by
    rw [norm_sq_eq, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [single_mul_apply_of_ne, hb]
    · simp
  have h3 : ip (X * single j k (1 : ℂ)) (single j k 1 * X) = (X j j * star (X k k)).re := by
    unfold ip
    congr 1
    rw [conjTranspose_mul, conjTranspose_single, star_one, ← mul_assoc, trace_mul_comm, trace_single_mul, one_smul, mul_assoc,
      mul_apply, Finset.sum_eq_single j]
    · rw [single_mul_apply_same, one_mul, conjTranspose_apply]
    · intro b _ hb; rw [single_mul_apply_of_ne _ _ _ _ _ hb, mul_zero]
    · simp
  unfold br
  rw [h, h1, h2, h3]; ring

/-- **The curvature of `SU(N)`**: `∑ ‖[X, ξ_a]‖² = 2N ‖X‖²`. -/
theorem curvature_sum {X : Mat N} (hX : X.trace = 0) : ∑ a : Dir N, ‖br X (xi a)‖ ^ 2 = 2 * N * ‖X‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_congr rfl fun p _ => br_pair X p.1 p.2, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hS : ∑ p : Fin N × Fin N, ‖br X (single p.1 p.2 1)‖ ^ 2 = 2 * N * ‖X‖ ^ 2 := by
    simp only [br_single]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have a1 : ∑ x : Fin N, ∑ _y : Fin N, ∑ i, ‖X i x‖ ^ 2 = N * ‖X‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm, ← norm_sq_eq]
    have a2 : ∑ _x : Fin N, ∑ y : Fin N, ∑ i, ‖X y i‖ ^ 2 = N * ‖X‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq]
    have a3 : ∑ x : Fin N, ∑ y : Fin N, 2 * (X x x * star (X y y)).re = 0 := by
      have h0 : ∑ x : Fin N, X x x = 0 := hX
      have h1 : ∑ x : Fin N, ∑ y : Fin N, X x x * star (X y y) = 0 := by
        rw [← Finset.sum_mul_sum, h0, zero_mul]
      have h2 := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.zero_re] at h2
      simp only [← Finset.mul_sum]
      rw [h2, mul_zero]
    simp only at a1 a2 a3 ⊢
    rw [a1, a2, a3]; ring
  have hS' : ∑ p : Fin N × Fin N, ‖br X (single p.2 p.1 1)‖ ^ 2 = 2 * N * ‖X‖ ^ 2 := by
    rw [← hS]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => rfl
  rw [hS, hS']; ring

end RH.CurvatureGap

end
