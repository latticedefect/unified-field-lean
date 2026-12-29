import Vendor.Whole.Dec18.TurokCmHartnollMp.LefschetzTau

/-!
# The weight `−w` action of `2 × 2` matrices on polynomials of degree `≤ w`

`V_w` is the space of polynomials of degree `≤ w` (`Polynomial.degreeLT ℂ (w + 1)`), the dehomogenized binary forms of
degree `w`. A matrix `M = (a b; c d)` acts on the right by `P|M = (cX + d)^w P((aX + b)/(cX + d))` (`actL`), i.e.
`P(X, Y) ↦ P(aX + bY, cX + dY)` on forms. Proved here:

* `eval_actL`: the evaluation formula at every `z` with `cz + d ≠ 0`;
* `actL_mul`: `P|(MN) = (P|M)|N` for invertible `M`, `N` (two polynomials of degree `≤ w` agreeing off two points);
* `trace_actLT`: **the trace of `M` on `V_w` is `h_w(tr M, det M)`** (`RH.LefschetzTau.symTrace`), by putting `M` in
  upper triangular form over `ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial Matrix

/-- The weight `−w` action `P ↦ Σ_{j ≤ w} p_j (aX + b)^j (cX + d)^{w − j}`. -/
def actL (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ j ∈ Finset.range (w + 1),
    C (P.coeff j) * (C (M 0 0) * X + C (M 0 1)) ^ j * (C (M 1 0) * X + C (M 1 1)) ^ (w - j)
  map_add' P Q := by
    simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' r P := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem actL_apply (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (P : ℂ[X]) :
    actL w M P = ∑ j ∈ Finset.range (w + 1),
      C (P.coeff j) * (C (M 0 0) * X + C (M 0 1)) ^ j * (C (M 1 0) * X + C (M 1 1)) ^ (w - j) := rfl

theorem natDegree_linear_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem natDegree_actL_le (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (P : ℂ[X]) : (actL w M P).natDegree ≤ w := by
  rw [actL_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (natDegree_mul_le).trans ?_
  have h1 : (C (P.coeff j) * (C (M 0 0) * X + C (M 0 1)) ^ j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by
      have := natDegree_linear_le (M 0 0) (M 0 1); nlinarith))
  have h2 : ((C (M 1 0) * X + C (M 1 1)) ^ (w - j)).natDegree ≤ w - j :=
    (natDegree_pow_le).trans (by have := natDegree_linear_le (M 1 0) (M 1 1); nlinarith)
  omega

/-- **The evaluation formula**: `(P|M)(z) = (cz + d)^w P((az + b)/(cz + d))` for `deg P ≤ w`, `cz + d ≠ 0`. -/
theorem eval_actL (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) {P : ℂ[X]} (hP : P.natDegree ≤ w) {z : ℂ}
    (hz : M 1 0 * z + M 1 1 ≠ 0) :
    (actL w M P).eval z = (M 1 0 * z + M 1 1) ^ w * P.eval ((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)) := by
  rw [actL_apply, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  have hw : (M 1 0 * z + M 1 1) ^ w = (M 1 0 * z + M 1 1) ^ j * (M 1 0 * z + M 1 1) ^ (w - j) := by
    rw [← pow_add]; congr 1; omega
  rw [hw, div_pow]
  have hz' : (M 1 0 * z + M 1 1) ^ j ≠ 0 := pow_ne_zero _ hz
  calc P.coeff j * (M 0 0 * z + M 0 1) ^ j * (M 1 0 * z + M 1 1) ^ (w - j)
      = P.coeff j * (M 0 0 * z + M 0 1) ^ j * (M 1 0 * z + M 1 1) ^ (w - j) *
          ((M 1 0 * z + M 1 1) ^ j / (M 1 0 * z + M 1 1) ^ j) := by rw [div_self hz', mul_one]
    _ = _ := by ring

theorem finite_lin_zero {c d : ℂ} (h : c ≠ 0 ∨ d ≠ 0) : {z : ℂ | c * z + d = 0}.Finite := by
  refine Set.Subsingleton.finite fun z1 h1 z2 h2 => ?_
  simp only [Set.mem_setOf_eq] at h1 h2
  have hc : c ≠ 0 := by
    rintro rfl
    rcases h with h | h
    · exact h rfl
    · exact h (by simpa using h1)
  exact mul_left_cancel₀ hc (by linear_combination h1 - h2)

theorem row_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [det_fin_two, hc.1, hc.2]; ring

theorem mob_den (m10 m11 n00 n01 n10 n11 z : ℂ) (hu : n10 * z + n11 ≠ 0) :
    m10 * ((n00 * z + n01) / (n10 * z + n11)) + m11 =
      ((m10 * n00 + m11 * n10) * z + (m10 * n01 + m11 * n11)) / (n10 * z + n11) := by
  rw [mul_div_assoc', div_add' _ _ _ hu]; congr 1; ring

theorem mob_num (m00 m01 m10 m11 n00 n01 n10 n11 z : ℂ) (hu : n10 * z + n11 ≠ 0)
    (hv : (m10 * n00 + m11 * n10) * z + (m10 * n01 + m11 * n11) ≠ 0) :
    (m00 * ((n00 * z + n01) / (n10 * z + n11)) + m01) /
      (((m10 * n00 + m11 * n10) * z + (m10 * n01 + m11 * n11)) / (n10 * z + n11)) =
      ((m00 * n00 + m01 * n10) * z + (m00 * n01 + m01 * n11)) /
        ((m10 * n00 + m11 * n10) * z + (m10 * n01 + m11 * n11)) := by
  rw [mul_div_assoc', div_add' _ _ _ hu, div_div_div_cancel_right₀ hu]; congr 1; ring

theorem mob_pow (u v e : ℂ) (w : ℕ) (hu : u ≠ 0) : u ^ w * ((v / u) ^ w * e) = v ^ w * e := by
  rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hu)]

/-- **The action law**: `P|(MN) = (P|M)|N` for invertible `M`, `N`, on polynomials of degree `≤ w`. -/
theorem actL_mul (w : ℕ) {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) {P : ℂ[X]}
    (hP : P.natDegree ≤ w) : actL w (M * N) P = actL w N (actL w M P) := by
  have hMN : (M * N).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hN
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin := (finite_lin_zero (row_ne_zero hN)).union (finite_lin_zero (row_ne_zero hMN))
  refine Set.Infinite.mono (s := ({z : ℂ | N 1 0 * z + N 1 1 = 0} ∪ {z : ℂ | (M * N) 1 0 * z + (M * N) 1 1 = 0})ᶜ)
    (fun z hz => ?_) hfin.infinite_compl
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or] at hz
  obtain ⟨hu, hv⟩ := hz
  simp only [Set.mem_setOf_eq]
  have e10 : (M * N) 1 0 = M 1 0 * N 0 0 + M 1 1 * N 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (M * N) 1 1 = M 1 0 * N 0 1 + M 1 1 * N 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e00 : (M * N) 0 0 = M 0 0 * N 0 0 + M 0 1 * N 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (M * N) 0 1 = M 0 0 * N 0 1 + M 0 1 * N 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hw := mob_den (M 1 0) (M 1 1) (N 0 0) (N 0 1) (N 1 0) (N 1 1) z hu
  have hv' := hv
  rw [e10, e11] at hv'
  have hw0 : M 1 0 * ((N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1)) + M 1 1 ≠ 0 := by
    rw [hw]; exact div_ne_zero hv' hu
  rw [eval_actL w (M * N) hP hv, eval_actL w N (natDegree_actL_le w M P) hu, eval_actL w M hP hw0, hw,
    mob_num (M 0 0) (M 0 1) (M 1 0) (M 1 1) (N 0 0) (N 0 1) (N 1 0) (N 1 1) z hu hv', mob_pow _ _ _ _ hu,
    e10, e11, e00, e01]

/-! ## `V_w` and the trace -/

theorem actL_mem (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (P : ℂ[X]) : actL w M P ∈ degreeLT ℂ (w + 1) := by
  rw [mem_degreeLT]
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (natDegree_actL_le w M P))

theorem natDegree_le_of_mem {w : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) : P.natDegree ≤ w := by
  rw [mem_degreeLT] at hP
  by_cases h0 : P = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hP; exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hP)

/-- The action on `V_w = degreeLT ℂ (w + 1)`. -/
def actLT (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1) :=
  (actL w M).restrict fun P _ => actL_mem w M P

@[simp] theorem actLT_coe (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (P : degreeLT ℂ (w + 1)) :
    ((actLT w M P : degreeLT ℂ (w + 1)) : ℂ[X]) = actL w M P := rfl

theorem actL_one (w : ℕ) {P : ℂ[X]} (hP : P.natDegree ≤ w) : actL w 1 P = P := by
  rw [actL_apply]
  conv_rhs => rw [as_sum_range' P (w + 1) (Nat.lt_succ_of_le hP)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [← C_mul_X_pow_eq_monomial]

theorem actLT_mul (w : ℕ) {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    actLT w (M * N) = actLT w N ∘ₗ actLT w M := by
  ext P : 1
  apply Subtype.ext
  simp only [actLT_coe, LinearMap.comp_apply]
  exact actL_mul w hM hN (natDegree_le_of_mem P.2)

theorem actLT_one (w : ℕ) : actLT w 1 = LinearMap.id := by
  ext P : 1
  apply Subtype.ext
  simp only [actLT_coe, LinearMap.id_apply]
  exact actL_one w (natDegree_le_of_mem P.2)

/-- The monomial basis of `V_w`. -/
def monoBasis (n : ℕ) : Module.Basis (Fin n) ℂ (degreeLT ℂ n) :=
  (Pi.basisFun ℂ (Fin n)).map (degreeLTEquiv ℂ n).symm

theorem monoBasis_coe (n : ℕ) (i : Fin n) : ((monoBasis n i : degreeLT ℂ n) : ℂ[X]) = X ^ (i : ℕ) := by
  simp only [monoBasis, Module.Basis.map_apply, Pi.basisFun_apply, degreeLTEquiv, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp [← C_mul_X_pow_eq_monomial]

theorem monoBasis_repr (n : ℕ) (P : degreeLT ℂ n) (i : Fin n) : (monoBasis n).repr P i = (P : ℂ[X]).coeff i := by
  simp [monoBasis, degreeLTEquiv]

/-- The trace on `V_w` is the sum of the diagonal coefficients in the monomial basis. -/
theorem trace_degreeLT (n : ℕ) (f : degreeLT ℂ n →ₗ[ℂ] degreeLT ℂ n) :
    LinearMap.trace ℂ _ f = ∑ i : Fin n, ((f (monoBasis n i) : degreeLT ℂ n) : ℂ[X]).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (monoBasis n) f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, monoBasis_repr]

theorem actL_X_pow (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) {i : ℕ} (hi : i ≤ w) :
    actL w M (X ^ i) = (C (M 0 0) * X + C (M 0 1)) ^ i * (C (M 1 0) * X + C (M 1 1)) ^ (w - i) := by
  rw [actL_apply, Finset.sum_eq_single i (fun j _ hj => by simp [coeff_X_pow, hj])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h)]
  simp

theorem trace_actLT_eq (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ _ (actLT w M) = ∑ i ∈ Finset.range (w + 1),
      ((C (M 0 0) * X + C (M 0 1)) ^ i * (C (M 1 0) * X + C (M 1 1)) ^ (w - i)).coeff i := by
  rw [trace_degreeLT, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [actLT_coe, monoBasis_coe, actL_X_pow w M (Nat.lt_succ_iff.1 i.2)]

/-- For an upper triangular `M = (λ x; 0 μ)` the trace on `V_w` is `Σ λ^i μ^{w − i}`. -/
theorem trace_actLT_triangular (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (hc : M 1 0 = 0) :
    LinearMap.trace ℂ _ (actLT w M) = ∑ i ∈ Finset.range (w + 1), M 0 0 ^ i * M 1 1 ^ (w - i) := by
  rw [trace_actLT_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, C_0, zero_mul, zero_add, ← C_pow, coeff_mul_C]
  have h1 : (C (M 0 0) * X + C (M 0 1)).natDegree ≤ 1 := natDegree_linear_le _ _
  have := coeff_pow_of_natDegree_le (m := i) h1
  rw [mul_one] at this
  rw [this]
  simp

/-! ## The trace is `h_w(tr M, det M)` -/

theorem geomSum_succ (l m : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 2), l ^ i * m ^ (k + 1 - i) = l ^ (k + 1) + m * ∑ i ∈ Finset.range (k + 1), l ^ i * m ^ (k - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

/-- **`h_w` is the complete homogeneous sum**: `h_w(λ + μ, λμ) = Σ_{i ≤ w} λ^i μ^{w − i}`. -/
theorem symTrace_cast (t n : ℤ) (l m : ℂ) (h1 : l + m = t) (h2 : l * m = n) :
    ∀ w : ℕ, (RH.LefschetzTau.symTrace w t n : ℂ) = ∑ i ∈ Finset.range (w + 1), l ^ i * m ^ (w - i)
  | 0 => by simp [RH.LefschetzTau.symTrace]
  | 1 => by simp [RH.LefschetzTau.symTrace, Finset.sum_range_succ]; linear_combination -h1
  | k + 2 => by
    rw [RH.LefschetzTau.symTrace, Int.cast_sub, Int.cast_mul, Int.cast_mul, symTrace_cast t n l m h1 h2 (k + 1),
      symTrace_cast t n l m h1 h2 k, ← h1, ← h2, geomSum_succ l m (k + 1), geomSum_succ l m k]
    ring

/-- **The trace of `M` on `V_w` is `h_w(tr M, det M)`**, for every invertible complex `M`. -/
theorem trace_actLT (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) (t n : ℤ)
    (ht : M 0 0 + M 1 1 = t) (hn : M.det = n) :
    LinearMap.trace ℂ _ (actLT w M) = (RH.LefschetzTau.symTrace w t n : ℂ) := by
  by_cases hc : M 1 0 = 0
  · rw [trace_actLT_triangular w M hc, symTrace_cast t n (M 0 0) (M 1 1) ht (by rw [← hn, det_fin_two, hc]; ring)]
  · -- an eigenvalue `l`, and `M g = g T` with `T = (l 1; 0 t − l)`
    obtain ⟨l, hl⟩ : ∃ l : ℂ, 1 * (l * l) + (-(t : ℂ)) * l + n = 0 := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-(t : ℂ)) n)
      exact exists_quadratic_eq_zero one_ne_zero ⟨s, hs⟩
    set g : Matrix (Fin 2) (Fin 2) ℂ := !![l - M 1 1, 1; M 1 0, 0] with hg
    set T : Matrix (Fin 2) (Fin 2) ℂ := !![l, 1; 0, t - l] with hT
    have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := det_fin_two M
    have hgd : g.det ≠ 0 := by rw [hg, det_fin_two_of]; simpa using hc
    have hTd : T.det ≠ 0 := by
      rw [hT, det_fin_two_of]
      have : l * (t - l) = n := by linear_combination -hl
      rw [mul_zero, sub_zero, this, ← hn]; exact hM
    have hMg : M * g = g * T := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hg, hT, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination -hl + l * ht + hdet - hn | linear_combination ht | ring
    have hginv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hgd)
    have hinvg : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hgd)
    have hgid : g⁻¹.det ≠ 0 := by
      have := congrArg Matrix.det hinvg
      rw [det_mul, det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have h1 : actLT w g ∘ₗ actLT w g⁻¹ = LinearMap.id := by rw [← actLT_mul w hgid hgd, hinvg, actLT_one]
    have h2 : actLT w g ∘ₗ actLT w M = actLT w T ∘ₗ actLT w g := by
      rw [← actLT_mul w hM hgd, ← actLT_mul w hgd hTd, hMg]
    have h3 : actLT w g⁻¹ ∘ₗ actLT w g = LinearMap.id := by rw [← actLT_mul w hgd hgid, hginv, actLT_one]
    calc LinearMap.trace ℂ _ (actLT w M)
        = LinearMap.trace ℂ _ ((actLT w g⁻¹ ∘ₗ actLT w g) ∘ₗ actLT w M) := by rw [h3, LinearMap.id_comp]
      _ = LinearMap.trace ℂ _ (actLT w g⁻¹ ∘ₗ (actLT w T ∘ₗ actLT w g)) := by rw [LinearMap.comp_assoc, h2]
      _ = LinearMap.trace ℂ _ ((actLT w T ∘ₗ actLT w g) ∘ₗ actLT w g⁻¹) := LinearMap.trace_comp_comm' _ _
      _ = LinearMap.trace ℂ _ (actLT w T) := by rw [LinearMap.comp_assoc, h1, LinearMap.comp_id]
      _ = _ := by
        rw [trace_actLT_triangular w T (by simp [hT])]
        rw [symTrace_cast t n l (t - l) (by ring) (by linear_combination -hl)]
        simp [hT]

end RH.EichlerSelberg
