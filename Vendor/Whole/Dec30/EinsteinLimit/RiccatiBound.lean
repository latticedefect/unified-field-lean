import Vendor.Whole.Dec30.EinsteinLimit.Riccati

/-!
# The width of a Gaussian packet is bounded by the growth of the linear flow

`exists_riccati` (`Riccati.lean`) gives a solution `M` of `M' = −(W + Kᵀ M + M K + M D M)` on all of `[σ, τ]` with some lower bound for `Im M`. Here both bounds are explicit:

* **`exists_riccati_bound`**: if every real solution `(u, π)` of the linear Hamiltonian system `u' = K u + D π`, `π' = −(W u + Kᵀ π)` satisfies
  `|u(t)|² + |π(t)|² ≤ R (|u(σ)|² + |π(σ)|²)` on `[σ, τ]`, then the same `M` satisfies `|M_ij| ≤ 2 d R` and `Im M ≥ 1/(2 d R)`, with `d` the number of coordinates.
* `sum_sq_inv_le`: the column `j` of `A⁻¹` is no longer than the row `j` of `P`, for every pair with the two Wronskian identities of `Riccati.lean`.

The proof. `M = P A⁻¹` with `A(σ) = 1`, `P(σ) = i`. The real and the imaginary part of each column of `(A, P)` are real solutions that start at a unit vector, so
`∑ |A_ij|² + ∑ |P_ij|² ≤ 2 d R`; the lower bound is then `im_ge_of_wronskian`. For the upper bound, `Aᴴ P − Pᴴ A = 2i` gives `2i A⁻¹ = Aᴴ M − Pᴴ`. The matrix `Im M = (A⁻¹)ᴴ A⁻¹` is
symmetric, so its inverse `A Aᴴ` is, and the columns of `Aᴴ M` have the same lengths as those of `Aᵀ M = Pᵀ`. So the column `j` of `A⁻¹` is at most as long as the row `j` of `P`,
and `|M_ij| ≤ |row i of P| · |column j of A⁻¹| ≤ ∑ |P_ij|² ≤ 2 d R`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Matrix

/-! ## 1. The bound at one time -/

section algebra

variable {J : Type*} [Fintype J]

/-- The squared length of a column is a diagonal entry of `Xᴴ X`. -/
theorem sum_sq_col (X : Matrix J J ℂ) (j : J) : ((∑ k, ‖X k j‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X) j j := by
  rw [Matrix.mul_apply]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']

variable [DecidableEq J] {A P : Matrix J J ℂ}

/-- **The column `j` of `A⁻¹` is no longer than the row `j` of `P`.** -/
theorem sum_sq_inv_le (hu : IsUnit A) (h : Aᵀ * P - Pᵀ * A = 0) (h' : Aᴴ * P - Pᴴ * A = (2 * Complex.I) • 1) (j : J) :
    ∑ k, ‖A⁻¹ k j‖ ^ 2 ≤ ∑ k, ‖P j k‖ ^ 2 := by
  have e : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e0 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e' : Aᴴ * (A⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, e0, conjTranspose_one]
  have hs := isSymm_of_wronskian hu h
  have him := im_of_wronskian hu h h'
  obtain ⟨M, hM⟩ : ∃ M, M = P * A⁻¹ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (A⁻¹)ᴴ * A⁻¹ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = A * Aᴴ := ⟨_, rfl⟩
  rw [← hM] at hs
  rw [← hM, ← hN] at him
  -- the inverse of the symmetric `Im M` is symmetric
  have hNs : Nᵀ = N := by
    ext a b
    rw [transpose_apply, ← him, ← him, hs.apply]
  have hNG : G * N = 1 := by
    rw [hG, hN, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, e', Matrix.one_mul, e]
  have hGs : Gᵀ = G := by
    have h1 : N * G = 1 := mul_eq_one_comm.1 hNG
    calc Gᵀ = Gᵀ * (N * G) := by rw [h1, Matrix.mul_one]
      _ = (N * G)ᵀ * G := by rw [transpose_mul, hNs, Matrix.mul_assoc]
      _ = G := by rw [h1, transpose_one, Matrix.one_mul]
  -- so the columns of `Aᴴ M` and of `Aᵀ M = Pᵀ` have the same lengths
  have h1 : Aᵀ * M = Pᵀ := by
    rw [← hs, ← transpose_mul, hM, Matrix.mul_assoc, e0, Matrix.mul_one]
  have h2 : (Aᴴ * M)ᴴ * (Aᴴ * M) = (Pᵀ)ᴴ * Pᵀ := by
    have h3 : (Aᵀ)ᴴ * Aᵀ = G := by rw [← hGs, hG, transpose_mul]; rfl
    calc (Aᴴ * M)ᴴ * (Aᴴ * M) = Mᴴ * (A * Aᴴ) * M := by rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = Mᴴ * ((Aᵀ)ᴴ * Aᵀ) * M := by rw [h3, hG]
      _ = (Pᵀ)ᴴ * Pᵀ := by rw [← h1, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h4 : ∑ k, ‖(Aᴴ * M) k j‖ ^ 2 = ∑ k, ‖P j k‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [sum_sq_col, h2, ← sum_sq_col]
    rfl
  -- `2i A⁻¹ = Aᴴ M − Pᴴ`
  have h5 : (2 * Complex.I) • A⁻¹ = Aᴴ * M - Pᴴ := by
    rw [hM, ← Matrix.mul_assoc, sub_eq_iff_eq_add.1 h', Matrix.add_mul, Matrix.mul_assoc Pᴴ, e, Matrix.mul_one, add_sub_cancel_right, Matrix.smul_mul, Matrix.one_mul]
  have h6 : ∀ k, 4 * ‖A⁻¹ k j‖ ^ 2 ≤ 2 * ‖(Aᴴ * M) k j‖ ^ 2 + 2 * ‖P j k‖ ^ 2 := fun k => by
    have h7 := congrFun (congrFun h5 k) j
    rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul] at h7
    have h8 : 2 * ‖A⁻¹ k j‖ ≤ ‖(Aᴴ * M) k j‖ + ‖P j k‖ := by
      calc 2 * ‖A⁻¹ k j‖ = ‖2 * Complex.I * A⁻¹ k j‖ := by simp
        _ ≤ _ := by rw [h7]; exact (norm_sub_le _ _).trans_eq (by rw [norm_star])
    nlinarith [norm_nonneg (A⁻¹ k j), norm_nonneg ((Aᴴ * M) k j), norm_nonneg (P j k), sq_nonneg (‖(Aᴴ * M) k j‖ - ‖P j k‖)]
  have h9 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h6 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h4] at h9
  linarith

/-- The entries of `P A⁻¹` are bounded by the sum of the squares of the entries of `P`. -/
theorem norm_apply_le_of_wronskian (hu : IsUnit A) (h : Aᵀ * P - Pᵀ * A = 0) (h' : Aᴴ * P - Pᴴ * A = (2 * Complex.I) • 1) (i j : J) :
    ‖(P * A⁻¹) i j‖ ≤ ∑ a, ∑ k, ‖P a k‖ ^ 2 := by
  have h0 : ∀ a, ∑ k, ‖P a k‖ ^ 2 ≤ ∑ a, ∑ k, ‖P a k‖ ^ 2 := fun a =>
    Finset.single_le_sum (f := fun a => ∑ k, ‖P a k‖ ^ 2) (fun b _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ a)
  have hS : 0 ≤ ∑ a, ∑ k, ‖P a k‖ ^ 2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1 : ‖(P * A⁻¹) i j‖ ≤ ∑ k, ‖P i k‖ * ‖A⁻¹ k j‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
  refine h1.trans (abs_le_of_sq_le_sq' ?_ hS).2
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [sq (∑ a, ∑ k, ‖P a k‖ ^ 2)]
  exact mul_le_mul (h0 i) ((sum_sq_inv_le hu h h' j).trans (h0 j)) (Finset.sum_nonneg fun k _ => sq_nonneg _) hS

end algebra

/-! ## 2. The real solutions inside the complex one -/

section real

variable {J : Type*} [Fintype J] (X : Matrix J J ℝ) (Y : Matrix J J ℂ) (i k : J)

theorem re_map_mul : ((X.map (algebraMap ℝ ℂ) * Y) i k).re = (X *ᵥ fun j => (Y j k).re) i := by
  rw [Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem im_map_mul : ((X.map (algebraMap ℝ ℂ) * Y) i k).im = (X *ᵥ fun j => (Y j k).im) i := by
  rw [Matrix.mul_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

end real

/-! ## 3. The Riccati equation with its bounds -/

open Matrix in
/-- **The solution of the matrix Riccati equation of a Gaussian packet, bounded by the growth `R` of the linear flow**: `|M_ij| ≤ 2 d R` and `Im M ≥ 1/(2 d R)`. -/
theorem exists_riccati_bound {J : Type*} [Fintype J] [DecidableEq J] {σ τ R : ℝ} (hστ : σ ≤ τ) (hR : 1 ≤ R) {D K W : ℝ → Matrix J J ℝ}
    (hDc : ContinuousOn D (Set.Icc σ τ)) (hKc : ContinuousOn K (Set.Icc σ τ)) (hWc : ContinuousOn W (Set.Icc σ τ))
    (hD : ∀ t ∈ Set.Icc σ τ, (D t).IsSymm) (hW : ∀ t ∈ Set.Icc σ τ, (W t).IsSymm)
    (hflow : ∀ u π : ℝ → J → ℝ,
      (∀ t ∈ Set.Icc σ τ, ∀ i, HasDerivWithinAt (fun s => u s i) ((K t *ᵥ u t) i + (D t *ᵥ π t) i) (Set.Icc σ τ) t) →
      (∀ t ∈ Set.Icc σ τ, ∀ i, HasDerivWithinAt (fun s => π s i) (-((W t *ᵥ u t) i + ((K t)ᵀ *ᵥ π t) i)) (Set.Icc σ τ) t) →
      ∀ t ∈ Set.Icc σ τ, ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ R * ∑ i, (u σ i ^ 2 + π σ i ^ 2)) :
    ∃ M : ℝ → Matrix J J ℂ,
      (∀ t ∈ Set.Icc σ τ, ∀ i j, HasDerivWithinAt (fun s => M s i j)
        (-(((W t).map (algebraMap ℝ ℂ) + ((K t).map (algebraMap ℝ ℂ))ᵀ * M t + M t * (K t).map (algebraMap ℝ ℂ) +
          M t * (D t).map (algebraMap ℝ ℂ) * M t) i j)) (Set.Icc σ τ) t) ∧
      (∀ t ∈ Set.Icc σ τ, (M t).IsSymm) ∧
      (∀ t ∈ Set.Icc σ τ, ∀ i j, ‖M t i j‖ ≤ 2 * Fintype.card J * R) ∧
      ∀ t ∈ Set.Icc σ τ, ∀ v : J → ℝ, ∑ j, v j ^ 2 ≤ (2 * Fintype.card J * R) * ∑ i, ∑ j, v i * (M t i j).im * v j := by
  have hc : ∀ {X : ℝ → Matrix J J ℝ}, ContinuousOn X (Icc σ τ) → ContinuousOn (fun t => (X t).map (algebraMap ℝ ℂ)) (Icc σ τ) := fun h =>
    (continuous_id.matrix_map Complex.continuous_ofReal).comp_continuousOn h
  have hr : ∀ X : Matrix J J ℝ, (X.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = X.map (algebraMap ℝ ℂ) := fun X => by
    ext i j
    exact Complex.conj_ofReal _
  obtain ⟨A, P, hA0, hP0, hAP⟩ := exists_hamilton_pair hστ (hc hDc) (hc hKc) (hc hWc) 1 (Complex.I • 1)
  have hAP' := hAP.conj (fun t => hr (D t)) (fun t => hr (K t)) (fun t => hr (W t))
  have hDs : ∀ t ∈ Icc σ τ, ((D t).map (algebraMap ℝ ℂ))ᵀ = (D t).map (algebraMap ℝ ℂ) := fun t ht => by rw [← transpose_map, hD t ht]
  have hWs : ∀ t ∈ Icc σ τ, ((W t).map (algebraMap ℝ ℂ))ᵀ = (W t).map (algebraMap ℝ ℂ) := fun t ht => by rw [← transpose_map, hW t ht]
  have w1 : ∀ t ∈ Icc σ τ, (A t)ᵀ * P t - (P t)ᵀ * A t = 0 := fun t ht => by
    rw [hAP.wronskian hDs hWs hAP ht, hA0, hP0]
    simp
  have w2 : ∀ t ∈ Icc σ τ, (A t)ᴴ * P t - (P t)ᴴ * A t = (2 * Complex.I) • 1 := fun t ht => by
    have h1 := hAP.wronskian hDs hWs hAP' ht
    rw [hA0, hP0] at h1
    refine Eq.trans h1 ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Ne.symm hij]
  have hu : ∀ t ∈ Icc σ τ, IsUnit (A t) := fun t ht => isUnit_of_wronskian (w2 t ht)
  -- the real and the imaginary part of the column `k` are real solutions that start at a unit vector
  have dA : ∀ t ∈ Icc σ τ, ∀ i k, HasDerivWithinAt (fun s => A s i k) (((K t).map (algebraMap ℝ ℂ) * A t + (D t).map (algebraMap ℝ ℂ) * P t) i k) (Icc σ τ) t := fun t ht =>
    hasDerivWithinAt_entry.1 (hAP t ht).1
  have dP : ∀ t ∈ Icc σ τ, ∀ i k, HasDerivWithinAt (fun s => P s i k) ((-((W t).map (algebraMap ℝ ℂ) * A t + (K t)ᵀ.map (algebraMap ℝ ℂ) * P t)) i k) (Icc σ τ) t := fun t ht =>
    hasDerivWithinAt_entry.1 (hAP t ht).2
  have hre : ∀ t ∈ Icc σ τ, ∀ k, ∑ i, ((A t i k).re ^ 2 + (P t i k).re ^ 2) ≤ R := fun t ht k => by
    refine (hflow (fun s i => (A s i k).re) (fun s i => (P s i k).re) (fun t ht i => ?_) (fun t ht i => ?_) t ht).trans_eq ?_
    · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht i k)).congr_deriv ?_
      rw [Complex.reCLM_apply, Matrix.add_apply, Complex.add_re, re_map_mul, re_map_mul]
    · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (dP t ht i k)).congr_deriv ?_
      rw [Complex.reCLM_apply, Matrix.neg_apply, Complex.neg_re, Matrix.add_apply, Complex.add_re, re_map_mul, re_map_mul]
    · simp [hA0, hP0, Matrix.one_apply, apply_ite]
  have him : ∀ t ∈ Icc σ τ, ∀ k, ∑ i, ((A t i k).im ^ 2 + (P t i k).im ^ 2) ≤ R := fun t ht k => by
    refine (hflow (fun s i => (A s i k).im) (fun s i => (P s i k).im) (fun t ht i => ?_) (fun t ht i => ?_) t ht).trans_eq ?_
    · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht i k)).congr_deriv ?_
      rw [Complex.imCLM_apply, Matrix.add_apply, Complex.add_im, im_map_mul, im_map_mul]
    · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (dP t ht i k)).congr_deriv ?_
      rw [Complex.imCLM_apply, Matrix.neg_apply, Complex.neg_im, Matrix.add_apply, Complex.add_im, im_map_mul, im_map_mul]
    · simp [hA0, hP0, Matrix.one_apply, apply_ite]
  have hsum : ∀ t ∈ Icc σ τ, ∑ i, ∑ k, ‖A t i k‖ ^ 2 + ∑ i, ∑ k, ‖P t i k‖ ^ 2 ≤ 2 * Fintype.card J * R := fun t ht => by
    have e : ∑ i, ∑ k, ‖A t i k‖ ^ 2 + ∑ i, ∑ k, ‖P t i k‖ ^ 2 = ∑ k, (∑ i, ((A t i k).re ^ 2 + (P t i k).re ^ 2) + ∑ i, ((A t i k).im ^ 2 + (P t i k).im ^ 2)) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => ‖P t i k‖ ^ 2), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      ring
    rw [e]
    refine (Finset.sum_le_sum fun k _ => add_le_add (hre t ht k) (him t ht k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hA2 : ∀ t ∈ Icc σ τ, ∑ i, ∑ k, ‖A t i k‖ ^ 2 ≤ 2 * Fintype.card J * R := fun t ht =>
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)).trans (hsum t ht)
  have hP2 : ∀ t ∈ Icc σ τ, ∑ i, ∑ k, ‖P t i k‖ ^ 2 ≤ 2 * Fintype.card J * R := fun t ht =>
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)).trans (hsum t ht)
  refine ⟨fun t => P t * (A t)⁻¹, fun t ht i j => hasDerivWithinAt_entry.1 (hAP.riccati ht (hu t ht)) i j, fun t ht => isSymm_of_wronskian (hu t ht) (w1 t ht),
    fun t ht i j => (norm_apply_le_of_wronskian (hu t ht) (w1 t ht) (w2 t ht) i j).trans (hP2 t ht), fun t ht v => ?_⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  · have hC : 0 < 2 * (Fintype.card J : ℝ) * R := by
      have : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      positivity
    exact (inv_mul_le_iff₀ hC).1 (im_ge_of_wronskian (hu t ht) (w1 t ht) (w2 t ht) hC (hA2 t ht) v)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_riccati_bound
