import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The complex width of a Gaussian packet along a trajectory: the matrix Riccati equation on a whole interval

* `exists_linear_flow`: `u' = A(t) u` on a real Banach space, `A` norm-continuous on `[σ, τ]`, has a solution on all of `[σ, τ]` through every value at `σ`. The field is cut
  off by the retraction `radialCut R` onto the ball of radius `R`; by Grönwall the solution stays inside the ball, so the cut-off does nothing. (The tree's
  `RH.GravityLaw.RootIILimit.exists_linear_ode` is this for complex Hilbert spaces and `A` continuous on `ℝ`; the proof is the same.)
* `exists_hamilton_pair`: the linear Hamiltonian system `A' = K A + D P`, `P' = −(W A + Kᵀ P)` for square matrices has a solution on `[σ, τ]` through every pair of values at
  `σ`.
* `HamiltonPair.wronskian`: for two solutions `(A, P)`, `(B, Q)` with `D`, `W` symmetric, `Bᵀ P − Qᵀ A` does not depend on the time (the scalar case `u'' + Q u = 0` is
  `wron_const` in `Dec24/GravityLaw/Greybody/Wronskian.lean`).
* **`exists_riccati`**: `D`, `K`, `W` real and continuous on `[σ, τ]`, `D` and `W` symmetric. Then `M' = −(W + Kᵀ M + M K + M D M)` has a solution on all of `[σ, τ]` which is
  complex symmetric and whose imaginary part is positive definite, with one lower bound `c > 0` for all times. No sign of `D` or `W` is assumed.

The proof of `exists_riccati`: `M = P A⁻¹` for the solution of the linear system with `A(σ) = 1`, `P(σ) = i`. Because `D`, `K`, `W` are real, `(Ā, P̄)` is a solution too, and
the two Wronskians are `Aᵀ P − Pᵀ A = 0` and `Aᴴ P − Pᴴ A = 2i`. By the second, `A u = 0` forces `u = 0`, so `A(t)` is invertible at every time and the Riccati solution cannot
blow up; by the first, `M` is symmetric; by both, `Im M = (A⁻¹)ᴴ A⁻¹`, so `vᵀ (Im M) v = ‖A⁻¹ v‖² ≥ ‖v‖²/C` where `C` bounds the sum of the squares of the entries of `A` on
`[σ, τ]`.

Use: `M` is the quadratic part of the phase of the packet in section 3 of `NOTES.md`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Matrix

/-! ## 1. Linear equations on a real Banach space -/

section flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The retraction of a real normed space onto its ball of radius `R`. -/
def radialCut (R : ℝ) (x : E) : E := (R / max R ‖x‖) • x

theorem radialCut_of_le {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : radialCut R x = x := by
  rw [radialCut, max_eq_left hx, div_self hR.ne', one_smul]

theorem norm_radialCut_le {R : ℝ} (hR : 0 < R) (x : E) : ‖radialCut R x‖ ≤ R := by
  have hm : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  rw [radialCut, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem norm_radialCut_le_norm {R : ℝ} (hR : 0 < R) (x : E) : ‖radialCut R x‖ ≤ ‖x‖ := by
  have hm : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  rw [radialCut, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm).2 (le_max_left _ _))

/-- The proof is that of `RH.GravityLaw.Root.ret_lipschitz` (`Root/SkewOde.lean`), there for complex Hilbert spaces. -/
theorem radialCut_lipschitz {R : ℝ} (hR : 0 < R) (x y : E) : ‖radialCut R x - radialCut R y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have hy : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  set m := max R ‖x‖
  set k := max R ‖y‖
  have e : radialCut R x - radialCut R y = (R / m) • (x - y) + (R / m - R / k) • y := by
    rw [radialCut, radialCut, smul_sub, sub_smul]
    abel
  have h1 : |k - m| ≤ ‖x - y‖ := by
    have h2 : |k - m| ≤ |‖y‖ - ‖x‖| := by
      have := abs_max_sub_max_le_max R ‖y‖ R ‖x‖
      simpa using this
    exact h2.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have h3 : ‖(R / m) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx).2 (le_max_left _ _))
  have h4 : ‖(R / m - R / k) • y‖ ≤ ‖x - y‖ := by
    have e2 : R / m - R / k = R / m * ((k - m) / k) := by field_simp
    rw [norm_smul, e2, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hR hx), abs_div, abs_of_pos hy]
    have h5 : R / m ≤ 1 := (div_le_one hx).2 (le_max_left _ _)
    have h6 : ‖y‖ / k ≤ 1 := (div_le_one hy).2 (le_max_right _ _)
    calc R / m * (|k - m| / k) * ‖y‖ = R / m * (‖y‖ / k) * |k - m| := by ring
      _ ≤ 1 * 1 * |k - m| := by gcongr
      _ ≤ _ := by rw [one_mul, one_mul]; exact h1
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- **A linear equation on a real Banach space with coefficients continuous on `[σ, τ]` has a solution on all of `[σ, τ]`, from every starting value.** -/
theorem exists_linear_flow [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {σ τ : ℝ} (hστ : σ ≤ τ) (hA : ContinuousOn A (Icc σ τ)) (x : E) :
    ∃ u : ℝ → E, u σ = x ∧ ∀ t ∈ Icc σ τ, HasDerivWithinAt u (A t (u t)) (Icc σ τ) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hA
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ (left_mem_Icc.2 hστ))
  have hs := sub_nonneg.2 hστ
  set R := ‖x‖ * Real.exp (M * (τ - σ)) + 1 with hR
  have hR0 : 0 < R := by positivity
  have hPL : IsPicardLindelof (fun t y => A t (radialCut R y)) (⟨σ, left_mem_Icc.2 hστ⟩ : Icc σ τ) x ⟨M * R * (τ - σ), by positivity⟩ 0
      ⟨M * R, by positivity⟩ ⟨M * 2, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      show _ ≤ M * 2 * ‖y - z‖
      calc _ ≤ ‖A t‖ * ‖radialCut R y - radialCut R z‖ := (A t).le_opNorm _
        _ ≤ M * (2 * ‖y - z‖) := mul_le_mul (hM t ht) (radialCut_lipschitz hR0 y z) (norm_nonneg _) hM0
        _ = _ := by ring
    · exact hA.clm_apply continuousOn_const
    · show _ ≤ M * R
      exact ((A t).le_opNorm _).trans (mul_le_mul (hM t ht) (norm_radialCut_le hR0 y) (norm_nonneg _) hM0)
    · show M * R * max (τ - σ) (σ - σ) ≤ M * R * (τ - σ) - 0
      rw [sub_self, max_eq_left hs, sub_zero]
  obtain ⟨u, h0, hu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have h0 : u σ = x := h0
  have hn : ∀ t ∈ Icc σ τ, ‖u t‖ ≤ ‖x‖ * Real.exp (M * (t - σ)) := fun t ht => by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (δ := ‖x‖) (K := M) (ε := 0) (a := σ) (b := τ) (fun t ht => (hu t ht).continuousWithinAt)
      (fun t ht => (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (by rw [h0]) (fun t ht => by
        rw [add_zero]
        exact ((A t).le_opNorm _).trans (mul_le_mul (hM t (Ico_subset_Icc_self ht)) (norm_radialCut_le_norm hR0 _) (norm_nonneg _) hM0)) t ht
    rwa [gronwallBound_ε0] at h1
  refine ⟨u, h0, fun t ht => ?_⟩
  have h2 := hu t ht
  rwa [radialCut_of_le hR0 ((hn t ht).trans ?_)] at h2
  have h3 : Real.exp (M * (t - σ)) ≤ Real.exp (M * (τ - σ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
  have := mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
  linarith

end flow

/-! ## 2. The linear Hamiltonian system for matrices -/

section matrix

open scoped Matrix.Norms.Operator

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem hasDerivWithinAt_entry {M : ℝ → Matrix J J ℂ} {M' : Matrix J J ℂ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt M M' s t ↔ ∀ i j, HasDerivWithinAt (fun r => M r i j) (M' i j) s t :=
  hasDerivWithinAt_pi.trans (forall_congr' fun _ => hasDerivWithinAt_pi)

omit [DecidableEq J] in
theorem hasDerivWithinAt_transpose {M : ℝ → Matrix J J ℂ} {M' : Matrix J J ℂ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun r => (M r)ᵀ) M'ᵀ s t :=
  hasDerivWithinAt_entry.2 fun i j => hasDerivWithinAt_entry.1 h j i

omit [DecidableEq J] in
theorem hasDerivWithinAt_conj {M : ℝ → Matrix J J ℂ} {M' : Matrix J J ℂ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun r => (M r).map (starRingEnd ℂ)) (M'.map (starRingEnd ℂ)) s t :=
  hasDerivWithinAt_entry.2 fun i j => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_entry.1 h i j)

/-- The derivative of the inverse of a matrix. -/
theorem hasDerivWithinAt_inv {M : ℝ → Matrix J J ℂ} {M' : Matrix J J ℂ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt M M' s t) (hu : IsUnit (M t)) :
    HasDerivWithinAt (fun r => (M r)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) s t := by
  obtain ⟨u, hu⟩ := hu
  have h1 := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u : HasFDerivAt Ring.inverse _ (M t)).comp_hasDerivWithinAt t h
  have e : (↑u⁻¹ : Matrix J J ℂ) = (M t)⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  simp only [nonsing_inv_eq_ringInverse]
  refine h1.congr_deriv ?_
  simp [e, nonsing_inv_eq_ringInverse]

/-- `(A, P)` solves `A' = K A + D P`, `P' = −(W A + Kᵀ P)` on `[σ, τ]`: the linear Hamiltonian system of `½ (P·DP + 2 P·KA + A·WA)`. -/
def HamiltonPair (σ τ : ℝ) (D K W A P : ℝ → Matrix J J ℂ) : Prop := ∀ t ∈ Icc σ τ,
  HasDerivWithinAt A (K t * A t + D t * P t) (Icc σ τ) t ∧ HasDerivWithinAt P (-(W t * A t + (K t)ᵀ * P t)) (Icc σ τ) t

variable {σ τ : ℝ} {D K W A P B Q : ℝ → Matrix J J ℂ}

/-- **The linear Hamiltonian system has a solution on the whole interval** through every pair of values at its start. -/
theorem exists_hamilton_pair (hστ : σ ≤ τ) (hD : ContinuousOn D (Icc σ τ)) (hK : ContinuousOn K (Icc σ τ)) (hW : ContinuousOn W (Icc σ τ)) (A₀ P₀ : Matrix J J ℂ) :
    ∃ A P : ℝ → Matrix J J ℂ, A σ = A₀ ∧ P σ = P₀ ∧ HamiltonPair σ τ D K W A P := by
  let F : ℝ → (Matrix J J ℂ × Matrix J J ℂ) →ₗ[ℝ] (Matrix J J ℂ × Matrix J J ℂ) := fun t =>
    { toFun := fun X => (K t * X.1 + D t * X.2, -(W t * X.1 + (K t)ᵀ * X.2))
      map_add' := fun X Y => by ext1 <;> simp only [Prod.fst_add, Prod.snd_add, mul_add] <;> abel
      map_smul' := fun c X => by ext1 <;> simp [smul_add] }
  have : FiniteDimensional ℝ (Matrix J J ℂ) := inferInstanceAs (FiniteDimensional ℝ (J → J → ℂ))
  have : CompleteSpace (Matrix J J ℂ) := FiniteDimensional.complete ℝ _
  have hc : ContinuousOn (fun t => LinearMap.toContinuousLinearMap (F t)) (Icc σ τ) := by
    refine continuousOn_clm_apply.2 fun X => ?_
    have hKt : ContinuousOn (fun t => (K t)ᵀ) (Icc σ τ) := (continuous_id.matrix_transpose).comp_continuousOn hK
    exact ((hK.mul continuousOn_const).add (hD.mul continuousOn_const)).prodMk ((hW.mul continuousOn_const).add (hKt.mul continuousOn_const)).neg
  obtain ⟨u, h0, hu⟩ := exists_linear_flow hστ hc (A₀, P₀)
  exact ⟨fun t => (u t).1, fun t => (u t).2, by simp [h0], by simp [h0], fun t ht => ⟨(hu t ht).fst, (hu t ht).snd⟩⟩

/-- **The Wronskian of two solutions is constant** when `D` and `W` are symmetric. -/
theorem HamiltonPair.wronskian (hD : ∀ t ∈ Icc σ τ, (D t)ᵀ = D t) (hW : ∀ t ∈ Icc σ τ, (W t)ᵀ = W t) (h : HamiltonPair σ τ D K W A P) (h' : HamiltonPair σ τ D K W B Q)
    {t : ℝ} (ht : t ∈ Icc σ τ) : (B t)ᵀ * P t - (Q t)ᵀ * A t = (B σ)ᵀ * P σ - (Q σ)ᵀ * A σ := by
  have hd : ∀ r ∈ Icc σ τ, HasDerivWithinAt (fun r => (B r)ᵀ * P r - (Q r)ᵀ * A r) 0 (Icc σ τ) r := fun r hr => by
    refine (((hasDerivWithinAt_transpose (h' r hr).1).mul (h r hr).2).sub ((hasDerivWithinAt_transpose (h' r hr).2).mul (h r hr).1)).congr_deriv ?_
    simp only [transpose_add, transpose_mul, transpose_neg, transpose_transpose, hD r hr, hW r hr]
    noncomm_ring
  have h1 := (convex_Icc σ τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp) (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1

omit [DecidableEq J] in
/-- With real coefficients the complex conjugate of a solution is a solution. -/
theorem HamiltonPair.conj (hD : ∀ t, (D t).map (starRingEnd ℂ) = D t) (hK : ∀ t, (K t).map (starRingEnd ℂ) = K t) (hW : ∀ t, (W t).map (starRingEnd ℂ) = W t)
    (h : HamiltonPair σ τ D K W A P) : HamiltonPair σ τ D K W (fun t => (A t).map (starRingEnd ℂ)) (fun t => (P t).map (starRingEnd ℂ)) := fun t ht => by
  refine ⟨(hasDerivWithinAt_conj (h t ht).1).congr_deriv ?_, (hasDerivWithinAt_conj (h t ht).2).congr_deriv ?_⟩
  · simp only [Matrix.map_add _ (map_add (starRingEnd ℂ)), Matrix.map_mul, hD, hK]
  · have hKt : ((K t)ᵀ).map (starRingEnd ℂ) = (K t)ᵀ := by rw [transpose_map, hK]
    rw [Matrix.map_neg _ (map_neg (starRingEnd ℂ))]
    simp only [Matrix.map_add _ (map_add (starRingEnd ℂ)), Matrix.map_mul, hW, hKt]

/-- **From the linear system to the Riccati equation**: where `A` is invertible, `M = P A⁻¹` solves `M' = −(W + Kᵀ M + M K + M D M)`. -/
theorem HamiltonPair.riccati (h : HamiltonPair σ τ D K W A P) {t : ℝ} (ht : t ∈ Icc σ τ) (hu : IsUnit (A t)) :
    HasDerivWithinAt (fun s => P s * (A s)⁻¹)
      (-(W t + (K t)ᵀ * (P t * (A t)⁻¹) + P t * (A t)⁻¹ * K t + P t * (A t)⁻¹ * D t * (P t * (A t)⁻¹))) (Icc σ τ) t := by
  refine ((h t ht).2.mul (hasDerivWithinAt_inv (h t ht).1 hu)).congr_deriv ?_
  have e : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e1 : W t * A t * (A t)⁻¹ = W t := by rw [Matrix.mul_assoc, e, Matrix.mul_one]
  have e2 : P t * ((A t)⁻¹ * (K t * A t) * (A t)⁻¹) = P t * (A t)⁻¹ * K t := by
    simp only [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [Matrix.neg_mul, Matrix.add_mul, e1, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, e2]
  simp only [Matrix.mul_assoc]
  abel

end matrix

/-! ## 3. The two identities at one time -/

section algebra

variable {J : Type*} [Fintype J] [DecidableEq J] {A P : Matrix J J ℂ}

open scoped ComplexOrder in
/-- `Aᴴ P − Pᴴ A = 2i` makes `A` invertible. -/
theorem isUnit_of_wronskian (h : Aᴴ * P - Pᴴ * A = (2 * Complex.I) • 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : star u ⬝ᵥ ((Aᴴ * P - Pᴴ * A) *ᵥ u) = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero, sub_zero, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hAu, star_zero, zero_dotProduct]
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · simp at h1
  · exact hu (dotProduct_star_self_eq_zero.1 h1)

/-- `Aᵀ P = Pᵀ A` makes `P A⁻¹` symmetric. -/
theorem isSymm_of_wronskian (hu : IsUnit A) (h : Aᵀ * P - Pᵀ * A = 0) : (P * A⁻¹).IsSymm := by
  have e : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have h1 : Pᵀ = Aᵀ * P * A⁻¹ := by rw [sub_eq_zero.1 h, Matrix.mul_assoc, e, Matrix.mul_one]
  rw [Matrix.IsSymm, transpose_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]

/-- The two identities together: the imaginary part of `P A⁻¹` is `(A⁻¹)ᴴ A⁻¹`. -/
theorem im_of_wronskian (hu : IsUnit A) (h : Aᵀ * P - Pᵀ * A = 0) (h' : Aᴴ * P - Pᴴ * A = (2 * Complex.I) • 1) (i j : J) :
    (((P * A⁻¹) i j).im : ℂ) = ((A⁻¹)ᴴ * A⁻¹) i j := by
  have e : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have e' : (A⁻¹)ᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, e, conjTranspose_one]
  have h1 : P * A⁻¹ - (P * A⁻¹)ᴴ = (2 * Complex.I) • ((A⁻¹)ᴴ * A⁻¹) := by
    calc P * A⁻¹ - (P * A⁻¹)ᴴ = (A⁻¹)ᴴ * Aᴴ * P * A⁻¹ - (A⁻¹)ᴴ * Pᴴ * (A * A⁻¹) := by rw [e, e', Matrix.one_mul, Matrix.mul_one, conjTranspose_mul]
      _ = (A⁻¹)ᴴ * (Aᴴ * P - Pᴴ * A) * A⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h2 := congrFun (congrFun h1 i) j
  have h3 : (P * A⁻¹) j i = (P * A⁻¹) i j := (isSymm_of_wronskian hu h).apply i j
  rw [Matrix.sub_apply, conjTranspose_apply, h3, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.sub_conj] at h2
  have h4 : (2 * Complex.I) ≠ 0 := by simp
  refine mul_left_cancel₀ h4 (Eq.trans ?_ h2)
  push_cast
  ring

omit [DecidableEq J] in
/-- The sum of the squares of the entries bounds the matrix. -/
theorem sum_sq_mulVec_le (A : Matrix J J ℂ) (u : J → ℂ) : ∑ i, ‖(A *ᵥ u) i‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖u j‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(A *ᵥ u) i‖ ≤ ∑ j, ‖A i j‖ * ‖u j‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The imaginary part of `P A⁻¹` is bounded below by `1/C`, `C` a bound for the sum of the squares of the entries of `A`. -/
theorem im_ge_of_wronskian (hu : IsUnit A) (h : Aᵀ * P - Pᵀ * A = 0) (h' : Aᴴ * P - Pᴴ * A = (2 * Complex.I) • 1) {C : ℝ} (hC : 0 < C) (hA : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ C) (v : J → ℝ) :
    C⁻¹ * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * ((P * A⁻¹) i j).im * v j := by
  have e : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  set w : J → ℂ := fun j => (v j : ℂ) with hw
  set u : J → ℂ := A⁻¹ *ᵥ w with hu'
  have h1 : A *ᵥ u = w := by rw [hu', Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  have h2 : ∑ i, ∑ j, v i * ((P * A⁻¹) i j).im * v j = ∑ j, ‖u j‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h3 : star w ⬝ᵥ (((A⁻¹)ᴴ * A⁻¹) *ᵥ w) = star u ⬝ᵥ u := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have h4 : star u ⬝ᵥ u = ((∑ j, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [← h4, ← h3]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [im_of_wronskian hu h h', Pi.star_apply, hw, Complex.star_def, Complex.conj_ofReal, mul_assoc]
  have h5 : ∑ j, v j ^ 2 = ∑ j, ‖(A *ᵥ u) j‖ ^ 2 := Finset.sum_congr rfl fun j _ => by rw [h1, hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h2, h5, inv_mul_le_iff₀ hC]
  exact (sum_sq_mulVec_le A u).trans (mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun j _ => sq_nonneg _))

end algebra

/-! ## 4. The Riccati equation -/

open Matrix in
/-- **The matrix Riccati equation of a Gaussian packet has a solution on the whole interval, complex symmetric, with imaginary part bounded below by one `c > 0`.** -/
theorem exists_riccati {J : Type*} [Fintype J] [DecidableEq J] {σ τ : ℝ} (hστ : σ ≤ τ) {D K W : ℝ → Matrix J J ℝ}
    (hDc : ContinuousOn D (Set.Icc σ τ)) (hKc : ContinuousOn K (Set.Icc σ τ)) (hWc : ContinuousOn W (Set.Icc σ τ))
    (hD : ∀ t ∈ Set.Icc σ τ, (D t).IsSymm) (hW : ∀ t ∈ Set.Icc σ τ, (W t).IsSymm) :
    ∃ M : ℝ → Matrix J J ℂ,
      (∀ t ∈ Set.Icc σ τ, ∀ i j, HasDerivWithinAt (fun s => M s i j)
        (-(((W t).map (algebraMap ℝ ℂ) + ((K t).map (algebraMap ℝ ℂ))ᵀ * M t + M t * (K t).map (algebraMap ℝ ℂ) +
          M t * (D t).map (algebraMap ℝ ℂ) * M t) i j)) (Set.Icc σ τ) t) ∧
      (∀ t ∈ Set.Icc σ τ, (M t).IsSymm) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc σ τ, ∀ v : J → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (M t i j).im * v j := by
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
  -- a bound for `A`
  have hAc : ContinuousOn (fun t => ∑ i, ∑ j, ‖A t i j‖ ^ 2) (Icc σ τ) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ContinuousOn.pow (ContinuousOn.norm fun t ht => ?_) 2
    exact (hasDerivWithinAt_entry.1 (hAP t ht).1 i j).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hAc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC σ (left_mem_Icc.2 hστ))
  refine ⟨fun t => P t * (A t)⁻¹, fun t ht i j => ?_, fun t ht => isSymm_of_wronskian (hu t ht) (w1 t ht), (C + 1)⁻¹, by positivity, fun t ht v => ?_⟩
  · exact hasDerivWithinAt_entry.1 (hAP.riccati ht (hu t ht)) i j
  · exact im_ge_of_wronskian (hu t ht) (w1 t ht) (w2 t ht) (by positivity) (((le_abs_self _).trans (hC t ht)).trans (by linarith)) v

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_linear_flow
#print axioms RH.GravityLaw.EinsteinLimit.exists_riccati
