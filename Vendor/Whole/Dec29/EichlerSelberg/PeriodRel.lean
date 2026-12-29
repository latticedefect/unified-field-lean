import Vendor.Whole.Dec29.EichlerSelberg.SlashA

/-!
# Period relations from a `1`-periodic function, and the real structure of `T̃`

* **`period_mem_W`**: if `F(z + 1) = F(z)` and `F − F|S = Q` on `ℍ` (even `w`), then `Q ∈ W_w`: `Q|S = −Q` because
  `S² = −1`, and `Q|(1 + U + U²) = 0` because `S = T⁻¹U` (so `F|SUʲ = F|Uʲ⁺¹`) and `U³ = −1`.
* `hk_real`: `T̃` maps polynomials with real coefficients to polynomials with real coefficients (integer matrices,
  integer weights), so an eigenvector with real eigenvalue splits into two (`eigen_split`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Mat Polynomial

/-- `T⁻¹ = (1 −1; 0 1)`. -/
def Ti : Mat := ⟨1, -1, 0, 1⟩

theorem slashF_one (w : ℕ) (F : ℂ → ℂ) (z : ℂ) : slashF w 1 F z = F z := by simp [slashF]

theorem slashF_Ti {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u) (w : ℕ) (z : ℂ) : slashF w Ti F z = F z := by
  simp only [slashF, Ti]
  push_cast
  simp only [zero_mul, zero_add, one_pow, one_mul, div_one]
  have := hF (z + -1)
  rw [show z + -1 + 1 = z by ring] at this
  exact this.symm

theorem S_eq_Ti_U : S = Ti * U := by ext <;> simp [S, Ti, U]
theorem S_mul_S : S * S = -1 := by ext <;> simp [S]
theorem U_cube' : U * U * U = -1 := by ext <;> simp [U]
theorem det_Ti : Ti.det = 1 := by simp [Ti, Mat.det]
theorem det_one' : (1 : Mat).det = 1 := by simp [Mat.det]

theorem ne_of_det_one {M : Mat} (h : M.det = 1) : M.det ≠ 0 := by rw [h]; norm_num

/-- **A periodic function's period polynomial lies in `W_w`.** -/
theorem period_mem_W (w : ℕ) (hw : Even w) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u)
    (Q : Polynomial.degreeLT ℂ (w + 1)) (hQ : ∀ u : ℂ, 0 < u.im → F u - slashF w S F u = (Q : ℂ[X]).eval u) :
    Q ∈ Asub w ⊓ Bsub w := by
  have hdeg := natDegree_le_of_mem Q.2
  -- evaluation of `Q|g` on `ℍ`
  have hev : ∀ g : Mat, g.det = 1 → ∀ z : ℂ, 0 < z.im →
      (actL w (toC g) (Q : ℂ[X])).eval z = slashF w g F z - slashF w g (slashF w S F) z := by
    intro g hg z hz
    have hg0 : 0 < g.det := by rw [hg]; norm_num
    rw [← slashF_poly w g hdeg (den_ne_zero hg0.ne' hz.ne'), slashF_congr hg0 (fun u hu => (hQ u hu).symm) hz w,
      slashF_sub]
  have hcomp : ∀ M N : Mat, M.det = 1 → N.det = 1 → ∀ z : ℂ, 0 < z.im →
      slashF w N (slashF w M F) z = slashF w (M * N) F z := fun M N hM hN z hz =>
    slashF_mul w (ne_of_det_one hM) (ne_of_det_one hN) F hz.ne'
  have hm1 : ∀ z : ℂ, slashF w (-1) F z = F z := fun z => by rw [slashF_neg w hw, slashF_one]
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · -- `Q|S = −Q`
    rw [Asub, LinearMap.mem_ker]
    apply Subtype.ext
    apply eq_of_eval_upper
    intro z hz
    simp only [LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add, actLT_coe, eval_add,
      ZeroMemClass.coe_zero, eval_zero]
    rw [← toC_S, hev S det_S z hz, hcomp S S det_S det_S z hz, S_mul_S, hm1, ← hQ z hz]
    ring
  · rw [Bsub, LinearMap.mem_ker]
    apply Subtype.ext
    apply eq_of_eval_upper
    intro z hz
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, Submodule.coe_add, actLT_coe,
      eval_add, ZeroMemClass.coe_zero, eval_zero]
    have hUU : (U * U).det = 1 := by rw [det_mul, det_U, one_mul]
    have hUa : actL w Uc (actL w Uc (Q : ℂ[X])) = actL w (toC (U * U)) (Q : ℂ[X]) := by
      rw [toC_mul, toC_U, actL_mul w (by rw [det_Uc]; norm_num) (by rw [det_Uc]; norm_num) hdeg]
    rw [hUa, ← toC_U, hev U det_U z hz, hev (U * U) hUU z hz, hcomp S U det_S det_U z hz,
      hcomp S (U * U) det_S hUU z hz, ← hQ z hz]
    -- `S Uʲ = T⁻¹ Uʲ⁺¹`, and `F|T⁻¹ = F`
    have h1 : slashF w S F z = slashF w U F z := by
      rw [S_eq_Ti_U, ← hcomp Ti U det_Ti det_U z hz]
      exact slashF_congr (by rw [det_U]; norm_num) (fun u _ => slashF_Ti hF w u) hz w
    have h2 : slashF w (S * U) F z = slashF w (U * U) F z := by
      rw [S_eq_Ti_U, mul_assoc', ← hcomp Ti (U * U) det_Ti hUU z hz]
      exact slashF_congr (by rw [hUU]; norm_num) (fun u _ => slashF_Ti hF w u) hz w
    have h3 : slashF w (S * (U * U)) F z = F z := by
      rw [S_eq_Ti_U, show Ti * U * (U * U) = Ti * (U * U * U) by simp only [mul_assoc'], U_cube',
        mul_neg', mul_one', slashF_neg w hw]
      exact slashF_Ti hF w z
    rw [h1, h2, h3]
    ring

/-! ## The real structure -/

/-- Real coefficients. -/
def IsRealPoly (Q : ℂ[X]) : Prop := ∀ k, (Q.coeff k).im = 0

theorem actL_real (w : ℕ) (M : Mat) {Q : ℂ[X]} (hQ : IsRealPoly Q) : IsRealPoly (actL w (toC M) Q) := by
  set R : ℝ[X] := ∑ j ∈ Finset.range (w + 1), C ((Q.coeff j).re) * (C (M.a : ℝ) * X + C (M.b : ℝ)) ^ j *
    (C (M.c : ℝ) * X + C (M.d : ℝ)) ^ (w - j) with hR
  have e : actL w (toC M) Q = R.map Complex.ofRealHom := by
    rw [actL_apply, hR, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X, Complex.ofRealHom_eq_coe]
    have hq : ((Q.coeff j).re : ℂ) = Q.coeff j := Complex.ext (by simp) (by simp [hQ j])
    simp [toC, hq]
  intro k
  rw [e, coeff_map]
  simp

theorem hk_coeff (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (hξ : FinAt p ξ) (Q : Polynomial.degreeLT ℂ (w + 1)) (k : ℕ) :
    ((hk w p ξ Q : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).coeff k =
      ∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) * (actL w (toC M) (Q : ℂ[X])).coeff k else 0 := by
  set L : (Polynomial.degreeLT ℂ (w + 1) →ₗ[ℂ] Polynomial.degreeLT ℂ (w + 1)) →ₗ[ℂ] ℂ :=
    Polynomial.lcoeff ℂ k ∘ₗ (Polynomial.degreeLT ℂ (w + 1)).subtype ∘ₗ LinearMap.applyₗ Q with hL
  have h := map_finsum L (hξ.subset (support_hk_subset w p ξ))
  have e : L (hk w p ξ) = ((hk w p ξ Q : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).coeff k := rfl
  rw [← e, hk, h]
  refine finsum_congr fun M => ?_
  split_ifs
  · simp [hL]
  · simp

theorem hk_real (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (hξ : FinAt p ξ) (Q : Polynomial.degreeLT ℂ (w + 1))
    (hQ : IsRealPoly (Q : ℂ[X])) : IsRealPoly ((hk w p ξ Q : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]) := by
  intro k
  rw [hk_coeff w hξ]
  have hfin : (Function.support fun M : Mat =>
      if M.det = p then ((ξ M : ℤ) : ℂ) * (actL w (toC M) (Q : ℂ[X])).coeff k else 0).Finite := by
    refine hξ.subset fun M hM => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
    exact ⟨hM.1, fun h => hM.2 (by simp [h])⟩
  rw [show (∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) * (actL w (toC M) (Q : ℂ[X])).coeff k else 0).im =
      Complex.imAddGroupHom (∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) *
        (actL w (toC M) (Q : ℂ[X])).coeff k else 0) from rfl, map_finsum _ hfin]
  refine finsum_eq_zero_of_forall_eq_zero fun M => ?_
  split_ifs
  · simp [actL_real w M hQ k]
  · simp

end RH.EichlerSelberg
