import Vendor.Whole.Dec29.EichlerSelberg.PeriodRel
import Vendor.Whole.Dec29.EichlerSelberg.DimW
import Vendor.Whole.Dec29.EichlerSelberg.TraceSide
import Vendor.Whole.Dec25.EichlerNew.Operators

/-!
# Assembly: Eichler–Selberg for `τ` from the period polynomial of `Δ`

`PeriodData p` is what Eichler–Shimura gives for `Δ`: a `1`-periodic `F` (the Eichler integral) with
`F − F|S = P` on `ℍ` (`P` the period polynomial), `F|T^∞ = τ(p) F` (Hecke), the odd coefficients of `P` real and the
even ones imaginary, and `P` with nonzero `X`- and `X²`-coefficients.

**`eichlerSelberg12_of_periodData`**: then `EichlerSelberg12 p`. By (A) (`heckeA_poly`), `T̃_p P = τ(p) P`; `T̃_p` is
real, so `Re P` and `Im P` are eigenvectors (`real_split`); with `1 − X¹⁰` (`hk_eisP`) they are three independent
vectors of `W₁₀` (`period_mem_W`), which has dimension `3` (`finrank_W10`), so
`tr(T̃_p | W₁₀) = 2τ(p) + 1 + p¹¹` (`RH.EichlerNew.trace_restrict_span`); against `trace_W` this is Eichler–Selberg.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial LinearMap

/-- **The analytic input**: Eichler–Shimura for `Δ` at `p`. -/
structure PeriodData (p : ℕ) where
  F : ℂ → ℂ
  P : degreeLT ℂ (10 + 1)
  periodic : ∀ u, F (u + 1) = F u
  period : ∀ u : ℂ, 0 < u.im → F u - slashF 10 S F u = (P : ℂ[X]).eval u
  hecke : ∀ u : ℂ, 0 < u.im → Gsum 10 p F u = ((RH.Rank16Holonomy.tau p : ℤ) : ℂ) * F u
  odd_real : ∀ k, Odd k → ((P : ℂ[X]).coeff k).im = 0
  even_imag : ∀ k, Even k → ((P : ℂ[X]).coeff k).re = 0
  coeff_one : (P : ℂ[X]).coeff 1 ≠ 0
  coeff_two : (P : ℂ[X]).coeff 2 ≠ 0

theorem im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 (fun h => by rw [h] at hz; simp at hz))

/-! ## Real and imaginary parts in `V_w` -/

/-- The coefficient vector, back to `V_w`. -/
def ofCoeffs {n : ℕ} (f : Fin n → ℂ) : degreeLT ℂ n := (degreeLTEquiv ℂ n).symm f

theorem coeff_ofCoeffs {n : ℕ} (f : Fin n → ℂ) (i : Fin n) : ((ofCoeffs f : degreeLT ℂ n) : ℂ[X]).coeff i = f i := by
  have := congrFun ((degreeLTEquiv ℂ n).apply_symm_apply f) i
  simpa [degreeLTEquiv, ofCoeffs] using this

theorem coeff_eq_zero_of_mem {n : ℕ} (Q : degreeLT ℂ n) {k : ℕ} (hk : n ≤ k) : (Q : ℂ[X]).coeff k = 0 := by
  have h := Q.2
  rw [mem_degreeLT] at h
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (by exact_mod_cast hk))

/-- The real part of `Q ∈ V_w`. -/
def reV {n : ℕ} (Q : degreeLT ℂ n) : degreeLT ℂ n := ofCoeffs fun i => (((Q : ℂ[X]).coeff i).re : ℂ)
/-- The imaginary part of `Q ∈ V_w`. -/
def imV {n : ℕ} (Q : degreeLT ℂ n) : degreeLT ℂ n := ofCoeffs fun i => (((Q : ℂ[X]).coeff i).im : ℂ)

theorem coeff_reV {n : ℕ} (Q : degreeLT ℂ n) (k : ℕ) : ((reV Q : degreeLT ℂ n) : ℂ[X]).coeff k = ((Q : ℂ[X]).coeff k).re := by
  by_cases hk : k < n
  · exact coeff_ofCoeffs _ ⟨k, hk⟩
  · rw [coeff_eq_zero_of_mem _ (not_lt.1 hk), coeff_eq_zero_of_mem Q (not_lt.1 hk)]; simp

theorem coeff_imV {n : ℕ} (Q : degreeLT ℂ n) (k : ℕ) : ((imV Q : degreeLT ℂ n) : ℂ[X]).coeff k = ((Q : ℂ[X]).coeff k).im := by
  by_cases hk : k < n
  · exact coeff_ofCoeffs _ ⟨k, hk⟩
  · rw [coeff_eq_zero_of_mem _ (not_lt.1 hk), coeff_eq_zero_of_mem Q (not_lt.1 hk)]; simp

theorem reV_real {n : ℕ} (Q : degreeLT ℂ n) : IsRealPoly (reV Q : ℂ[X]) := fun k => by rw [coeff_reV]; simp
theorem imV_real {n : ℕ} (Q : degreeLT ℂ n) : IsRealPoly (imV Q : ℂ[X]) := fun k => by rw [coeff_imV]; simp

theorem re_add_im_V {n : ℕ} (Q : degreeLT ℂ n) : reV Q + Complex.I • imV Q = Q := by
  apply Subtype.ext
  ext k
  simp only [Submodule.coe_add, Submodule.coe_smul, coeff_add, coeff_smul, coeff_reV, coeff_imV, smul_eq_mul]
  rw [mul_comm]; exact Complex.re_add_im _

/-- **A real operator kills the real and imaginary parts of what it kills.** -/
theorem real_split {n : ℕ} (L : degreeLT ℂ n →ₗ[ℂ] degreeLT ℂ n)
    (hL : ∀ Q : degreeLT ℂ n, IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X])) (Q : degreeLT ℂ n) (h : L Q = 0) :
    L (reV Q) = 0 ∧ L (imV Q) = 0 := by
  have h2 : L (reV Q) + Complex.I • L (imV Q) = 0 := by rw [← map_smul, ← map_add, re_add_im_V, h]
  have hB := hL _ (reV_real Q)
  have hA := hL _ (imV_real Q)
  have hc : ∀ k, ((L (reV Q) : degreeLT ℂ n) : ℂ[X]).coeff k = 0 ∧ ((L (imV Q) : degreeLT ℂ n) : ℂ[X]).coeff k = 0 := by
    intro k
    have hk := congrArg (fun R : degreeLT ℂ n => (R : ℂ[X]).coeff k) h2
    simp only [Submodule.coe_add, Submodule.coe_smul, coeff_add, coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero,
      coeff_zero] at hk
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp [hB k, hA k] at hre him
    exact ⟨Complex.ext hre (hB k), Complex.ext him (hA k)⟩
  exact ⟨Subtype.ext (Polynomial.ext fun k => (hc k).1), Subtype.ext (Polynomial.ext fun k => (hc k).2)⟩

theorem real_actLT (M : Mat) (Q : degreeLT ℂ (10 + 1)) (hQ : IsRealPoly (Q : ℂ[X])) :
    IsRealPoly (actLT 10 (toC M) Q : ℂ[X]) := actL_real 10 M hQ

theorem real_id_add (L : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1))
    (hL : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X]))
    (L' : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1))
    (hL' : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L' Q : ℂ[X])) :
    ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly ((L + L') Q : ℂ[X]) := by
  intro Q hQ k
  simp only [LinearMap.add_apply, Submodule.coe_add, coeff_add, Complex.add_im, hL Q hQ k, hL' Q hQ k, add_zero]

theorem real_id : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly ((LinearMap.id : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1)) Q : ℂ[X]) :=
  fun Q hQ => hQ

theorem real_smul (c : ℝ) (L : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1))
    (hL : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X])) :
    ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (((c : ℂ) • L) Q : ℂ[X]) := by
  intro Q hQ k
  simp [hL Q hQ k]

theorem real_comp (L L' : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1))
    (hL : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X]))
    (hL' : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L' Q : ℂ[X])) :
    ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly ((L ∘ₗ L') Q : ℂ[X]) :=
  fun Q hQ => hL _ (hL' Q hQ)

theorem real_S : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (actLT 10 Sc Q : ℂ[X]) := by
  intro Q hQ; rw [← toC_S]; exact real_actLT S Q hQ
theorem real_U : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (actLT 10 Uc Q : ℂ[X]) := by
  intro Q hQ; rw [← toC_U]; exact real_actLT U Q hQ

theorem mem_W_parts (Q : degreeLT ℂ (10 + 1)) (hQ : Q ∈ Asub 10 ⊓ Bsub 10) :
    reV Q ∈ Asub 10 ⊓ Bsub 10 ∧ imV Q ∈ Asub 10 ⊓ Bsub 10 := by
  obtain ⟨hA, hB⟩ := Submodule.mem_inf.1 hQ
  rw [Asub, LinearMap.mem_ker] at hA
  rw [Bsub, LinearMap.mem_ker] at hB
  obtain ⟨hA1, hA2⟩ := real_split _ (real_id_add _ real_id _ real_S) Q hA
  obtain ⟨hB1, hB2⟩ := real_split _ (real_id_add _ (real_id_add _ real_id _ real_U) _ (real_comp _ _ real_U real_U)) Q hB
  exact ⟨Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 hA1, LinearMap.mem_ker.2 hB1⟩,
    Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 hA2, LinearMap.mem_ker.2 hB2⟩⟩

theorem eisP_coeff (k : ℕ) : ((eisP 10 : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k =
    (if k = 0 then 1 else 0) - (if k = 10 then 1 else 0) := by
  simp [eisP, coeff_one, coeff_X_pow]

/-- The trace of a restriction depends only on the submodule. -/
theorem trace_restrict_congr {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (W W' : Submodule ℂ V)
    (hWW : W = W') (h : ∀ x ∈ W, f x ∈ W) (h' : ∀ x ∈ W', f x ∈ W') :
    LinearMap.trace ℂ W (f.restrict h) = LinearMap.trace ℂ W' (f.restrict h') := by
  subst hWW; rfl

/-! ## The assembly -/

/-- **Eichler–Selberg for `τ` from Eichler–Shimura for `Δ`**, at every prime `p`. -/
theorem eichlerSelberg12_of_periodData {p : ℕ} (hp : p.Prime) (D : PeriodData p) : RH.WeilES.EichlerSelberg12 p := by
  set τ : ℂ := ((RH.Rank16Holonomy.tau p : ℤ) : ℂ) with hτ
  have hw : Even 10 := by decide
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hTt : FinAt p Tt := (finite_inBox p).subset fun M hM => bound_Tt hp0 M hM.1 hM.2
  set c : ℂ := 24 * τ with hc
  have hcre : c = ((24 * (RH.Rank16Holonomy.tau p : ℝ) : ℝ) : ℂ) := by rw [hc, hτ]; push_cast; ring
  -- `T̃ P = 24 τ(p) P`
  have hPeig : hk 10 p Tt D.P = c • D.P := by
    apply Subtype.ext; apply eq_of_eval_upper; intro z hz
    rw [heckeA_poly 10 hw hp D.periodic D.P D.period hz, D.hecke z hz, D.hecke _ (im_neg_inv_pos hz)]
    simp only [Submodule.coe_smul, eval_smul, smul_eq_mul]
    rw [← D.period z hz, slashF_S, hc]; ring
  -- the real and imaginary parts are eigenvectors
  set L : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1) :=
    hk 10 p Tt + ((-(24 * (RH.Rank16Holonomy.tau p : ℝ)) : ℝ) : ℂ) • LinearMap.id with hLdef
  have hLreal : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X]) :=
    real_id_add _ (fun Q hQ => hk_real 10 hTt Q hQ) _ (real_smul (-(24 * (RH.Rank16Holonomy.tau p : ℝ))) _ real_id)
  have hL0 : L D.P = 0 := by
    rw [hLdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hPeig, hcre, ← add_smul]
    simp
  obtain ⟨hB0, hA0⟩ := real_split L hLreal D.P hL0
  have eig : ∀ Q : degreeLT ℂ (10 + 1), L Q = 0 → hk 10 p Tt Q = c • Q := by
    intro Q hQ
    rw [hLdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
      ← neg_smul] at hQ
    rw [hQ, hcre]; congr 1; push_cast; ring
  have hBe := eig _ hB0
  have hAe := eig _ hA0
  have hEe : hk 10 p Tt (eisP 10) = (24 * ((p : ℂ) ^ (10 + 1) + 1)) • eisP 10 := hk_eisP 10 hw hp
  -- membership in `W₁₀`
  have hPW := period_mem_W 10 hw D.periodic D.P D.period
  have hEW : eisP 10 ∈ Asub 10 ⊓ Bsub 10 :=
    period_mem_W 10 hw (F := fun _ => 1) (fun _ => rfl) (eisP 10) (fun u _ => by simp [eisP, slashF_S])
  obtain ⟨hBW, hAW⟩ := mem_W_parts _ hPW
  -- the three eigenvectors
  set v : Fin 3 → degreeLT ℂ (10 + 1) := ![imV D.P, reV D.P, eisP 10] with hv
  set ev : Fin 3 → ℂ := ![c, c, 24 * ((p : ℂ) ^ (10 + 1) + 1)] with hev
  have he : ∀ i, hk 10 p Tt (v i) = ev i • v i := by
    intro i; fin_cases i
    · exact hAe
    · exact hBe
    · exact hEe
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hk' : ∀ k, (g 0) * ((imV D.P : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k +
        (g 1) * ((reV D.P : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k +
        (g 2) * ((eisP 10 : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k = 0 := by
      intro k
      have := congrArg (fun R : degreeLT ℂ (10 + 1) => (R : ℂ[X]).coeff k) hg
      simpa [Fin.sum_univ_three, hv] using this
    have h1 := hk' 1
    have h2 := hk' 2
    have h0 := hk' 0
    rw [coeff_imV, coeff_reV, eisP_coeff, D.odd_real 1 (by decide)] at h1
    rw [coeff_imV, coeff_reV, eisP_coeff, D.even_imag 2 (by decide)] at h2
    rw [coeff_imV, coeff_reV, eisP_coeff, D.even_imag 0 (by decide)] at h0
    have hre1 : ((D.P : ℂ[X]).coeff 1).re ≠ 0 := by
      intro h; apply D.coeff_one; exact Complex.ext h (D.odd_real 1 (by decide))
    have him2 : ((D.P : ℂ[X]).coeff 2).im ≠ 0 := by
      intro h; apply D.coeff_two; exact Complex.ext (D.even_imag 2 (by decide)) h
    simp at h1 h2
    have hg1 : g 1 = 0 := by
      rcases h1 with h | h
      · exact h
      · exact absurd h hre1
    have hg0 : g 0 = 0 := by
      rcases h2 with h | h
      · exact h
      · exact absurd h him2
    simp [hg0, hg1] at h0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact h0
  -- `W₁₀` is their span
  have hle : Submodule.span ℂ (Set.range v) ≤ Asub 10 ⊓ Bsub 10 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hAW
    · exact hBW
    · exact hEW
  have hspan : Submodule.span ℂ (Set.range v) = Asub 10 ⊓ Bsub 10 := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, finrank_W10]; simp
  -- the trace on `W₁₀`
  have htr := trace_W 10 hw (by decide) hp
  rw [← trace_restrict_congr (hk 10 p Tt) _ _ hspan (RH.EichlerNew.mapsTo_span (hk 10 p Tt) v ev he),
    RH.EichlerNew.trace_restrict_span (hk 10 p Tt) v hli ev he] at htr
  simp only [Fin.sum_univ_three, hev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at htr
  -- conclude
  unfold RH.WeilES.EichlerSelberg12
  rw [RH.WeilES.divisor_term_prime hp]
  have key : (((RH.Rank16Holonomy.tau p : ℤ) : ℚ) : ℂ) =
      ((-(1 / 2) * RH.WeilES.weightedClassSum p 10 - (1 / 2) * 2 : ℚ) : ℂ) := by
    push_cast
    rw [hc, hτ] at htr
    push_cast at htr
    linear_combination htr / 48
  have h2 : ((RH.Rank16Holonomy.tau p : ℤ) : ℚ) = -(1 / 2) * RH.WeilES.weightedClassSum p 10 - (1 / 2) * 2 :=
    Rat.cast_injective key
  rw [RH.WeilES.weightedClassSum] at h2
  exact h2

end RH.EichlerSelberg
