import Vendor.Whole.Dec31.UnfoldedOnly.Along
import Vendor.Whole.Dec29.HeckeUnfolded.Flow

/-!
# The energy falls along the evolution of the lattice relabelled together

The coupling of the points falls with the time, and nothing else changes the energy. On the table this is `gowdy_energy_antitone`, by a basis of eigenvectors; here there is none.

* `SolOn.hasDerivAt_mean`: for a solution `q` and its smoothed state `v = (1 + M/Λ)⁻¹ q`, the number `Λ ⟪q, v⟫` has the derivative `−ε' ⟪v, B v⟫`.
* **`form_falls`**: so, where the coupling falls, `Λ (‖q‖² − ⟪q, v⟫)` falls, and as `Λ → ∞` this is the form of `q`.
* `Falls`: for an evolution, a state of finite energy has at most this energy at all later times. **`exists_falling_flow`**: the evolution that the tree constructs has this property.

Used by name: `SolOn.hasDerivAt_sm`, `SolOn.hasDerivAt_quad`, `sm_eq`, `sm_form`, `NN_sm` (`Smooth.lean`); `Uniq.hasDerivAt_form` (`FormFlow/Unique.lean`); `Join.V`, `Join.sol`, `Join.norm_sol` (`FormFlow/Flow.lean`); `isUnfoldedFlow_V` (`Dec29/HeckeUnfolded/Flow.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace FSys

variable {Y : FSys Q H}

theorem IsSol.solOn {q : ℝ → Q} (hq : Y.IsSol q) (a b : ℝ) : Y.SolOn q a b := by
  obtain ⟨C, hC⟩ := hq.bdd (max |a| |b|)
  exact ⟨⟨C, fun t ht => hC t ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1], by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩⟩, fun φ t _ => hq.weak φ t⟩

/-- `Λ ⟪q, v⟫` for the smoothed state `v`, as a form of `v`. -/
theorem mean_eq {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (y : H) :
    (⟪Y.sm Λ t y, Y.M t (Y.sm Λ t y)⟫_ℂ).re + Λ * (⟪Y.sm Λ t y, Y.jj (Y.sm Λ t y)⟫_ℂ).re = Λ * (⟪Y.j.emb (Y.sm Λ t y), y⟫_ℂ).re := by
  have h := congrArg Complex.re (Y.sm_eq hΛ t y (Y.sm Λ t y))
  rw [Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re] at h
  rw [inner_jj, h]; ring

/-- **The derivative of `Λ ⟪q, v⟫`.** -/
theorem SolOn.hasDerivAt_mean {q : ℝ → Q} {a b : ℝ} (hq : Y.SolOn q a b) {Λ : ℝ} (hΛ : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => Λ * (⟪Y.j.emb (Y.sm Λ s (Y.j.emb (q s))), Y.j.emb (q s)⟫_ℂ).re) (-(Y.ε' t * (⟪Y.sm Λ t (Y.j.emb (q t)), Y.B (Y.sm Λ t (Y.j.emb (q t)))⟫_ℂ).re)) t := by
  obtain ⟨h1, h2⟩ := hq.hasDerivAt_sm hΛ ht
  have h3 := Uniq.hasDerivAt_form Y h1 h2
  have h4 := hq.hasDerivAt_quad hΛ ht Y.jj fun u v => by rw [inner_jj, ← inner_conj_symm, inner_jj, inner_conj_symm]
  refine ((h3.add (h4.const_mul Λ)).congr_of_eventuallyEq (Eventually.of_forall fun s => (Y.mean_eq hΛ s (Y.j.emb (q s))).symm)).congr_deriv ?_
  obtain ⟨v, hv⟩ : ∃ v, v = Y.sm Λ t (Y.j.emb (q t)) := ⟨_, rfl⟩
  have hN : Y.NN Λ t v = (Λ : ℂ) • ContinuousLinearMap.adjoint Y.j.emb (Y.j.emb (q t)) := by rw [hv]; exact Y.NN_sm hΛ t _
  have hd : smd Y Λ t (q t) = (-Complex.I * (Y.r t : ℂ) * Λ) • (q t - v) - Y.dsm Λ t v := by rw [smd, hv]
  rw [← hv]
  -- the whole is a product with the form `M + Λ`
  have e1 : (⟪v, Y.M t (smd Y Λ t (q t))⟫_ℂ).re + Λ * (⟪smd Y Λ t (q t), Y.jj v⟫_ℂ).re = (⟪smd Y Λ t (q t), Y.NN Λ t v⟫_ℂ).re := by
    rw [NN_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
    congr 1
    rw [← Y.M_symm, ← inner_conj_symm, Complex.conj_re]
  have e2 : (⟪Y.dsm Λ t v, Y.NN Λ t v⟫_ℂ).re = Y.ε' t * (⟪v, Y.B v⟫_ℂ).re := by
    rw [← Y.NN_symm, dsm, Y.NN_Ri hΛ, inner_smul_left, Y.symB, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have e3 : (⟪Y.j.emb v, Y.j.emb (q t)⟫_ℂ).im * Λ = 0 := by
    have h5 := congrArg Complex.im (Y.sm_eq hΛ t (Y.j.emb (q t)) v)
    rw [← hv, Y.im_form, inner_sub_right, Complex.im_ofReal_mul, Complex.sub_im, inner_self_eq_norm_sq_to_K] at h5
    have : (((‖Y.j.emb v‖ : ℂ)) ^ 2).im = 0 := by norm_cast
    have h6 : Λ * (⟪Y.j.emb v, Y.j.emb (q t)⟫_ℂ).im = 0 := by simpa [this] using h5.symm
    linarith
  have e4 : (⟪(-Complex.I * (Y.r t : ℂ) * Λ) • (q t - v), Y.NN Λ t v⟫_ℂ).re = 0 := by
    rw [hN, inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left, inner_self_eq_norm_sq_to_K]
    have : (((‖Y.j.emb (q t)‖ : ℂ)) ^ 2).im = 0 := by norm_cast
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    simp only [RCLike.ofReal_eq_complex_ofReal] at *
    rw [this]
    linear_combination (Y.r t * Λ) * e3
  have e5 : (⟪smd Y Λ t (q t), Y.NN Λ t v⟫_ℂ).re = -(Y.ε' t * (⟪v, Y.B v⟫_ℂ).re) := by
    rw [hd, inner_sub_left, Complex.sub_re, e4, e2, zero_sub]
  linear_combination 2 * e1 + 2 * e5

/-- As the smoothing goes, `Re ⟪q, M v⟫` tends to the form of `q`. -/
theorem form_le_of_means {t c : ℝ} {q : Q} (h : ∀ Λ : ℝ, 0 < Λ → Λ * (‖Y.j.emb q‖ ^ 2 - (⟪Y.j.emb (Y.sm Λ t (Y.j.emb q)), Y.j.emb q⟫_ℂ).re) ≤ c) : (⟪q, Y.M t q⟫_ℂ).re ≤ c := by
  have hμ := Y.pμ t
  obtain ⟨F, hF⟩ : ∃ F, F = (⟪q, Y.M t q⟫_ℂ).re := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ (mul_nonneg hμ.le (sq_nonneg _)).trans (Y.coer' t q)
  rw [← hF]
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- the smoothed states are bounded in the form domain
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖q‖ + √(F / Y.μ t) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (dense_adjoint Y.j) (Y.M t q) (η / (2 * (D + 1))) (by positivity)
  rw [dist_eq_norm] at hy
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ‖y‖ * √(F / Λ) ≤ η / 2 := by
    refine ⟨(2 * (‖y‖ + 1) / η) ^ 2 * (F + 1), by positivity, ?_⟩
    have e1 : √(F / ((2 * (‖y‖ + 1) / η) ^ 2 * (F + 1))) ≤ η / (2 * (‖y‖ + 1)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : (η / (2 * (‖y‖ + 1))) ^ 2 * ((2 * (‖y‖ + 1) / η) ^ 2 * (F + 1)) = F + 1 := by field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left e1 (norm_nonneg y)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg y]
  obtain ⟨v, hv⟩ : ∃ v, v = Y.sm Λ t (Y.j.emb q) := ⟨_, rfl⟩
  have a1 := Y.sm_form hΛ0.le t q
  rw [← hv, ← hF] at a1
  have a2 := Y.coer' t v
  have a3 : 0 ≤ Λ * ‖Y.j.emb q - Y.j.emb v‖ ^ 2 := by positivity
  have a4 : 0 ≤ Y.μ t * ‖v‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
  have n1 : ‖v‖ ≤ √(F / Y.μ t) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hμ]; linarith)
  have n2 : ‖Y.j.emb q - Y.j.emb v‖ ≤ √(F / Λ) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hΛ0]; linarith)
  have n3 : ‖q - v‖ ≤ D := (norm_sub_le _ _).trans (by rw [hD]; linarith)
  have b1 := h Λ hΛ0
  rw [← hv] at b1
  have b2 : (⟪q, Y.M t v⟫_ℂ).re = Λ * (‖Y.j.emb q‖ ^ 2 - (⟪Y.j.emb v, Y.j.emb q⟫_ℂ).re) := by
    have h5 := congrArg Complex.re (Y.sm_eq hΛ0.le t (Y.j.emb q) q)
    rw [← hv, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re] at h5
    rw [h5, ← inner_conj_symm (Y.j.emb q) (Y.j.emb v), Complex.conj_re]
    congr 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have b3 : F - (⟪q, Y.M t v⟫_ℂ).re = (⟪Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y, q - v⟫_ℂ).re + (⟪y, Y.j.emb q - Y.j.emb v⟫_ℂ).re := by
    rw [hF, ← Complex.add_re, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub, sub_add_cancel, inner_sub_right, Y.M_symm, Y.M_symm, Complex.sub_re]
  have b4 : (⟪Y.M t q - ContinuousLinearMap.adjoint Y.j.emb y, q - v⟫_ℂ).re ≤ η / 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul hy.le n3 (norm_nonneg _) (by positivity)).trans ?_))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have b5 : (⟪y, Y.j.emb q - Y.j.emb v⟫_ℂ).re ≤ η / 2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left n2 (norm_nonneg _)).trans hΛ))
  linarith

/-- **Where the coupling falls and its form is nonnegative, the form of a solution falls.** -/
theorem IsSol.form_falls {q : ℝ → Q} (hq : Y.IsSol q) (hB : ∀ v, 0 ≤ (⟪v, Y.B v⟫_ℂ).re) (hε : ∀ t, Y.ε' t ≤ 0) {s t : ℝ} (hst : s ≤ t) (hn : ‖Y.j.emb (q t)‖ = ‖Y.j.emb (q s)‖) :
    (⟪q t, Y.M t (q t)⟫_ℂ).re ≤ (⟪q s, Y.M s (q s)⟫_ℂ).re := by
  refine form_le_of_means fun Λ hΛ => ?_
  have hd : ∀ τ, HasDerivAt (fun s => Λ * (⟪Y.j.emb (Y.sm Λ s (Y.j.emb (q s))), Y.j.emb (q s)⟫_ℂ).re) (-(Y.ε' τ * (⟪Y.sm Λ τ (Y.j.emb (q τ)), Y.B (Y.sm Λ τ (Y.j.emb (q τ)))⟫_ℂ).re)) τ := fun τ =>
    (hq.solOn (τ - 1) (τ + 1)).hasDerivAt_mean hΛ.le ⟨by linarith, by linarith⟩
  have hm : Monotone fun s => Λ * (⟪Y.j.emb (Y.sm Λ s (Y.j.emb (q s))), Y.j.emb (q s)⟫_ℂ).re :=
    monotone_of_deriv_nonneg (fun τ => (hd τ).differentiableAt) fun τ => by rw [(hd τ).deriv]; exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hε τ) (hB _))
  have h1 := hm hst
  beta_reduce at h1
  -- at the start
  obtain ⟨v, hv⟩ : ∃ v, v = Y.sm Λ s (Y.j.emb (q s)) := ⟨_, rfl⟩
  have a1 := Y.sm_form hΛ.le s (q s)
  rw [← hv] at a1 h1
  have a2 := congrArg Complex.re (Y.sm_eq hΛ.le s (Y.j.emb (q s)) v)
  rw [← hv, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re] at a2
  have a3 := norm_sub_sq (𝕜 := ℂ) (Y.j.emb (q s)) (Y.j.emb v)
  have a4 : (⟪Y.j.emb v, Y.j.emb v⟫_ℂ).re = ‖Y.j.emb v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have a5 : RCLike.re ⟪Y.j.emb (q s), Y.j.emb v⟫_ℂ = (⟪Y.j.emb v, Y.j.emb (q s)⟫_ℂ).re := by rw [← inner_conj_symm]; exact Complex.conj_re _
  rw [a5] at a3
  rw [a4] at a2
  rw [a2, a3] at a1
  rw [hn, mul_sub]
  linarith

end FSys

end RH.GravityLaw.FormFlow

namespace RH.GravityLaw.UnfoldedOnly

open Set Filter RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace

/-- **The energy falls along the evolution**: a state of finite energy has at most this energy at all later times. -/
def Falls (ħ : ℝ) (n : ℕ) (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) : Prop :=
  ∀ s t, s ≤ t → ∀ q₀ : QU n 1, ∃ q : QU n 1, embU n 1 q = V t s (embU n 1 q₀) ∧ en (epl ħ t) q ≤ en (epl ħ s) q₀

/-- **The lattice relabelled together has an evolution along which the energy falls.** -/
theorem exists_falling_flow {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (n : ℕ) : ∃ V, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V ∧ Falls ħ n V := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = sysU hL hħ n := ⟨_, rfl⟩
  refine ⟨Join.V (sysU hL hħ n).unique (sysU hL hħ n).exists_sol, HeckeUnfolded.isUnfoldedFlow_V _ _ _ _, fun s t hst q₀ => ?_⟩
  have h1 := Join.sol_isSol (sysU hL hħ n).exists_sol s q₀
  have h2 := Join.norm_sol (sysU hL hħ n).unique (sysU hL hħ n).exists_sol s q₀ t
  have h3 := Join.sol_start (sysU hL hħ n).exists_sol s q₀
  have h4 := h1.form_falls (fun v => by rw [sysU_B]; exact Finset.sum_nonneg fun _ _ => by positivity) (fun t => by
    show -2 * epl ħ t ≤ 0
    linarith [epl_pos hħ t]) hst (by rw [h3]; exact h2)
  rw [h3, sysU_self, sysU_self] at h4
  have h5 : ‖embU n 1 (Join.sol (sysU hL hħ n).exists_sol s q₀ t)‖ = ‖embU n 1 q₀‖ := h2
  rw [h5] at h4
  refine ⟨Join.phase (sysU hL hħ n) t s • Join.sol (sysU hL hħ n).exists_sol s q₀ t, ?_, ?_⟩
  · rw [map_smul, Join.V_apply]
    congr 1
    exact (Join.U_emb (sysU hL hħ n).unique (sysU hL hħ n).exists_sol t s q₀).symm
  · have h6 : ∀ (c : ℂ) (u : QU n 1), ‖c‖ = 1 → en (epl ħ t) (c • u) = en (epl ħ t) u := fun c u h => by simp only [en, map_smul, norm_smul, h, one_mul]
    rw [h6 _ _ (Join.norm_phase _ _)]
    linarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.FormFlow.FSys.IsSol.form_falls
#print axioms RH.GravityLaw.UnfoldedOnly.exists_falling_flow
