import Vendor.Whole.Dec31.UnfoldedOnly.Law
import Vendor.Whole.Dec24.GravityLaw.FormFlow.Flow

/-!
# The current and the position along the evolution

Tenth file of the second half of Root II on the unfolded lattice.

* **`sol_of_flow`**: states of bounded energy carried by any evolution of the lattice are, up to a phase, a solution in the form domain.
* `cu`: the current at the point `j`, `Im ⟪θu, D u⟫`. **`hasDerivAt_cu`**: along the smoothed states `ħ` times the current has the derivative `κ(−ε ∫ (k·∇_jV)|θu|² − 2 Re⟪D u, cm u⟫) − 2ħ Im ⟪θp, D u⟫`.
* **`hasDerivAt_ps`**: the mean of a function `φ` that a common relabelling does not change has the derivative `(2κ/ħ) ∑ Im ⟪∇φ u, ∇u⟫ − 2 Re ⟪p, φu⟫`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ}

theorem frm_conj (ε : ℝ) (u v : QU n 1) : conj (frm ε u v) = frm ε v u := by
  simp only [frm, map_add, map_mul, map_sum, inner_conj_symm, Complex.conj_ofReal]

/-! ## 1. The states as a solution in the form domain -/

/-- **States of bounded energy carried by an evolution are, up to a phase, a solution in the form domain.** -/
theorem sol_of_flow {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {x : HU n} (hx : ‖x‖ = 1) {a b E : ℝ}
    (hE : ∀ t ∈ Icc a b, ∃ q : QU n 1, embU n 1 q = V t 0 x ∧ kap L ħ n * en (epl ħ t) q ≤ E) :
    ∃ (q : ℝ → QU n 1) (c : ℝ → ℂ), (sysU hL hħ n).SolOn q a b ∧ (∀ t, ‖c t‖ = 1) ∧ ∀ t ∈ Icc a b, embU n 1 (q t) = c t • V t 0 x ∧ kap L ħ n * en (epl ħ t) (q t) ≤ E := by
  classical
  have hk := kap_pos hL hħ n
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun t => conj (Join.phase (sysU hL hħ n) t 0) := ⟨_, rfl⟩
  have hc1 : ∀ t, ‖c t‖ = 1 := fun t => by rw [hc]; exact (Complex.norm_conj _).trans (Join.norm_phase _ _)
  choose! q0 hq0 using hE
  have hen : ∀ (ε : ℝ) (c : ℂ) (u : QU n 1), ‖c‖ = 1 → en ε (c • u) = en ε u := fun ε c u h1 => by
    simp only [en, map_smul, norm_smul, h1, one_mul]
  refine ⟨fun t => c t • q0 t, c, ?_, hc1, fun t ht => ⟨by rw [map_smul, (hq0 t ht).1], by rw [hen _ _ _ (hc1 t)]; exact (hq0 t ht).2⟩⟩
  have hE0 : ∀ t ∈ Icc a b, 0 ≤ E := fun t ht => (mul_nonneg hk.le (en_nonneg (epl_pos hħ t).le _)).trans (hq0 t ht).2
  -- a bound in the form domain
  have hbd : ∀ t ∈ Ioo a b, ‖c t • q0 t‖ ≤ √(1 + E / kap L ħ n * (1 + 1 / epl ħ b)) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    have h0 := hE0 t ht'
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_smul, hc1, one_mul, norm_parts, (hq0 t ht').1, LinearIsometryEquiv.norm_map, hx]
    have h1 : en (epl ħ t) (q0 t) ≤ E / kap L ħ n := (le_div_iff₀' hk).2 (hq0 t ht').2
    have h2 : epl ħ b ≤ epl ħ t := by
      unfold epl
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [ht.2])) (by positivity)
    have h3 := epl_pos hħ b
    rw [en] at h1
    have g1 := grad_nonneg (q0 t)
    have g2 : 0 ≤ ∑ i, ‖gapC n i (q0 t)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have g3 : ∑ i, ‖gapC n i (q0 t)‖ ^ 2 ≤ E / kap L ħ n * (1 / epl ħ b) := by
      rw [mul_one_div, le_div_iff₀ h3]
      have := mul_le_mul_of_nonneg_right h2 g2
      linarith
    have g4 : 0 ≤ epl ħ t * ∑ i, ‖gapC n i (q0 t)‖ ^ 2 := mul_nonneg (epl_pos hħ t).le g2
    linarith
  refine FSys.solOn_of_dense hbd (e := fun F : CoreU (n + 1) => toQU 1 F) (dense_toQU 1) fun F t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨h, h1⟩ := hV.schrodinger 0 x F t
  obtain ⟨h0, e⟩ := hamU_core (eps_nonneg (gRen (fun _ _ => 1) ħ) n t) F
  rw [e, rate_eq hħ hL] at h1
  have h2 : HasDerivAt c (conj (Join.phase (sysU hL hħ n) t 0 * (((ħ * dens₀ L n * (1 + botU n (eps (gRen (fun _ _ => 1) ħ) n t)) : ℝ) : ℂ) * Complex.I))) t := by
    have h3 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (Join.hasDerivAt_phase (Y := sysU hL hħ n) 0 t)
    rw [sysU_r] at h3
    rw [hc]; exact h3
  have hct : conj (Join.phase (sysU hL hħ n) t 0) = c t := by rw [hc]
  have h4 := h2.mul h1
  have e1 : ⟪toQU 1 F, (sysU hL hħ n).M t (c t • q0 t)⟫_ℂ = c t * (⟪stU F, V t 0 x⟫_ℂ + ⟪hvU (epl ħ t) F, V t 0 x⟫_ℂ) := by
    rw [sysU_form, ← frm_conj, frm_core, inner_conj_symm, embU_toQU, map_smul, (hq0 t ht').1, inner_smul_right, inner_smul_right]; ring
  have hev : (fun τ => ⟪(sysU hL hħ n).j.emb (toQU 1 F), (sysU hL hħ n).j.emb (c τ • q0 τ)⟫_ℂ) =ᶠ[𝓝 t] fun τ => c τ * ⟪stU F, V τ 0 x⟫_ℂ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    show ⟪stU F, embU n 1 (c τ • q0 τ)⟫_ℂ = _
    rw [map_smul, (hq0 τ (Ioo_subset_Icc_self hτ)).1, inner_smul_right]
  refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [e1, sysU_r, map_mul, hct, eps_eq hħ, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-! ## 2. The derivative of the smoothed states -/

/-- The derivative of the smoothed state, as a state. -/
theorem smd_eq {μ : ℝ} (t : ℝ) (q : QU n 1) :
    FSys.smd (sysU hL hħ n) (μ / kap L ħ n) t q = (-Complex.I * ((μ / ħ : ℝ) : ℂ)) • (q - smU hL hħ μ t (embU n 1 q)) - dsU hL hħ μ t (smU hL hħ μ t (embU n 1 q)) := by
  have hd := dens_pos hL n
  have e : -Complex.I * (((sysU hL hħ n).r t : ℝ) : ℂ) * ((μ / kap L ħ n : ℝ) : ℂ) = -Complex.I * ((μ / ħ : ℝ) : ℂ) := by
    rw [sysU_r, mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [kap]; field_simp
  rw [FSys.smd, e]; rfl

section law

variable {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C) (j : Fin (n + 1)) {B : ℝ} (h : Inv (tg j (siteU (N := n) χ j)) B)

/-- **The current at the point `j`.** -/
def cu (u : QU n 1) : ℝ := (⟪embU n 1 (h.mulQ u), hc.DU j u⟫_ℂ).im

/-- The current as a Hermitian form. -/
def cuK : QU n 1 →L[ℂ] QU n 1 := (-(Complex.I / 2)) • (ContinuousLinearMap.adjoint (embU n 1 ∘L h.mulQ) ∘L hc.DU j - ContinuousLinearMap.adjoint (hc.DU j) ∘L (embU n 1 ∘L h.mulQ))

theorem inner_cuK (a b : QU n 1) : ⟪a, cuK hc j h b⟫_ℂ = -(Complex.I / 2) * (⟪embU n 1 (h.mulQ a), hc.DU j b⟫_ℂ - ⟪hc.DU j a, embU n 1 (h.mulQ b)⟫_ℂ) := by
  rw [cuK, smul_apply, inner_smul_right, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem cuK_symm (a b : QU n 1) : ⟪cuK hc j h a, b⟫_ℂ = ⟪a, cuK hc j h b⟫_ℂ := by
  have k := inner_conj_symm (𝕜 := ℂ) (cuK hc j h a) b
  rw [← k, inner_cuK, inner_cuK]
  simp only [map_mul, map_sub, map_neg, map_div₀, inner_conj_symm, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem cuK_self (u : QU n 1) : (⟪u, cuK hc j h u⟫_ℂ).re = cu hc j h u := by
  rw [inner_cuK, cu, ← inner_conj_symm (hc.DU j u)]
  generalize ⟪embU n 1 (h.mulQ u), hc.DU j u⟫_ℂ = z
  simp [Complex.div_re, Complex.div_im]
  ring

theorem cuK_re (a b : QU n 1) : (⟪a, cuK hc j h b⟫_ℂ).re = (⟪embU n 1 (h.mulQ a), hc.DU j b⟫_ℂ).im := by
  rw [inner_cuK, DU_anti hc j h]
  generalize ⟪embU n 1 (h.mulQ a), hc.DU j b⟫_ℂ = z
  simp [Complex.div_re, Complex.div_im]
  ring

/-- **The derivative of the current along the smoothed states.** -/
theorem hasDerivAt_cu {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ħ * cu hc j h (smU hL hħ μ s (embU n 1 (q s))))
      (kap L ħ n * (-(epl ħ t * wq (hc.wD j) _ (wD_le hc j) (h.mulQ (smU hL hħ μ t (embU n 1 (q t))))) - 2 * (⟪hc.DU j (smU hL hħ μ t (embU n 1 (q t))), h.cm h' (smU hL hħ μ t (embU n 1 (q t)))⟫_ℂ).re) -
        2 * ħ * (⟪embU n 1 (h.mulQ (dsU hL hħ μ t (smU hL hħ μ t (embU n 1 (q t))))), hc.DU j (smU hL hħ μ t (embU n 1 (q t)))⟫_ℂ).im) t := by
  have hk := kap_pos hL hħ n
  have h1 := (hq.hasDerivAt_quad (Λ := μ / kap L ħ n) (by positivity) ht (cuK hc j h) (cuK_symm hc j h)).const_mul ħ
  have e0 : ∀ s, ħ * cu hc j h (smU hL hħ μ s (embU n 1 (q s))) = ħ * (⟪(sysU hL hħ n).sm (μ / kap L ħ n) s ((sysU hL hħ n).j.emb (q s)), cuK hc j h ((sysU hL hħ n).sm (μ / kap L ħ n) s ((sysU hL hħ n).j.emb (q s)))⟫_ℂ).re := fun s => by
    rw [← cuK_self]; rfl
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall e0)).congr_deriv ?_
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 (q t)) := ⟨_, rfl⟩
  have e1 : (sysU hL hħ n).sm (μ / kap L ħ n) t ((sysU hL hħ n).j.emb (q t)) = u := by rw [hu]; rfl
  rw [e1, smd_eq, ← hu, cuK_re]
  -- the law
  obtain ⟨y, hy⟩ : ∃ y, y = embU n 1 (q t) := ⟨_, rfl⟩
  have h2 : ∀ w, frm (epl ħ t) w u = ⟪embU n 1 w, ((μ / kap L ħ n : ℝ) : ℂ) • (y - embU n 1 u) - embU n 1 u⟫_ℂ := fun w => by
    have h3 := smU_eq hL hħ hμ t y w
    rw [hy, ← hu] at h3
    rw [hy, inner_sub_right, inner_smul_right]
    have hk' : (kap L ħ n : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    linear_combination h3
  have h4 := law hc j h h' (epl_pos hħ t).le h2
  have h5 : (⟪hc.DU j u, embU n 1 (h.mulQ u)⟫_ℂ).re = 0 := by
    have k := DU_anti hc j h u u
    have k2 := congrArg Complex.re k
    rw [Complex.neg_re, ← inner_conj_symm (embU n 1 (h.mulQ u)), Complex.conj_re] at k2
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪hc.DU j u, bmul h.fn B h.fn_le (y - embU n 1 u)⟫_ℂ := ⟨_, rfl⟩
  have h6 : 2 * (μ / kap L ħ n * z.re) + 2 * (⟪hc.DU j u, h.cm h' u⟫_ℂ).re = -(epl ħ t * wq (hc.wD j) _ (wD_le hc j) (h.mulQ u)) := by
    rw [← h4, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right, ← hz, ← h.mulQ_none u, Complex.add_re, Complex.sub_re, h5, Complex.re_ofReal_mul]; ring
  have h7 : ⟪embU n 1 (h.mulQ ((-Complex.I * ((μ / ħ : ℝ) : ℂ)) • (q t - u) - dsU hL hħ μ t u)), hc.DU j u⟫_ℂ = Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z - ⟪embU n 1 (h.mulQ (dsU hL hħ μ t u)), hc.DU j u⟫_ℂ := by
    rw [map_sub, map_sub, inner_sub_left, map_smul, map_smul, inner_smul_left, hz, inner_conj_symm, h.mulQ_none (q t - u), map_sub, ← hy]
    simp
  have h8 : (Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z).im = μ / ħ * z.re := by simp
  rw [h7, Complex.sub_im, h8]
  have h9 : 2 * (μ * z.re) = kap L ħ n * (-(epl ħ t * wq (hc.wD j) _ (wD_le hc j) (h.mulQ u)) - 2 * (⟪hc.DU j u, h.cm h' u⟫_ℂ).re) := by
    rw [← h6]; field_simp; ring
  rw [← h9]; field_simp

end law

/-! ## 3. The mean of a function -/

section mean

variable {φ : Cf n → ℝ} {B : ℝ} (h : Inv φ B)

/-- The mean of a function in a state. -/
def ps (u : QU n 1) : ℝ := (⟪embU n 1 u, bmul h.fn B h.fn_le (embU n 1 u)⟫_ℂ).re

/-- **The derivative of the mean of a function along the smoothed states.** -/
theorem hasDerivAt_ps {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ps h (smU hL hħ μ s (embU n 1 (q s))))
      (2 * kap L ħ n / ħ * (∑ i, ∑ b, ⟪bmul (h.gr i b) B (h.grad i b) (embU n 1 (smU hL hħ μ t (embU n 1 (q t)))), gradU i b (smU hL hħ μ t (embU n 1 (q t)))⟫_ℂ).im -
        2 * (⟪embU n 1 (dsU hL hħ μ t (smU hL hħ μ t (embU n 1 (q t)))), bmul h.fn B h.fn_le (embU n 1 (smU hL hħ μ t (embU n 1 (q t))))⟫_ℂ).re) t := by
  have hk := kap_pos hL hħ n
  obtain ⟨Kp, hKp⟩ : ∃ Kp : QU n 1 →L[ℂ] QU n 1, Kp = ContinuousLinearMap.adjoint (embU n 1) ∘L bmul h.fn B h.fn_le ∘L embU n 1 := ⟨_, rfl⟩
  have iK : ∀ a b, ⟪a, Kp b⟫_ℂ = ⟪embU n 1 a, bmul h.fn B h.fn_le (embU n 1 b)⟫_ℂ := fun a b => by
    rw [hKp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  have sK : ∀ a b, ⟪Kp a, b⟫_ℂ = ⟪a, Kp b⟫_ℂ := fun a b => by
    have k := inner_conj_symm (𝕜 := ℂ) (Kp a) b
    rw [← k, iK, iK, inner_conj_symm, bmul_symm _ _ h.fn_real]
  have h1 := hq.hasDerivAt_quad (Λ := μ / kap L ħ n) (by positivity) ht Kp sK
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · show ps h _ = (⟪smU hL hħ μ s (embU n 1 (q s)), Kp (smU hL hħ μ s (embU n 1 (q s)))⟫_ℂ).re
    rw [iK]; rfl
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 (q t)) := ⟨_, rfl⟩
  have e1 : (sysU hL hħ n).sm (μ / kap L ħ n) t ((sysU hL hħ n).j.emb (q t)) = u := by rw [hu]; rfl
  rw [e1, smd_eq, ← hu, iK]
  have h2 := smU_eq hL hħ hμ t (embU n 1 (q t)) (h.mulQ u)
  rw [← hu, h.mulQ_none] at h2
  have h3 := congrArg Complex.im h2
  have h4 : (⟪bmul h.fn B h.fn_le (embU n 1 u), embU n 1 u⟫_ℂ).im = 0 := by
    have := bmul_symm h.fn h.fn_le h.fn_real (embU n 1 u) (embU n 1 u)
    rw [← inner_conj_symm (embU n 1 u)] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.add_im, h4, zero_add, frm_im] at h3
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪bmul h.fn B h.fn_le (embU n 1 u), embU n 1 (q t) - embU n 1 u⟫_ℂ := ⟨_, rfl⟩
  rw [← hz] at h3
  have h5 : ⟪embU n 1 ((-Complex.I * ((μ / ħ : ℝ) : ℂ)) • (q t - u) - dsU hL hħ μ t u), bmul h.fn B h.fn_le (embU n 1 u)⟫_ℂ = Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z - ⟪embU n 1 (dsU hL hħ μ t u), bmul h.fn B h.fn_le (embU n 1 u)⟫_ℂ := by
    rw [map_sub, inner_sub_left, map_smul, inner_smul_left, hz, inner_conj_symm, map_sub]
    simp
  have h6 : (Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z).re = μ / ħ * z.im := by simp
  rw [h5, Complex.sub_re, h6, div_mul_eq_mul_div μ ħ, ← h3]
  ring

end mean

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.sol_of_flow
#print axioms RH.GravityLaw.UnfoldedOnly.hasDerivAt_cu
#print axioms RH.GravityLaw.UnfoldedOnly.hasDerivAt_ps
