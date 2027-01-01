import Vendor.Whole.Jan01.OnTheWall.LawW

/-!
# The current along a wall, along the evolution

Sixth file on universes that lie on a wall. `cw`: the current of the motion along the wall at the point `j`. **`hasDerivAt_cw`**: its derivative along the smoothed states, as `UnfoldedOnly.hasDerivAt_cu` in the table.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}
variable {χ χ₂ : ℂ → ℝ} {K K₂ K' : Set ℍ} {s₀ C : ℝ} (hc : Ct c σ D χ χ₂ K K₂ s₀ C K') (j : Fin (n + 1)) {B : ℝ} (h : Inv (fun z : Cf n => rt D χ (z j)) B)
variable {fk : Bool → C(Cf n, ℂ)} {Cc : ℝ} (hcc : ∀ b z, ‖fk b z‖ ≤ Cc) (hfe : ∀ (F : CoreU (n + 1)) z, xt D chi j (kV c χ j F.1) z = ∑ b, fk b z * DD (dir b) j (xt D chi j (VF χ j F.1)) z)

/-- **The current along the wall at the point `j`.** -/
def cw (u : QU n 1) : ℝ := (⟪embU n 1 (h.mulQ u), dU j h hcc u⟫_ℂ).im

/-- The current as a Hermitian form. -/
def cwK : QU n 1 →L[ℂ] QU n 1 := (-(Complex.I / 2)) • (ContinuousLinearMap.adjoint (embU n 1 ∘L h.mulQ) ∘L dU j h hcc - ContinuousLinearMap.adjoint (dU j h hcc) ∘L (embU n 1 ∘L h.mulQ))

theorem inner_cwK (a b : QU n 1) : ⟪a, cwK j h hcc b⟫_ℂ = -(Complex.I / 2) * (⟪embU n 1 (h.mulQ a), dU j h hcc b⟫_ℂ - ⟪dU j h hcc a, embU n 1 (h.mulQ b)⟫_ℂ) := by
  rw [cwK, smul_apply, inner_smul_right, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem cwK_symm (a b : QU n 1) : ⟪cwK j h hcc a, b⟫_ℂ = ⟪a, cwK j h hcc b⟫_ℂ := by
  have k := inner_conj_symm (𝕜 := ℂ) (cwK j h hcc a) b
  rw [← k, inner_cwK, inner_cwK]
  simp only [map_mul, map_sub, map_neg, map_div₀, inner_conj_symm, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem cwK_self (u : QU n 1) : (⟪u, cwK j h hcc u⟫_ℂ).re = cw j h hcc u := by
  rw [inner_cwK, cw, ← inner_conj_symm (dU j h hcc u)]
  generalize ⟪embU n 1 (h.mulQ u), dU j h hcc u⟫_ℂ = z
  simp
  ring

include hc hfe

theorem cwK_re (a b : QU n 1) : (⟪a, cwK j h hcc b⟫_ℂ).re = (⟪embU n 1 (h.mulQ a), dU j h hcc b⟫_ℂ).im := by
  rw [inner_cwK, dU_anti hc j h hcc hfe]
  generalize ⟪embU n 1 (h.mulQ a), dU j h hcc b⟫_ℂ = z
  simp
  ring

/-- **The derivative of the current along the smoothed states.** -/
theorem hasDerivAt_cw {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') {q : ℝ → QU n 1} {a b : ℝ} (hq : (sysU hL hħ n).SolOn q a b) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ħ * cw j h hcc (smU hL hħ μ s (embU n 1 (q s))))
      (kap L ħ n * (-(epl ħ t * wq (wV hc j) _ (wV_le hc j) (h.mulQ (smU hL hħ μ t (embU n 1 (q t))))) - 2 * (⟪dU j h hcc (smU hL hħ μ t (embU n 1 (q t))), h.cm h' (smU hL hħ μ t (embU n 1 (q t)))⟫_ℂ).re) -
        2 * ħ * (⟪embU n 1 (h.mulQ (dsU hL hħ μ t (smU hL hħ μ t (embU n 1 (q t))))), dU j h hcc (smU hL hħ μ t (embU n 1 (q t)))⟫_ℂ).im) t := by
  have hk := kap_pos hL hħ n
  have h1 := (hq.hasDerivAt_quad (Λ := μ / kap L ħ n) (by positivity) ht (cwK j h hcc) (cwK_symm j h hcc)).const_mul ħ
  have e0 : ∀ s, ħ * cw j h hcc (smU hL hħ μ s (embU n 1 (q s))) = ħ * (⟪(sysU hL hħ n).sm (μ / kap L ħ n) s ((sysU hL hħ n).j.emb (q s)), cwK j h hcc ((sysU hL hħ n).sm (μ / kap L ħ n) s ((sysU hL hħ n).j.emb (q s)))⟫_ℂ).re := fun s => by
    rw [← cwK_self]; rfl
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall e0)).congr_deriv ?_
  obtain ⟨u, hu⟩ : ∃ u, u = smU hL hħ μ t (embU n 1 (q t)) := ⟨_, rfl⟩
  have e1 : (sysU hL hħ n).sm (μ / kap L ħ n) t ((sysU hL hħ n).j.emb (q t)) = u := by rw [hu]; rfl
  rw [e1, smd_eq, ← hu, cwK_re hc j h hcc hfe]
  obtain ⟨y, hy⟩ : ∃ y, y = embU n 1 (q t) := ⟨_, rfl⟩
  have h2 : ∀ w, frm (epl ħ t) w u = ⟪embU n 1 w, ((μ / kap L ħ n : ℝ) : ℂ) • (y - embU n 1 u) - embU n 1 u⟫_ℂ := fun w => by
    have h3 := smU_eq hL hħ hμ t y w
    rw [hy, ← hu] at h3
    rw [hy, inner_sub_right, inner_smul_right]
    have hk' : (kap L ħ n : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    linear_combination h3
  have h4 := lawW hc j h hcc hfe h' (epl_pos hħ t).le h2
  have h5 : (⟪dU j h hcc u, embU n 1 (h.mulQ u)⟫_ℂ).re = 0 := by
    have k := dU_anti hc j h hcc hfe u u
    have k2 := congrArg Complex.re k
    rw [Complex.neg_re, ← inner_conj_symm (embU n 1 (h.mulQ u)), Complex.conj_re] at k2
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪dU j h hcc u, bmul h.fn B h.fn_le (y - embU n 1 u)⟫_ℂ := ⟨_, rfl⟩
  have h6 : 2 * (μ / kap L ħ n * z.re) + 2 * (⟪dU j h hcc u, h.cm h' u⟫_ℂ).re = -(epl ħ t * wq (wV hc j) _ (wV_le hc j) (h.mulQ u)) := by
    rw [← h4, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right, ← hz, ← h.mulQ_none u, Complex.add_re, Complex.sub_re, h5, Complex.re_ofReal_mul]; ring
  have h7 : ⟪embU n 1 (h.mulQ ((-Complex.I * ((μ / ħ : ℝ) : ℂ)) • (q t - u) - dsU hL hħ μ t u)), dU j h hcc u⟫_ℂ = Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z - ⟪embU n 1 (h.mulQ (dsU hL hħ μ t u)), dU j h hcc u⟫_ℂ := by
    rw [map_sub, map_sub, inner_sub_left, map_smul, map_smul, inner_smul_left, hz, inner_conj_symm, h.mulQ_none (q t - u), map_sub, ← hy]
    simp
  have h8 : (Complex.I * ((μ / ħ : ℝ) : ℂ) * conj z).im = μ / ħ * z.re := by simp
  rw [h7, Complex.sub_im, h8]
  have h9 : 2 * (μ * z.re) = kap L ħ n * (-(epl ħ t * wq (wV hc j) _ (wV_le hc j) (h.mulQ u)) - 2 * (⟪dU j h hcc u, h.cm h' u⟫_ℂ).re) := by
    rw [← h6]; field_simp; ring
  rw [← h9]; field_simp

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.hasDerivAt_cw
