import Vendor.Whole.Dec29.DeuringCount.Compare

/-!
# Isomorphic lifts at the one place come from one `𝔽_p`-class

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

* `pullback_mem_rationalHomSet`: a map rational over `κ(V)` between `W₁^φ` and `W₂^φ`, read back through `φ`, is
  rational over `𝔽̄_p`;
* **`descent`**: a `κ(V)`-isomorphism `E₂^φ ≃ E₁^φ` of points, rational both ways, intertwining `(π + n)^φ` on both
  sides, read back on `𝔽̄_p`, commutes with the Frobenius of `𝔽̄_p` over `𝔽_p`, so FLT's `mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul` makes it
  and its inverse rational over `𝔽_p`, and FLT's `exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet` gives a
  change of variables over `𝔽_p`;
* **`cls_eq_of_liftIso`**: two classes of trace `t` whose lifts at the one place are `Ω`-isomorphic compatibly with
  `β'` are equal (`compare_core`, `descent`, `exists_smul_eq_iff_variableChange`). This is the injectivity half of
  Deuring's correspondence, from the one place.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve IsLocalRing RH.LefschetzTau RH.WeilES MulAction
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (mapEquiv mapEquiv_apply mapEquiv_some mapEquiv_symm_some conj conj_apply conj_apply_apply evalEvalBC_self)
open Polynomial
open scoped Polynomial.Bivariate

open scoped Classical

namespace RH.DeuringCount

/-- **Rational over `κ` between `W₁^φ` and `W₂^φ`, read back through `φ`, is rational over `k`.** -/
theorem pullback_mem_rationalHomSet {k κ : Type} [Field k] [Field κ] [DecidableEq k] [DecidableEq κ] (φ : k ≃+* κ)
    (W₁ W₂ : WeierstrassCurve k)
    {u : (W₁.map φ.toRingHom).toAffine.Point →+ (W₂.map φ.toRingHom).toAffine.Point}
    (hu : u ∈ rationalHomSet κ (W₁.map φ.toRingHom) (W₂.map φ.toRingHom)) :
    ((mapEquiv φ W₂).symm.toAddMonoidHom.comp (u.comp (mapEquiv φ W₁).toAddMonoidHom)) ∈ rationalHomSet k W₁ W₂ := by
  rcases hu with h0 | ⟨nX, dX, nY, dY, B, hB, hrep⟩
  · left
    subst h0
    ext P
    change (mapEquiv φ W₂).symm ((0 : _ →+ _) (mapEquiv φ W₁ P)) = 0
    rw [AddMonoidHom.zero_apply, map_zero]
  · right
    refine ⟨nX.map (mapRingHom φ.symm.toRingHom), dX.map (mapRingHom φ.symm.toRingHom),
      nY.map (mapRingHom φ.symm.toRingHom), dY.map (mapRingHom φ.symm.toRingHom), φ.symm '' B, hB.image _, ?_⟩
    intro x y h hx
    have h' : (W₁.map φ.toRingHom).toAffine.Nonsingular (φ x) (φ y) :=
      (W₁.toAffine.map_nonsingular φ.toRingHom.injective x y).mpr h
    have hxB : φ x ∉ B := fun hmem => hx ⟨_, hmem, by simp⟩
    obtain ⟨hdX, hdY, h'', hu'⟩ := hrep (φ x) (φ y) h' hxB
    have hev : ∀ q : κ[X][Y], WeierstrassCurve.evalEvalBC k (q.map (mapRingHom φ.symm.toRingHom)) x y =
        φ.symm (WeierstrassCurve.evalEvalBC κ q (φ x) (φ y)) := by
      intro q
      rw [evalEvalBC_self, evalEvalBC_self]
      conv_lhs => rw [show x = φ.symm.toRingHom (φ x) by simp, show y = φ.symm.toRingHom (φ y) by simp]
      rw [Polynomial.map_mapRingHom_evalEval]
      rfl
    refine ⟨by rw [hev]; exact (map_ne_zero φ.symm).mpr hdX, by rw [hev]; exact (map_ne_zero φ.symm).mpr hdY, ?_⟩
    obtain ⟨h₃, e₃⟩ := mapEquiv_symm_some φ W₂ h''
    have h₀ : W₁.toAffine.Nonsingular x y := h
    have key : (mapEquiv φ W₂).symm (u (mapEquiv φ W₁ (@Affine.Point.some _ _ W₁.toAffine x y h₀))) =
        .some (φ.symm (WeierstrassCurve.evalEvalBC κ nX (φ x) (φ y) /
            WeierstrassCurve.evalEvalBC κ dX (φ x) (φ y)))
          (φ.symm (WeierstrassCurve.evalEvalBC κ nY (φ x) (φ y) / WeierstrassCurve.evalEvalBC κ dY (φ x) (φ y))) h₃ := by
      rw [mapEquiv_some]
      erw [hu', e₃]
    have hx₂ : φ.symm (WeierstrassCurve.evalEvalBC κ nX (φ x) (φ y) / WeierstrassCurve.evalEvalBC κ dX (φ x) (φ y)) =
        WeierstrassCurve.evalEvalBC k (nX.map (mapRingHom φ.symm.toRingHom)) x y /
          WeierstrassCurve.evalEvalBC k (dX.map (mapRingHom φ.symm.toRingHom)) x y := by
      rw [map_div₀, hev, hev]
    have hy₂ : φ.symm (WeierstrassCurve.evalEvalBC κ nY (φ x) (φ y) / WeierstrassCurve.evalEvalBC κ dY (φ x) (φ y)) =
        WeierstrassCurve.evalEvalBC k (nY.map (mapRingHom φ.symm.toRingHom)) x y /
          WeierstrassCurve.evalEvalBC k (dY.map (mapRingHom φ.symm.toRingHom)) x y := by
      rw [map_div₀, hev, hev]
    have h₄ : W₂.toAffine.Nonsingular
        (WeierstrassCurve.evalEvalBC k (nX.map (mapRingHom φ.symm.toRingHom)) x y /
          WeierstrassCurve.evalEvalBC k (dX.map (mapRingHom φ.symm.toRingHom)) x y)
        (WeierstrassCurve.evalEvalBC k (nY.map (mapRingHom φ.symm.toRingHom)) x y /
          WeierstrassCurve.evalEvalBC k (dY.map (mapRingHom φ.symm.toRingHom)) x y) := by
      rw [← hx₂, ← hy₂]; exact h₃
    exact ⟨h₄, key.trans (pt_congr hx₂ hy₂)⟩

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Frobenius of `𝔽̄_p` over `𝔽_p`. -/
abbrev frobK : kbar p ≃ₐ[ZMod p] kbar p := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (kbar p)

theorem frobK_smul (W : WeierstrassCurve (ZMod p)) (P : (W.baseChange (kbar p)).toAffine.Point) :
    frobK p • P = Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom (ZMod p) (kbar p)) P := by
  rw [WeierstrassCurve.Affine.Point.algEquiv_smul_def]
  congr 1

/-- **Descent to `𝔽_p`.** -/
theorem descent (h5 : 5 ≤ p) (x₁ x₂ : Model p) (n : ℤ)
    (u : (((curve p x₂).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point ≃+
      (((curve p x₁).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point)
    (hu : u.toAddMonoidHom ∈ rationalHomSet (kappa p) (((curve p x₂).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curve p x₁).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hu' : u.symm.toAddMonoidHom ∈ rationalHomSet (kappa p)
      (((curve p x₁).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curve p x₂).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hcomm : ∀ P, betaRes (frobShift p x₁ n) (u P) = u (betaRes (frobShift p x₂ n) P)) :
    ∃ C : VariableChange (ZMod p), C • curve p x₂ = curve p x₁ := by
  haveI := isElliptic_curve p h5 x₁
  haveI := isElliptic_curve p h5 x₂
  set e₁ := mapEquiv (place p).φ ((curve p x₁).baseChange (kbar p))
  set e₂ := mapEquiv (place p).φ ((curve p x₂).baseChange (kbar p))
  set uk := (e₂.trans u).trans e₁.symm with huk
  have hk : uk.toAddMonoidHom ∈ rationalHomSet (kbar p) ((curve p x₂).baseChange (kbar p))
      ((curve p x₁).baseChange (kbar p)) := pullback_mem_rationalHomSet (place p).φ _ _ hu
  have hk' : uk.symm.toAddMonoidHom ∈ rationalHomSet (kbar p) ((curve p x₁).baseChange (kbar p))
      ((curve p x₂).baseChange (kbar p)) := pullback_mem_rationalHomSet (place p).φ _ _ hu'
  -- `uk` intertwines `π + n`
  have hβ : ∀ Q, uk (frobShift p x₂ n Q) = frobShift p x₁ n (uk Q) := by
    intro Q
    have h := hcomm (e₂ Q)
    unfold betaRes at h
    rw [conj_apply_apply, conj_apply] at h
    simp only [huk, AddEquiv.trans_apply]
    rw [← h, AddEquiv.symm_apply_apply]
  -- so `uk` commutes with Frobenius
  have hπ : ∀ Q, uk (frobK p • Q) = frobK p • uk Q := by
    intro Q
    have h := hβ Q
    rw [frobK_smul, frobK_smul]
    simp only [frobShift, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_add,
      map_zsmul] at h
    change uk (Affine.Point.map (W' := curve p x₂) (FiniteField.frobeniusAlgHom (ZMod p) (kbar p)) Q) + n • uk Q =
      Affine.Point.map (W' := curve p x₁) (FiniteField.frobeniusAlgHom (ZMod p) (kbar p)) (uk Q) + n • uk Q at h
    exact add_right_cancel h
  have hπ' : ∀ Q, uk.symm (frobK p • Q) = frobK p • uk.symm Q := by
    intro Q
    apply uk.injective
    rw [AddEquiv.apply_symm_apply, hπ, AddEquiv.apply_symm_apply]
  have hσ : ∀ x : kbar p, frobK p x = x ^ Fintype.card (ZMod p) := by
    intro x; simp [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  have r1 := WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul
    (curve p x₂) (curve p x₁) (frobK p) hσ (β := uk.toAddMonoidHom) hk (fun P => hπ P)
  have r2 := WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul
    (curve p x₁) (curve p x₂) (frobK p) hσ (β := uk.symm.toAddMonoidHom) hk' (fun P => hπ' P)
  exact WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet (kbar p) (curve p x₂)
    (curve p x₁) _ r1 _ r2 (by ext P; simp) (by ext P; simp)

/-- **Two classes whose lifts at the one place are isomorphic compatibly with `β'` are equal.** -/
theorem cls_eq_of_liftIso (h5 : 5 ≤ p) {t : ℤ} (ω₁ ω₂ : Cls p)
    (L₁ : LiftAt p ((curve p ω₁.out).baseChange (kbar p)) (frobShift p ω₁.out (nOf p t)))
    (L₂ : LiftAt p ((curve p ω₂.out).baseChange (kbar p)) (frobShift p ω₂.out (nOf p t)))
    (γ : VariableChange (Omega p))
    (hγ : γ • L₁.E'.map (place p).V.subtype = L₂.E'.map (place p).V.subtype)
    (hcomm : ∀ Q, Affine.Point.equivOfVariableChangeEq hγ (L₂.β Q) =
      L₁.β (Affine.Point.equivOfVariableChangeEq hγ Q)) :
    ω₁ = ω₂ := by
  haveI := isElliptic_curve p h5 ω₁.out
  haveI := isElliptic_curve p h5 ω₂.out
  obtain ⟨u, hu, hu', hcu⟩ := compare_core h5 L₁ L₂ γ hγ hcomm
  obtain ⟨C, hC⟩ := descent p h5 ω₁.out ω₂.out (nOf p t) u hu hu' hcu
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff_variableChange p h5 ω₂.out ω₁.out).2 ⟨C, hC⟩
  rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂]
  exact Quotient.sound' ⟨g, hg⟩

end RH.DeuringCount
