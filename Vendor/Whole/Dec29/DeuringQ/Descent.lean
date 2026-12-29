import Vendor.Whole.Dec29.DeuringQ.Lift

/-!
# Isomorphic lifts at the one place come from one `F`-class

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.Descent` and `RH.DeuringCount.Lattice` over a finite field `F` of characteristic `p ≥ 5`:

* **`descentF`**: a `κ(V)`-isomorphism `E₂^φ ≃ E₁^φ`, rational both ways, intertwining `(π_q + n)^φ`, read back on
  `𝔽̄_p` (`RH.DeuringCount.pullback_mem_rationalHomSet`) commutes with the Frobenius of `𝔽̄_p` over `F`, so FLT's
  `mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul` makes it rational over `F` and FLT's
  `exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet` gives a change of variables over `F`;
* **`cls_eq_of_liftIsoF`**: two classes whose lifts at the one place are `Ω`-isomorphic compatibly with `β'` are equal
  (`RH.DeuringCount.compare_core`, `descentF`, `exists_smul_eq_iff_variableChangeF`);
* `DeuringLatticeF p F`, **`deuringInjectionF_of_deuringLatticeF`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open WeierstrassCurve IsLocalRing MulAction
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (mapEquiv mapEquiv_apply conj conj_apply conj_apply_apply)
open RH.DeuringCount (kbar Omega place kappa LiftAt betaRes compare_core pullback_mem_rationalHomSet)

open scoped Classical

namespace RH.DeuringQ

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Algebra F (kbar p)] [Algebra.IsAlgebraic F (kbar p)]

/-- **Descent to `F`.** -/
theorem descentF (h5 : 5 ≤ p) (x₁ x₂ : ModelF F) (n : ℤ)
    (u : (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point ≃+
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point)
    (hu : u.toAddMonoidHom ∈ rationalHomSet (kappa p)
      (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hu' : u.symm.toAddMonoidHom ∈ rationalHomSet (kappa p)
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hcomm : ∀ P, betaRes (frobShiftF p F x₁ n) (u P) = u (betaRes (frobShiftF p F x₂ n) P)) :
    ∃ C : VariableChange F, C • curveF F x₂ = curveF F x₁ := by
  haveI := isElliptic_curveF p F h5 x₁
  haveI := isElliptic_curveF p F h5 x₂
  set e₁ := mapEquiv (place p).φ ((curveF F x₁).baseChange (kbar p))
  set e₂ := mapEquiv (place p).φ ((curveF F x₂).baseChange (kbar p))
  set uk := (e₂.trans u).trans e₁.symm with huk
  have hk : uk.toAddMonoidHom ∈ rationalHomSet (kbar p) ((curveF F x₂).baseChange (kbar p))
      ((curveF F x₁).baseChange (kbar p)) := pullback_mem_rationalHomSet (place p).φ _ _ hu
  have hk' : uk.symm.toAddMonoidHom ∈ rationalHomSet (kbar p) ((curveF F x₁).baseChange (kbar p))
      ((curveF F x₂).baseChange (kbar p)) := pullback_mem_rationalHomSet (place p).φ _ _ hu'
  -- `uk` intertwines `π_q + n`
  have hβ : ∀ Q, uk (frobShiftF p F x₂ n Q) = frobShiftF p F x₁ n (uk Q) := by
    intro Q
    have h := hcomm (e₂ Q)
    unfold betaRes at h
    rw [conj_apply_apply, conj_apply] at h
    simp only [huk, AddEquiv.trans_apply]
    rw [← h, AddEquiv.symm_apply_apply]
  -- so `uk` commutes with the Frobenius of `𝔽̄_p` over `F`
  have hπ : ∀ Q, uk (frobKF p F • Q) = frobKF p F • uk Q := by
    intro Q
    have h := hβ Q
    rw [frobKF_smul, frobKF_smul]
    simp only [frobShiftF, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_add,
      map_zsmul] at h
    change uk (Affine.Point.map (W' := curveF F x₂) (FiniteField.frobeniusAlgHom F (kbar p)) Q) + n • uk Q =
      Affine.Point.map (W' := curveF F x₁) (FiniteField.frobeniusAlgHom F (kbar p)) (uk Q) + n • uk Q at h
    exact add_right_cancel h
  have hπ' : ∀ Q, uk.symm (frobKF p F • Q) = frobKF p F • uk.symm Q := by
    intro Q
    apply uk.injective
    rw [AddEquiv.apply_symm_apply, hπ, AddEquiv.apply_symm_apply]
  have hσ : ∀ x : kbar p, frobKF p F x = x ^ Fintype.card F := fun _ => rfl
  have r1 := WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul
    (curveF F x₂) (curveF F x₁) (frobKF p F) hσ (β := uk.toAddMonoidHom) hk (fun P => hπ P)
  have r2 := WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul
    (curveF F x₁) (curveF F x₂) (frobKF p F) hσ (β := uk.symm.toAddMonoidHom) hk' (fun P => hπ' P)
  exact WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet (kbar p) (curveF F x₂)
    (curveF F x₁) _ r1 _ r2 (by ext P; simp) (by ext P; simp)

/-- **Two classes whose lifts of `π_q + n` at the one place are isomorphic compatibly with `β'` are equal.** -/
theorem cls_eq_of_liftIsoF (h5 : 5 ≤ p) (n : ℤ) (ω₁ ω₂ : ClsF F)
    (L₁ : LiftAt p ((curveF F ω₁.out).baseChange (kbar p)) (frobShiftF p F ω₁.out n))
    (L₂ : LiftAt p ((curveF F ω₂.out).baseChange (kbar p)) (frobShiftF p F ω₂.out n))
    (γ : VariableChange (Omega p))
    (hγ : γ • L₁.E'.map (place p).V.subtype = L₂.E'.map (place p).V.subtype)
    (hcomm : ∀ Q, Affine.Point.equivOfVariableChangeEq hγ (L₂.β Q) =
      L₁.β (Affine.Point.equivOfVariableChangeEq hγ Q)) :
    ω₁ = ω₂ := by
  haveI := isElliptic_curveF p F h5 ω₁.out
  haveI := isElliptic_curveF p F h5 ω₂.out
  obtain ⟨u, hu, hu', hcu⟩ := compare_core h5 L₁ L₂ γ hγ hcomm
  obtain ⟨C, hC⟩ := descentF p F h5 ω₁.out ω₂.out n u hu hu' hcu
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff_variableChangeF p F h5 ω₂.out ω₁.out).2 ⟨C, hC⟩
  rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂]
  exact Quotient.sound' ⟨g, hg⟩

/-- **The lattice classification of the lifts at the one place**, for the traces prime to `p`. -/
def DeuringLatticeF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ∃ (L : ∀ ω : ClsF F, traceClsF F ω = t →
        LiftAt p ((curveF F ω.out).baseChange (kbar p)) (frobShiftF p F ω.out (nOfQ p (Fintype.card F) t)))
      (ι : ClsF F → ℤ × ℤ × ℤ),
      (∀ ω, traceClsF F ω = t → RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
        RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)) ∧
      ∀ ω₁ (h₁ : traceClsF F ω₁ = t) ω₂ (h₂ : traceClsF F ω₂ = t), ι ω₁ = ι ω₂ →
        ∃ (γ : VariableChange (Omega p))
          (hγ : γ • (L ω₁ h₁).E'.map (place p).V.subtype = (L ω₂ h₂).E'.map (place p).V.subtype),
          ∀ Q, Affine.Point.equivOfVariableChangeEq hγ ((L ω₂ h₂).β Q) =
            (L ω₁ h₁).β (Affine.Point.equivOfVariableChangeEq hγ Q)

/-- **The lattice classification gives the injection.** -/
theorem deuringInjectionF_of_deuringLatticeF (h5 : 5 ≤ p) (hL : DeuringLatticeF p F) : DeuringInjectionF p F := by
  intro t ht hpt
  obtain ⟨L, ι, hred, hiso⟩ := hL t ht hpt
  refine ⟨ι, ?_, hred⟩
  intro ω₁ h₁ ω₂ h₂ he
  obtain ⟨γ, hγ, hc⟩ := hiso ω₁ h₁ ω₂ h₂ he
  exact cls_eq_of_liftIsoF p F h5 _ ω₁ ω₂ (L ω₁ h₁) (L ω₂ h₂) γ hγ hc

end RH.DeuringQ
