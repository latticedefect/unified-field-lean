import Vendor.Whole.Jan02.ArrangementLemma1.Cut

/-!
# Lemma 1 for the complement of `M` affine hyperplanes

Tom, 2027-01-02: "Go on".

**`isArrangement_hyperplanes`**: for nonzero affine forms `p₁, …, p_M ∈ k[x₁,…,x_t]`, `Spec k[x₁,…,x_t][1/∏ p_j]` is obtained from an
affine space by at most `M` cuts. By induction on `M`: a constant `p_M` is a unit (`awayMulUnitEquiv`); otherwise the change of
coordinates `Θ` with `Θ p_M = t` (`theta`, `theta_form`) puts the complement in the form `Spec R[σ]_{h t}` of `isArrangement_cut`, and the
zero fibre is the complement of the restricted forms `p_j(t = 0)` in one variable fewer (`restrict_theta_mem`), empty when one of them is
`0`. So **`card_H_hyperplanes`**: `#Hᵠ(Spec k[x₁,…,x_t][1/∏ p_j], ℤ/ℓ) ≤ ℓ^{C(M, q)}` (Lichtman's Lemma 1, the complement `U` of at most `M`
affine hyperplanes, with `dim_{𝔽_ℓ} Hᵠ(U, 𝔽_ℓ) ≤ C(M, q)`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace RH.ArrangementLemma1

variable {k : Type u} [Field k]

/-- An isomorphism of rings gives an isomorphism of spectra. -/
theorem isArrangement_of_ringEquiv {M : ℕ} {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsArrangement k M (Spec (.of A))) : IsArrangement k M (Spec (.of B)) :=
  IsArrangement.iso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom h

theorem IsArrangement.mono {M N : ℕ} {X : Scheme.{u}} (h : IsArrangement k M X) (hMN : M ≤ N) :
    IsArrangement k N X := by
  induction hMN with
  | refl => exact h
  | step _ ih => exact ih.weaken

/-- `Spec R_0 = ∅`. -/
theorem isEmpty_spec_away_zero {A : Type u} [CommRing A] : IsEmpty (Spec (.of (Localization.Away (0 : A)))) := by
  have := subsingleton_away_zero (R := A)
  show IsEmpty (PrimeSpectrum (Localization.Away (0 : A)))
  infer_instance

/-- **The complement of `M` affine hyperplanes is obtained from an affine space by at most `M` cuts.** -/
theorem isArrangement_hyperplanes : ∀ (M t : ℕ) (p : Fin M → MvPolynomial (Fin t) k),
    (∀ j, p j ∈ affineSub k (Fin t)) → (∀ j, p j ≠ 0) →
      IsArrangement k M (Spec (.of (Localization.Away (∏ j, p j)))) := by
  intro M
  induction M with
  | zero =>
    intro t p _ _
    rw [Fin.prod_univ_zero]
    exact isArrangement_of_ringEquiv
      (IsLocalization.atOne (MvPolynomial (Fin t) k) (Localization.Away (1 : MvPolynomial (Fin t) k))).toRingEquiv
      (IsArrangement.affineSpec t)
  | succ M ih =>
    intro t p hp hne
    rw [Fin.prod_univ_castSucc]
    have hgX := ih t (fun j => p j.castSucc) (fun j => hp _) (fun j => hne _)
    obtain ⟨b, a, hq⟩ := exists_eq_of_mem_affineSub (hp (Fin.last M))
    by_cases ha : ∀ i, a i = 0
    · -- a constant form is a unit
      have hqb : p (Fin.last M) = C b := by rw [hq]; simp [ha]
      have hb : b ≠ 0 := by
        rintro rfl
        exact hne (Fin.last M) (by rw [hqb, C_0])
      rw [hqb]
      exact isArrangement_of_ringEquiv
        (awayMulUnitEquiv (∏ j : Fin M, p j.castSucc) (C b) ((isUnit_iff_ne_zero.2 hb).map C)).symm hgX.weaken
    · push_neg at ha
      obtain ⟨i₀, h⟩ := ha
      cases t with
      | zero => exact i₀.elim0
      | succ s =>
        have hqf : p (Fin.last M) = form b a := hq
        -- before the cut, in the coordinates of `Θ`
        have hX : IsArrangement k M (Spec (.of (Localization.Away (theta b h (∏ j : Fin M, p j.castSucc))))) :=
          isArrangement_of_ringEquiv (awayRingEquiv (theta b h).toRingEquiv _) hgX
        -- the zero fibre
        have hT : IsArrangement k M
            (Spec (.of (Localization.Away (hZero (theta b h (∏ j : Fin M, p j.castSucc)))))) := by
          have hr : hZero (theta b h (∏ j : Fin M, p j.castSucc)) =
              ∏ j : Fin M, MvPolynomial.map MvPolynomial.constantCoeff (theta b h (p j.castSucc)) := by
            simp only [hZero, map_prod]
          rw [hr]
          by_cases hz : ∀ j : Fin M, MvPolynomial.map MvPolynomial.constantCoeff (theta b h (p j.castSucc)) ≠ 0
          · exact ih s _ (fun j => restrict_theta_mem b h (hp _)) hz
          · push_neg at hz
            obtain ⟨j, hj⟩ := hz
            rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
            exact (IsArrangement.empty isEmpty_spec_away_zero).mono (Nat.zero_le M)
        have hcut := isArrangement_cut (theta b h (∏ j : Fin M, p j.castSucc)) hX hT
        rw [← theta_form b h, ← map_mul, ← hqf] at hcut
        have h2 := isArrangement_of_ringEquiv (awayRingEquiv (theta b h).symm.toRingEquiv _) hcut
        have e2 : (theta b h).symm.toRingEquiv (theta b h ((∏ j : Fin M, p j.castSucc) * p (Fin.last M))) =
            (∏ j : Fin M, p j.castSucc) * p (Fin.last M) := (theta b h).symm_apply_apply _
        rw [e2] at h2
        exact h2

variable [IsAlgClosed k] {ℓ : ℕ} (hℓ : IsUnit (ℓ : k))

include hℓ in
/-- **Lemma 1** (Lichtman, p. 4) for the complement `U` of `M` affine hyperplanes in `𝔸ᵗ_k`: `Hᵠ(U, ℤ/ℓ)` is finite with at most
`ℓ^{C(M, q)}` elements. -/
theorem card_H_hyperplanes {M t : ℕ} (p : Fin M → MvPolynomial (Fin t) k) (hp : ∀ j, p j ∈ affineSub k (Fin t))
    (hne : ∀ j, p j ≠ 0) (q : ℕ) :
    Finite (H ℓ (Spec (.of (Localization.Away (∏ j, p j)))) q) ∧
      Nat.card (H ℓ (Spec (.of (Localization.Away (∏ j, p j)))) q) ≤ ℓ ^ M.choose q :=
  card_H_le_of_isArrangement hℓ (isArrangement_hyperplanes M t p hp hne) q

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.isArrangement_hyperplanes
#print axioms RH.ArrangementLemma1.card_H_hyperplanes
