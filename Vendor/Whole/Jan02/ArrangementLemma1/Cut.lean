import Vendor.Whole.Jan02.ArrangementLemma1.Induction
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial

/-!
# Lemma 1: the cut along a coordinate, in rings

Tom, 2027-01-02: "Go on".

Let `R = k[t]` be the coordinate ring of `𝔸¹_k` and `h ∈ R[σ]` a polynomial in finitely many more variables. The function `t` is a
smooth map `φ : Spec R[σ]_h → 𝔸¹_k` (a basic open of affine space over `R`, `smooth_Spec_map_algebraMap_of_isLocalization_away_mvPolynomial`);
its zero fibre is `Spec k[σ]_{h(0)}` (the pushout `k ⊗_R R[σ]_h = k[σ]_{h(0)}`: base change of polynomials, then of a localization),
and its complement `φ⁻¹(𝔾_m)` is `Spec R[σ]_{h t}`. So:

* **`isArrangement_cut`**: if `Spec R[σ]_h` and `Spec k[σ]_{h(0)}` are obtained by at most `M` cuts, then `Spec R[σ]_{h t}` is obtained
  by at most `M + 1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace RH.ArrangementLemma1

variable {k : Type u} [Field k]

/-- The coordinate ring `k[t]` of the affine line. -/
abbrev lineRing (k : Type u) [Field k] : Type u := MvPolynomial (ULift.{u} (Fin 1)) k

variable {σ : Type} [Finite σ] (h : MvPolynomial σ (lineRing k))

/-- **The cut map** `t : Spec R[σ]_h → 𝔸¹_k`. -/
def cutMap : Spec (.of (Localization.Away h)) ⟶ Stacks.EtaleCohomology.Purity.affineLine k :=
  Spec.map (CommRingCat.ofHom (algebraMap (lineRing k) (Localization.Away h))) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv

instance smooth_cutMap : Smooth (cutMap h) := by
  have := smooth_Spec_map_algebraMap_of_isLocalization_away_mvPolynomial (lineRing k) h (Localization.Away h)
  unfold cutMap
  infer_instance

/-- `h` at `t = 0`. -/
abbrev hZero : MvPolynomial σ k := MvPolynomial.map MvPolynomial.constantCoeff h

/-- `R[σ]_h → k[σ]_{h(0)}`, `t ↦ 0`. -/
def fibreRingMap : Localization.Away h →+* Localization.Away (hZero h) :=
  IsLocalization.Away.map _ _ (MvPolynomial.map MvPolynomial.constantCoeff) h

/-- **`k ⊗_R R[σ]_h = k[σ]_{h(0)}`.** -/
theorem isPushout_fibre :
    IsPushout (CommRingCat.ofHom (algebraMap (lineRing k) (Localization.Away h)))
      (CommRingCat.ofHom (MvPolynomial.constantCoeff : lineRing k →+* k))
      (CommRingCat.ofHom (fibreRingMap h))
      (CommRingCat.ofHom (algebraMap k (Localization.Away (hZero h)))) := by
  let _ : Algebra (lineRing k) k := (MvPolynomial.constantCoeff : lineRing k →+* k).toAlgebra
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := lineRing k) (S := k)
  have sq1 := CommRingCat.isPushout_of_isPushout (lineRing k) k (MvPolynomial σ (lineRing k)) (MvPolynomial σ k)
  have : IsLocalization ((Submonoid.powers h).map
      (MvPolynomial.map MvPolynomial.constantCoeff : MvPolynomial σ (lineRing k) →+* MvPolynomial σ k))
      (Localization.Away (hZero h)) := by
    rw [Submonoid.map_powers]; infer_instance
  have H : (fibreRingMap h).comp (algebraMap (MvPolynomial σ (lineRing k)) (Localization.Away h)) =
      (algebraMap (MvPolynomial σ k) (Localization.Away (hZero h))).comp
        (MvPolynomial.map MvPolynomial.constantCoeff) :=
    by unfold fibreRingMap IsLocalization.Away.map; exact IsLocalization.map_comp _
  have sq2 := CommRingCat.isPushout_of_isLocalization (Rₘ := Localization.Away h)
    (Sₘ := Localization.Away (hZero h))
    (MvPolynomial.map MvPolynomial.constantCoeff : MvPolynomial σ (lineRing k) →+* MvPolynomial σ k) (fibreRingMap h)
    H (Submonoid.powers h)
  have sq := sq1.flip.paste_horiz sq2.flip
  have e1 : CommRingCat.ofHom (algebraMap (lineRing k) (MvPolynomial σ (lineRing k))) ≫
      CommRingCat.ofHom (algebraMap (MvPolynomial σ (lineRing k)) (Localization.Away h)) =
      CommRingCat.ofHom (algebraMap (lineRing k) (Localization.Away h)) := by
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have e2 : CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)) ≫
      CommRingCat.ofHom (algebraMap (MvPolynomial σ k) (Localization.Away (hZero h))) =
      CommRingCat.ofHom (algebraMap k (Localization.Away (hZero h))) := by
    ext x; simp [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (Localization.Away (hZero h))]
  rw [e1, e2] at sq
  exact sq

/-- **The zero fibre of the cut map is `Spec k[σ]_{h(0)}`.** -/
theorem isPullback_fibre :
    IsPullback (Spec.map (CommRingCat.ofHom (fibreRingMap h)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away (hZero h)))))
      (cutMap h) (Stacks.EtaleCohomology.Purity.origin k) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_fibre h)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).symm (by simp) (by simp) (by simp [cutMap])
    (by simp [Stacks.EtaleCohomology.Purity.origin])

instance isClosedImmersion_fibre : IsClosedImmersion (Spec.map (CommRingCat.ofHom (fibreRingMap h))) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) (isPullback_fibre h).flip
    (Stacks.EtaleCohomology.Purity.isClosedImmersion_origin k)

/-- `R_{h y} = (R_h)_y`. -/
def awayMulEquiv {P : Type u} [CommRing P] (a y : P) :
    Localization.Away (a * y) ≃+* Localization.Away (algebraMap P (Localization.Away a) y) :=
  (IsLocalization.algEquiv (Submonoid.powers (a * y)) (Localization.Away (a * y))
    (Localization.Away (algebraMap P (Localization.Away a) y))).toRingEquiv

/-- The function `t` on `R[σ]_h`. -/
abbrev tAway : Localization.Away h :=
  algebraMap (MvPolynomial σ (lineRing k)) (Localization.Away h) (MvPolynomial.C (MvPolynomial.X ⟨0⟩))

omit [Finite σ] in
theorem cutMap_appTop_coordinate :
    (cutMap h).appTop (Stacks.EtaleCohomology.Purity.coordinate k) = (Scheme.ΓSpecIso (.of (Localization.Away h))).inv (tAway h) := by
  rw [cutMap, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Stacks.EtaleCohomology.Purity.coordinate,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  congr 1

omit [Finite σ] in
theorem complementOpen_cutMap :
    Stacks.EtaleCohomology.Purity.complementOpen (cutMap h) = PrimeSpectrum.basicOpen (tAway h) := by
  rw [Stacks.EtaleCohomology.Purity.complementOpen, Scheme.preimage_basicOpen_top, cutMap_appTop_coordinate,
    basicOpen_eq_of_affine]

/-- **The complement of the zero fibre is `Spec R[σ]_{h t}`.** -/
def complementIso :
    (Stacks.EtaleCohomology.Purity.complementOpen (cutMap h)).toScheme ≅
      Spec (.of (Localization.Away (h * MvPolynomial.C (MvPolynomial.X ⟨0⟩)))) :=
  let e1 := (Spec (.of (Localization.Away h))).isoOfEq (complementOpen_cutMap h)
  let e2 := basicOpenIsoSpecAway (R := .of (Localization.Away h)) (tAway h)
  let r : Localization.Away (h * MvPolynomial.C (MvPolynomial.X ⟨0⟩)) ≃+* Localization.Away (tAway h) :=
    awayMulEquiv h (MvPolynomial.C (MvPolynomial.X ⟨0⟩))
  let e3 : Spec (.of (Localization.Away (tAway h))) ≅
      Spec (.of (Localization.Away (h * MvPolynomial.C (MvPolynomial.X ⟨0⟩)))) :=
    Scheme.Spec.mapIso r.toCommRingCatIso.op
  e1 ≪≫ e2 ≪≫ e3

/-- **The cut, in rings.** If `Spec R[σ]_h` and its zero fibre `Spec k[σ]_{h(0)}` come from affine spaces by at most `M` cuts, then
`Spec R[σ]_{h t}` comes by at most `M + 1`. -/
theorem isArrangement_cut {M : ℕ} (hX : IsArrangement k M (Spec (.of (Localization.Away h))))
    (hT : IsArrangement k M (Spec (.of (Localization.Away (hZero h))))) :
    IsArrangement k (M + 1) (Spec (.of (Localization.Away (h * MvPolynomial.C (MvPolynomial.X ⟨0⟩))))) :=
  IsArrangement.iso (complementIso h).inv (IsArrangement.cut (cutMap h) _ _ (isPullback_fibre h) hX hT)

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.isArrangement_cut
