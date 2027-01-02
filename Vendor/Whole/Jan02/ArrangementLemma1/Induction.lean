import Vendor.Whole.Jan02.ArrangementLemma1.LerayStep
import Vendor.Whole.Jan02.ArrangementLemma1.AffineForms
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CohomologyVanishingTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantPrimeToCharacteristicCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial

/-!
# Lemma 1: `#Hᵠ(U, ℤ/ℓ) ≤ ℓ^{C(M, q)}` for `M` hyperplane cuts of an affine space

Tom, 2027-01-02: "Go on".

For `k` algebraically closed and `ℓ` invertible in `k`, Lichtman's Lemma 1 (p. 4) by deletion–restriction: removing the zero
fibre `T` of a smooth `φ : X → 𝔸¹` gives `#H^{q+1}(X − T) ≤ #H^{q+1}(X) · #Hᵠ(T)` and `#H⁰(X − T) ≤ #H⁰(X)` (the Gysin step,
`card_H_complement_le_succ`, `card_H_complement_le_zero`); on `𝔸ᵗ_k`, `H⁰ = ℤ/ℓ` and `Hᵠ = 0` for `q ≥ 1`; Pascal's rule does the rest.

* **`hIsoEquiv`**: `Hᵠ` does not see an isomorphism of schemes (`bijective_etaleCohomologyRestrictionMap_of_isIso`).
* **`natCard_H_affT_zero`**: `#H⁰(𝔸ᵗ_k, ℤ/ℓ) = ℓ`: the degree-zero Leray isomorphism `h_* Λ ≅ Λ` along `X ×_k 𝔸¹ → X`
  (`rightDerivedZeroFstIso`, `natCard_sheafH_zero_directImage`) down to `Spec k`, where `H⁰(Spec k, μ_ℓ) = μ_ℓ(k)`
  (`natCard_sheafH_zero_rootsOfUnity`).
* **`subsingleton_H_mv`**, **`natCard_H_mv_zero`**: the same on `Spec k[x₁,…,x_s]`, through `𝔸^{s+1} ≅ 𝔸ˢ ×_k 𝔸¹` (`mvSuccIso`, the
  pushout `k[x₁,…,x_s] ⊗_k k[t] = k[x₁,…,x_s][t]`) and the Leray step.
* **`IsArrangement k M X`**: `X` is obtained from some `𝔸ᵗ_k` (or is empty) by at most `M` cuts, each removing the zero fibre of a smooth map to
  `𝔸¹` whose zero fibre is itself obtained by at most `M − 1` cuts (up to isomorphism).
* **`card_H_le_of_isArrangement`**: Lemma 1, `Hᵠ(X, ℤ/ℓ)` is finite with at most `ℓ^{C(M, q)}` elements.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity

universe u

namespace RH.ArrangementLemma1

variable {ℓ : ℕ}

/-- **`Hᵠ` does not see an isomorphism of schemes.** -/
def hIsoEquiv {Y Z : Scheme.{u}} (c : Y ⟶ Z) [IsIso c] (q : ℕ) : H ℓ Y q ≃ H ℓ Z q :=
  (extForgetSheafHAddEquiv (ZMod ℓ) Y _ q).toEquiv.trans
    ((sheafHEquiv (constInvImageIso (ℓ := ℓ) c) q).symm.trans
      ((Equiv.ofBijective _ (bijective_etaleCohomologyRestrictionMap_of_isIso c (constΛ ℓ Z) q)).symm.trans
        (extForgetSheafHAddEquiv (ZMod ℓ) Z _ q).toEquiv.symm))

/-- **`Hᵠ` of the abelian sheaf `ℤ/ℓ` does not see an isomorphism of schemes.** -/
def sheafHIsoEquiv {Y Z : Scheme.{u}} (c : Y ⟶ Z) [IsIso c] (q : ℕ) :
    Sheaf.H.{u + 1, u + 1} (constΛ ℓ Y) q ≃ Sheaf.H.{u + 1, u + 1} (constΛ ℓ Z) q :=
  (sheafHEquiv (constInvImageIso (ℓ := ℓ) c) q).symm.trans
    (Equiv.ofBijective _ (bijective_etaleCohomologyRestrictionMap_of_isIso c (constΛ ℓ Z) q)).symm

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))

include hℓ in
/-- **The degree-zero Leray isomorphism**: along `h : X ×_k 𝔸¹ → X`, `R⁰h_*(e⁻¹ Λ) ≅ f⁻¹ g_* Λ ≅ f⁻¹ Λ ≅ Λ_X`. -/
def rightDerivedZeroFstIso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] :
    ((smallEtalePushforwardAb (pullback.fst f (lineMap k))).rightDerived 0).obj
      ((smallEtalePullbackAb (pullback.snd f (lineMap k))).obj (lineΛ ℓ k)) ≅ constΛ ℓ X := by
  let h := pullback.fst f (lineMap k)
  let e := pullback.snd f (lineMap k)
  let sq := IsPullback.of_hasPullback f (lineMap k)
  have hiso := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth f h e (lineMap k) sq (lineΛ ℓ k)
    (lineΛ_torsion hℓ) 0
  let i1 := (asIso ((higherBaseChangeMapAb f (lineMap k) h e sq.w 0).app (lineΛ ℓ k))).symm
  let i2 := (smallEtalePushforwardAb (lineMap k)).rightDerivedZeroIsoSelf.app (lineΛ ℓ k)
  let i3 := (etaleAbelianDirectImage.{u, 0} (lineMap k)).mapIso (constInvImageIso (ℓ := ℓ) (lineMap k)).symm
  have := isIso_unit_lineMap (k := k) (constΛ ℓ (Spec (.of k)))
  let i4 := (asIso ((etaleAbelianInverseImageDirectImageAdj.{u, 0} (lineMap k)).unit.app
    (constΛ ℓ (Spec (.of k))))).symm
  exact i1 ≪≫ (smallEtalePullbackAb f).mapIso (i2 ≪≫ i3 ≪≫ i4) ≪≫ constPullbackIso (ℓ := ℓ) f

include hℓ in
/-- **`#H⁰(X ×_k 𝔸¹, ℤ/ℓ) = #H⁰(X, ℤ/ℓ)`** for `X` smooth over `k`. -/
theorem natCard_sheafH_zero_pullback {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] :
    Nat.card (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (pullback f (lineMap k))) 0) =
      Nat.card (Sheaf.H.{u + 1, u + 1} (constΛ ℓ X) 0) := by
  let h := pullback.fst f (lineMap k)
  let e := pullback.snd f (lineMap k)
  let F' := (smallEtalePullbackAb e).obj (lineΛ ℓ k)
  rw [← natCard_sheafH_congr (constPullbackIso (ℓ := ℓ) e) 0, ← natCard_sheafH_zero_directImage h F']
  exact natCard_sheafH_congr
    (((smallEtalePushforwardAb h).rightDerivedZeroIsoSelf.app F').symm ≪≫ rightDerivedZeroFstIso hℓ f) 0

include hℓ in
/-- **`#H⁰(Spec k, ℤ/ℓ) = ℓ`**: `ℤ/ℓ ≅ μ_ℓ` and `μ_ℓ(k)` has `ℓ` elements. -/
theorem natCard_H_spec_zero : Nat.card (H ℓ (Spec (.of k)) 0) = ℓ := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hℓ
  have hN := ne_zero_of_isUnit' hℓ
  have : IsDomain Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
  obtain ⟨ζ', hζ'⟩ := exists_isPrimitiveRoot_globalSections k hℓ (𝟙 (Spec (.of k)))
  refine (Nat.card_congr (Stacks.Picard.extRootsOfUnityAddEquiv (𝟙 (Spec (.of k))) hζ hN 0).toEquiv).trans ?_
  exact natCard_sheafH_zero_rootsOfUnity (Spec (.of k)) hN
    (isUnit_natCast_globalSections_of_over (𝟙 (Spec (.of k))) hℓ) hζ'

include hℓ in
/-- `#H⁰(𝔸ᵗ_k, ℤ/ℓ) = ℓ`, for the abelian sheaf. -/
theorem natCard_sheafH_affT_zero (t : ℕ) :
    Nat.card (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (affT k t).1) 0) = ℓ := by
  induction t with
  | zero =>
    show Nat.card (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (Spec (.of k))) 0) = ℓ
    exact (Nat.card_congr (extForgetSheafHAddEquiv (ZMod ℓ) (Spec (.of k)) _ 0).toEquiv).symm.trans
      (natCard_H_spec_zero hℓ)
  | succ t ih => exact (natCard_sheafH_zero_pullback hℓ (affT k t).2).trans ih

include hℓ in
/-- **`#H⁰(𝔸ᵗ_k, ℤ/ℓ) = ℓ`.** -/
theorem natCard_H_affT_zero (t : ℕ) : Nat.card (H ℓ (affT k t).1 0) = ℓ :=
  (Nat.card_congr (extForgetSheafHAddEquiv (ZMod ℓ) (affT k t).1 _ 0).toEquiv).trans (natCard_sheafH_affT_zero hℓ t)

variable (k) in
/-- The structure map of `𝔸ˢ_k = Spec k[x₁,…,x_s]`. -/
abbrev mvMap (s : ℕ) : Spec (.of (MvPolynomial (Fin s) k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin s) k)))

omit [IsAlgClosed k] in
instance smooth_mvMap (s : ℕ) : Smooth (mvMap k s) :=
  have := smooth_mvPolynomial k (Fin s)
  smooth_Spec_map_algebraMap k (MvPolynomial (Fin s) k)

omit [IsAlgClosed k] in
/-- **`𝔸ˢ_k ×_k 𝔸¹_k = Spec k[x₁,…,x_s][t]`**: the pushout of polynomial rings. -/
theorem isPullback_mvMap (s : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin s) k) (MvPolynomial (ULift.{u} (Fin 1)) (MvPolynomial (Fin s) k)))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := ULift.{u} (Fin 1)) (algebraMap k (MvPolynomial (Fin s) k)))) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv)
      (mvMap k s) (lineMap k) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := ULift.{u} (Fin 1)) (R := k) (S := MvPolynomial (Fin s) k)
  have sq := CommRingCat.isPushout_of_isPushout k (MvPolynomial (Fin s) k) (MvPolynomial (ULift.{u} (Fin 1)) k)
    (MvPolynomial (ULift.{u} (Fin 1)) (MvPolynomial (Fin s) k))
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ sq).of_iso (Iso.refl _) (Iso.refl _)
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).symm (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]; try rfl)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp [lineMap, AffineSpace.SpecIso_inv_over, MvPolynomial.algebraMap_eq])

omit [IsAlgClosed k] in
/-- **`𝔸^{s+1}_k ≅ 𝔸ˢ_k ×_k 𝔸¹_k`.** -/
def mvSuccIso (s : ℕ) : Spec (.of (MvPolynomial (Fin (s + 1)) k)) ≅ pullback (mvMap k s) (lineMap k) :=
  Scheme.Spec.mapIso (succEquiv (k := k) s).symm.toRingEquiv.toCommRingCatIso.op ≪≫ (isPullback_mvMap (k := k) s).isoPullback

omit [IsAlgClosed k] in
/-- `𝔸⁰_k ≅ Spec k`. -/
def mvZeroIso : Spec (.of (MvPolynomial (Fin 0) k)) ≅ Spec (.of k) :=
  Scheme.Spec.mapIso (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv.toCommRingCatIso.op

include hℓ in
/-- **`Hⁿ(Spec k[x₁,…,x_s], ℤ/ℓ) = 0` for `n ≥ 1`.** -/
theorem subsingleton_sheafH_mv (s n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (Spec (.of (MvPolynomial (Fin s) k)))) n) := by
  induction s generalizing n with
  | zero => exact @Equiv.subsingleton _ _ (sheafHIsoEquiv (ℓ := ℓ) (mvZeroIso (k := k)).hom n) (subsingleton_sheafH_spec hℓ n hn)
  | succ s ih =>
    exact @Equiv.subsingleton _ _ (sheafHIsoEquiv (ℓ := ℓ) (mvSuccIso (k := k) s).hom n)
      (subsingleton_sheafH_pullback hℓ (mvMap k s) (fun m hm => ih m hm) n hn)

include hℓ in
/-- **`#H⁰(Spec k[x₁,…,x_s], ℤ/ℓ) = ℓ`.** -/
theorem natCard_sheafH_mv_zero (s : ℕ) :
    Nat.card (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (Spec (.of (MvPolynomial (Fin s) k)))) 0) = ℓ := by
  induction s with
  | zero =>
    rw [Nat.card_congr (sheafHIsoEquiv (ℓ := ℓ) (mvZeroIso (k := k)).hom 0)]
    exact (Nat.card_congr (extForgetSheafHAddEquiv (ZMod ℓ) (Spec (.of k)) _ 0).toEquiv).symm.trans
      (natCard_H_spec_zero hℓ)
  | succ s ih =>
    rw [Nat.card_congr (sheafHIsoEquiv (ℓ := ℓ) (mvSuccIso (k := k) s).hom 0), natCard_sheafH_zero_pullback hℓ (mvMap k s)]
    exact ih

include hℓ in
theorem subsingleton_H_mv (s n : ℕ) (hn : 1 ≤ n) : Subsingleton (H ℓ (Spec (.of (MvPolynomial (Fin s) k))) n) :=
  @Equiv.subsingleton _ _ (extForgetSheafHAddEquiv (ZMod ℓ) _ _ n).toEquiv (subsingleton_sheafH_mv hℓ s n hn)

include hℓ in
theorem natCard_H_mv_zero (s : ℕ) : Nat.card (H ℓ (Spec (.of (MvPolynomial (Fin s) k))) 0) = ℓ :=
  (Nat.card_congr (extForgetSheafHAddEquiv (ZMod ℓ) _ _ 0).toEquiv).trans (natCard_sheafH_mv_zero hℓ s)

variable (k) in
/-- **Arrangement complements, by deletion.** `IsArrangement k M X`: `X` is obtained from an affine space `𝔸ᵗ_k` by at most `M`
cuts, each removing from some `X'` the zero fibre `T` of a smooth `φ : X' → 𝔸¹_k`, where `T` is itself obtained by at most `M − 1`
cuts; up to isomorphism. The complement of `M` affine hyperplanes in `𝔸ᵗ` is one: cut along the last linear form, whose zero fibre on
the complement of the first `M − 1` is the complement of at most `M − 1` hyperplanes in `𝔸^{t−1}`. -/
inductive IsArrangement : ℕ → Scheme.{u} → Prop
  | affine (t : ℕ) : IsArrangement 0 (affT k t).1
  | affineSpec (t : ℕ) : IsArrangement 0 (Spec (.of (MvPolynomial (Fin t) k)))
  | empty {X : Scheme.{u}} : IsEmpty X → IsArrangement 0 X
  | weaken {M : ℕ} {X : Scheme.{u}} : IsArrangement M X → IsArrangement (M + 1) X
  | iso {M : ℕ} {X Y : Scheme.{u}} (c : Y ⟶ X) [IsIso c] : IsArrangement M X → IsArrangement M Y
  | cut {M : ℕ} {X T : Scheme.{u}} (φ : X ⟶ Purity.affineLine k) [Smooth φ] (i : T ⟶ X) [IsClosedImmersion i]
      (ψ : T ⟶ Spec (.of k)) (hT : IsPullback i ψ φ (Purity.origin k)) :
      IsArrangement M X → IsArrangement M T → IsArrangement (M + 1) (Purity.complementOpen φ).toScheme

include hℓ in
/-- **Lemma 1** (Lichtman, p. 4): for `X` obtained from an affine space by at most `M` hyperplane cuts, `Hᵠ(X, ℤ/ℓ)` is finite with at
most `ℓ^{C(M, q)}` elements; so `dim_{𝔽_ℓ} Hᵠ(X, 𝔽_ℓ) ≤ C(M, q)` for `ℓ` prime. -/
theorem card_H_le_of_isArrangement {M : ℕ} {X : Scheme.{u}} (hX : IsArrangement k M X) (q : ℕ) :
    Finite (H ℓ X q) ∧ Nat.card (H ℓ X q) ≤ ℓ ^ M.choose q := by
  have hℓ0 := ne_zero_of_isUnit' hℓ
  induction hX generalizing q with
  | affine t =>
    rcases q with _ | q
    · have h := natCard_H_affT_zero hℓ t
      exact ⟨Nat.finite_of_card_ne_zero (by rw [h]; exact hℓ0), by simp [h]⟩
    · have := subsingleton_H_affT hℓ t (q + 1) (by omega)
      exact ⟨Finite.of_subsingleton, by simp⟩
  | affineSpec t =>
    rcases q with _ | q
    · have h := natCard_H_mv_zero hℓ t
      exact ⟨Nat.finite_of_card_ne_zero (by rw [h]; exact hℓ0), by simp [h]⟩
    · have := subsingleton_H_mv hℓ t (q + 1) (by omega)
      exact ⟨Finite.of_subsingleton, by simp⟩
  | empty hE =>
    have : Subsingleton (H ℓ _ q) := @Equiv.subsingleton _ _ (extForgetSheafHAddEquiv (ZMod ℓ) _ _ q).toEquiv
      (@subsingleton_sheafH_of_isEmpty.{u, 0, u + 1} _ hE _ _ q)
    exact ⟨Finite.of_subsingleton, le_trans (by simp) (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hℓ0))⟩
  | weaken _ ih =>
    obtain ⟨h1, h2⟩ := ih q
    exact ⟨h1, h2.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hℓ0) (Nat.choose_le_choose q (Nat.le_succ _)))⟩
  | iso c _ ih =>
    obtain ⟨h1, h2⟩ := ih q
    exact ⟨Finite.of_equiv _ (hIsoEquiv c q).symm, by rw [Nat.card_congr (hIsoEquiv c q)]; exact h2⟩
  | cut φ i ψ hT _ _ ihX ihT =>
    rcases q with _ | q
    · obtain ⟨hf, hle⟩ := ihX 0
      obtain ⟨h1, h2⟩ := card_H_complement_le_zero hℓ φ i ψ hT
      exact ⟨h1, h2.trans (by simp at hle ⊢; exact hle)⟩
    · obtain ⟨hfX, hleX⟩ := ihX (q + 1)
      obtain ⟨hfT, hleT⟩ := ihT q
      obtain ⟨h1, h2⟩ := card_H_complement_le_succ hℓ φ i ψ hT q
      refine ⟨h1, h2.trans ?_⟩
      rw [Nat.choose_succ_succ', pow_add, mul_comm (ℓ ^ _)]
      exact Nat.mul_le_mul hleX hleT

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.natCard_H_affT_zero
#print axioms RH.ArrangementLemma1.natCard_H_mv_zero
#print axioms RH.ArrangementLemma1.subsingleton_H_mv
#print axioms RH.ArrangementLemma1.card_H_le_of_isArrangement
