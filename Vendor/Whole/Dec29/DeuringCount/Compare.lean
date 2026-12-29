import Vendor.Whole.Dec29.DeuringCount.Integral

/-!
# Lifts at the one place: an isomorphism of lifts reduces to an isomorphism of the reductions

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

All lifts sit over the one valuation ring `V = (place p).V` with the one residue identification `φ : 𝔽̄_p ≃ κ(V)`.
`LiftAt p W β₀` is FLT's lift of `(W, β₀)` there (`exists_liftAt`, from `exists_lift`).

* `compat_residue`: `β₀` read on `κ(V)` (`β₀^φ`, conjugated by `mapEquiv φ`) commutes with reduction:
  `β₀^φ (T (red Q)) = T (red (β' Q))`;
* **`compare_core`**: if `γ • E'₁ = E'₂` over `Ω` and the point map of `γ` intertwines `β'₂` and `β'₁`, then
  `γ` is integral (`exists_integral_variableChange`), reduces (`reduceHom_equivOfVariableChangeEq`), and the composite
  `u = T₁ ∘ γ̄ ∘ T₂⁻¹ : W₂^φ ≃ W₁^φ` is rational both ways and intertwines `β₀₂^φ` and `β₀₁^φ`.
  This is where the one place is used: both reductions are by the same `V` and the same `φ`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve IsLocalRing RH.LefschetzTau RH.WeilES
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv vcAddEquiv_apply vcAddEquiv_symm_apply vcAddEquiv_mem_rationalHomSet vcAddEquiv_symm_mem_rationalHomSet
    mapEquiv mapEquiv_apply conj conj_apply)

open scoped Classical

namespace RH.DeuringCount

variable (p : ℕ) [hp : Fact p.Prime]

/-- The residue field of the one place. -/
abbrev kappa : Type := ResidueField (place p).V

/-- **A Deuring lift of `(W, β₀)` at the one place**: `E'` over `V` with good reduction, `v • Ē' = W^φ`, and a rational
`β'` on `E'_Ω` reducing to `β₀`. -/
structure LiftAt (W : WeierstrassCurve (kbar p)) (β₀ : W.toAffine.Point →+ W.toAffine.Point) where
  E' : WeierstrassCurve (place p).V
  hΔ : (E'.map (residue (place p).V)).Δ ≠ 0
  v : VariableChange (kappa p)
  hv : v • E'.map (residue (place p).V) = W.map (place p).φ.toRingHom
  β : (E'.map (place p).V.subtype).toAffine.Point →+ (E'.map (place p).V.subtype).toAffine.Point
  hβ : β ∈ rationalHomSet (Omega p) (E'.map (place p).V.subtype) (E'.map (place p).V.subtype)
  compat : ∀ (Q : (E'.map (place p).V.subtype).toAffine.Point) (P₀ : W.toAffine.Point),
    ratPointHom (place p).φ.toRingHom P₀ = (Affine.Point.equivOfVariableChangeEq hv).symm (reduceHom hΔ Q) →
    ratPointHom (place p).φ.toRingHom (β₀ P₀) = (Affine.Point.equivOfVariableChangeEq hv).symm (reduceHom hΔ (β Q))

/-- **Every curve over `𝔽_p` of trace `t` has a lift of `(E_k, π + n)` at the one place.** -/
theorem exists_liftAt (h5 : 5 ≤ p) {t : ℤ} (ht : t ∈ hasseRange p) (x : Model p) (hx : trace p x = t) :
    Nonempty (LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x (nOf p t))) := by
  obtain ⟨E', -, hΔ', -, v', hv', β', hβ', H⟩ := exists_lift p h5 ht x hx
  exact ⟨⟨E', hΔ', v', hv', β', hβ', H⟩⟩

variable {p}

/-- `β₀` read on `κ(V)`. -/
def betaRes {W : WeierstrassCurve (kbar p)} (β₀ : W.toAffine.Point →+ W.toAffine.Point) :
    (W.map (place p).φ.toRingHom).toAffine.Point →+ (W.map (place p).φ.toRingHom).toAffine.Point :=
  conj (mapEquiv (place p).φ W) β₀

/-- `T = (v-change)⁻¹ : Ē' → W^φ`. -/
def LiftAt.T {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) :
    (L.E'.map (residue (place p).V)).toAffine.Point ≃+ (W.map (place p).φ.toRingHom).toAffine.Point :=
  (vcAddEquiv L.hv).symm

/-- **`β₀^φ (T (red Q)) = T (red (β' Q))`.** -/
theorem LiftAt.compat_residue {W : WeierstrassCurve (kbar p)} {β₀ : W.toAffine.Point →+ W.toAffine.Point}
    (L : LiftAt p W β₀) (Q : (L.E'.map (place p).V.subtype).toAffine.Point) :
    betaRes β₀ (L.T (reduceHom L.hΔ Q)) = L.T (reduceHom L.hΔ (L.β Q)) := by
  set P₀ := (mapEquiv (place p).φ W).symm (L.T (reduceHom L.hΔ Q))
  have h1 : ratPointHom (place p).φ.toRingHom P₀ =
      (Affine.Point.equivOfVariableChangeEq L.hv).symm (reduceHom L.hΔ Q) := by
    rw [← mapEquiv_apply, AddEquiv.apply_symm_apply]; rfl
  have h2 := L.compat Q P₀ h1
  unfold betaRes
  rw [conj_apply]
  rw [mapEquiv_apply, h2]
  rfl

theorem two_ne_zero_kappa (h5 : 5 ≤ p) : (2 : kappa p) ≠ 0 := by
  have h := two_ne_zero_kbar p h5
  intro h0
  apply h
  have : (place p).φ 2 = 2 := map_ofNat _ 2
  rw [← this] at h0
  exact (map_eq_zero_iff _ (place p).φ.injective).1 h0

theorem three_ne_zero_kappa (h5 : 5 ≤ p) : (3 : kappa p) ≠ 0 := by
  have h3 : (3 : kbar p) ≠ 0 := by
    have h := three_ne_zero_zmod p h5
    have e : algebraMap (ZMod p) (kbar p) 3 = 3 := map_ofNat _ 3
    rw [← e]
    exact (map_ne_zero (algebraMap (ZMod p) (kbar p))).2 h
  intro h0
  apply h3
  have : (place p).φ 3 = 3 := map_ofNat _ 3
  rw [← this] at h0
  exact (map_eq_zero_iff _ (place p).φ.injective).1 h0

theorem isUnit_ofNat_V {n : ℕ} [n.AtLeastTwo] (hn : (OfNat.ofNat n : kappa p) ≠ 0) :
    IsUnit (OfNat.ofNat n : (place p).V) := by
  exact (residue_ne_zero_iff_isUnit _).1 (by rw [map_ofNat]; exact hn)

/-- **The comparison at the one place.** An `Ω`-isomorphism of two lifts intertwining `β'₂` and `β'₁` gives a
`κ(V)`-isomorphism `W₂^φ ≃ W₁^φ`, rational both ways, intertwining `β₀₂^φ` and `β₀₁^φ`. -/
theorem compare_core (h5 : 5 ≤ p) {W₁ W₂ : WeierstrassCurve (kbar p)} [W₁.IsElliptic] [W₂.IsElliptic]
    {β₁ : W₁.toAffine.Point →+ W₁.toAffine.Point} {β₂ : W₂.toAffine.Point →+ W₂.toAffine.Point}
    (L₁ : LiftAt p W₁ β₁) (L₂ : LiftAt p W₂ β₂) (γ : VariableChange (Omega p))
    (hγ : γ • L₁.E'.map (place p).V.subtype = L₂.E'.map (place p).V.subtype)
    (hcomm : ∀ Q, Affine.Point.equivOfVariableChangeEq hγ (L₂.β Q) = L₁.β (Affine.Point.equivOfVariableChangeEq hγ Q)) :
    ∃ u : (W₂.map (place p).φ.toRingHom).toAffine.Point ≃+ (W₁.map (place p).φ.toRingHom).toAffine.Point,
      u.toAddMonoidHom ∈ rationalHomSet (kappa p) (W₂.map (place p).φ.toRingHom) (W₁.map (place p).φ.toRingHom) ∧
      u.symm.toAddMonoidHom ∈ rationalHomSet (kappa p) (W₁.map (place p).φ.toRingHom) (W₂.map (place p).φ.toRingHom) ∧
      ∀ P, betaRes β₁ (u P) = u (betaRes β₂ P) := by
  set V := (place p).V
  haveI : HenselianLocalRing V := ValuationSubring.henselianLocalRing_of_isAlgClosed V
  haveI : IsAlgClosed (kappa p) := ValuationSubring.isAlgClosed_residueField V
  have hU₁ : IsUnit L₁.E'.Δ := (map_residue_Δ_ne_zero_iff L₁.E').mp L₁.hΔ
  have hU₂ : IsUnit L₂.E'.Δ := (map_residue_Δ_ne_zero_iff L₂.E').mp L₂.hΔ
  obtain ⟨γV, hmap, hγV⟩ := exists_integral_variableChange L₁.E' L₂.E' hU₁ hU₂
    (isUnit_ofNat_V (two_ne_zero_kappa h5)) (isUnit_ofNat_V (three_ne_zero_kappa h5)) γ hγ
  subst hmap
  have hκ : γV.map (residue V) • L₁.E'.map (residue V) = L₂.E'.map (residue V) := by
    rw [map_variableChange, hγV]
  have hred : ∀ Q, reduceHom L₁.hΔ (Affine.Point.equivOfVariableChangeEq hγ Q) =
      Affine.Point.equivOfVariableChangeEq hκ (reduceHom L₂.hΔ Q) :=
    reduceHom_equivOfVariableChangeEq L₁.hΔ L₂.hΔ γV hγ hκ
  haveI : (L₁.E'.map (residue V)).IsElliptic := ⟨isUnit_iff_ne_zero.2 L₁.hΔ⟩
  haveI : (L₂.E'.map (residue V)).IsElliptic := ⟨isUnit_iff_ne_zero.2 L₂.hΔ⟩
  haveI : (W₁.map (place p).φ.toRingHom).IsElliptic := inferInstance
  haveI : (W₂.map (place p).φ.toRingHom).IsElliptic := inferInstance
  set u := (vcAddEquiv L₂.hv).trans ((vcAddEquiv hκ).trans (vcAddEquiv L₁.hv).symm) with hu
  refine ⟨u, ?_, ?_, ?_⟩
  · exact WeierstrassCurve.comp_mem_rationalHomSet (kappa p) _ _ _ (vcAddEquiv_mem_rationalHomSet L₂.hv)
      (WeierstrassCurve.comp_mem_rationalHomSet (kappa p) _ _ _ (vcAddEquiv_mem_rationalHomSet hκ)
        (vcAddEquiv_symm_mem_rationalHomSet L₁.hv))
  · exact WeierstrassCurve.comp_mem_rationalHomSet (kappa p) _ _ _ (vcAddEquiv_mem_rationalHomSet L₁.hv)
      (WeierstrassCurve.comp_mem_rationalHomSet (kappa p) _ _ _ (vcAddEquiv_symm_mem_rationalHomSet hκ)
        (vcAddEquiv_symm_mem_rationalHomSet L₂.hv))
  · intro P
    obtain ⟨R, hR⟩ := reduceHom_surjective_of_henselianLocalRing L₂.hΔ ((vcAddEquiv L₂.hv) P)
    have hP : P = L₂.T (reduceHom L₂.hΔ R) := by
      rw [hR]; exact ((vcAddEquiv L₂.hv).symm_apply_apply P).symm
    have hu_apply : ∀ X, u (L₂.T X) = L₁.T (Affine.Point.equivOfVariableChangeEq hκ X) := by
      intro X
      simp only [hu, AddEquiv.trans_apply, LiftAt.T, AddEquiv.apply_symm_apply]
      rfl
    rw [hP, hu_apply, ← hred, L₁.compat_residue, ← hcomm, hred, ← hu_apply, L₂.compat_residue]

end RH.DeuringCount
