import Vendor.Whole.Jan01.FibreCount.Subgroups
import Vendor.Whole.Jan01.FibreCount.Quotients
import Vendor.Whole.Dec24.HeckeMatchLevelOne.GeomFibreCount
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap

/-!
# The supersingular Hecke matrix counts neighbours, at every level

`HeckeMatch.geomFibreCount` was left open in November at every level but one. At a supersingular point `(E, C)` of `X₀(N)`
in characteristic `q'`, `C` cyclic of order `N`, the column of the Hecke correspondence at a prime `ℓ ∤ q' N` counts the
subgroups `D ⊂ E` of order `ℓ` by the point `(E/D, C)`: `geomFibreCount`. With it the supersingular Hecke matrix of every
level is the matrix of right ideal classes of the Eichler order of that level:
`ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`.

The proof. The roof `X₀(N ℓ)` has an automorphism that exchanges its two maps to `X₀(N)` (the Fermat tree), so the column
is a sum over the points of the roof above `(E, C)` of their ramification indices. A point of the roof above `E` is a cyclic
subgroup of order `N ℓ`, that is a pair `(C', D)` (`joinEquiv`), and the number of subgroups that give one point is its order
of vanishing of `j - j(E)`. The same count at level `N` is the order downstairs, so the index times the number of `C'`
that give the point `(E, C)` is a number of pairs. An automorphism of `E` takes each such `C'` to `C`, so every one of them
carries the same count of `D`, and the number of `C'` cancels.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve HeckeMatch
open WeierstrassCurve (VariableChange rationalHomSet)
open WeierstrassCurve.Affine (Point)
open P2MW.S_ModularCurve_exists_orbitMap_cyclicAddSubgroup_places_restrictAlong_heckeAlphaC_heckeBetaC_eq.P2MKcDegenOrbit
open P2MW.S_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair.ModularCurve.RoofCountE7c
  (autPlace restrictAlong_autPlace ramificationIndexAlong_autPlace)

namespace RH.FibreCount

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- The isomorphism `a` of curves is a change of variables. -/
def IsVC {E E' : WeierstrassCurve κ} (a : E.toAffine.Point ≃+ E'.toAffine.Point) : Prop :=
  ∃ γ : VariableChange κ, γ • E = E' ∧ ∀ P, HEq (Point.vcInvFun γ E.toAffine P) (a P)

omit [IsAlgClosed κ] in
theorem exists_isVC {E E' : WeierstrassCurve κ} (γ : VariableChange κ) (h : γ • E = E') :
    ∃ a : E.toAffine.Point ≃+ E'.toAffine.Point, ∀ P, HEq (Point.vcInvFun γ E.toAffine P) (a P) := by
  subst h
  exact ⟨AddEquiv.ofBijective (vcHom γ E)
    ⟨(Point.vcFun_rightInverse (C := γ) (W := E.toAffine)).injective,
      (Point.vcFun_leftInverse (C := γ) (W := E.toAffine)).surjective⟩, fun P => HEq.rfl⟩

/-- Isomorphic level structures have one moduli place. -/
theorem place_eq_of_isVC (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0) {E E' : WeierstrassCurve κ} [E.IsElliptic]
    [E'.IsElliptic] (a : E.toAffine.Point ≃+ E'.toAffine.Point) (ha : IsVC a) (C : Cyc E.toAffine.Point n)
    (C' : Cyc E'.toAffine.Point n) (h : C.1.map a.toAddMonoidHom = C'.1) :
    moduliPlace κ n E C.1 = moduliPlace κ n E' C'.1 := by
  obtain ⟨γ, hγ, hp⟩ := ha
  exact ((orbitClauses_modPi κ n hn).2.2.1 E E' C C').mpr
    ⟨γ, hγ, fun T hT => ⟨a T, h ▸ AddSubgroup.mem_map_of_mem a.toAddMonoidHom hT, hp T⟩⟩

/-- Level structures with one moduli place are isomorphic. -/
theorem exists_isVC_of_place_eq (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0) {E E' : WeierstrassCurve κ} [E.IsElliptic]
    [E'.IsElliptic] (C : Cyc E.toAffine.Point n) (C' : Cyc E'.toAffine.Point n)
    (h : moduliPlace κ n E C.1 = moduliPlace κ n E' C'.1) :
    ∃ a : E.toAffine.Point ≃+ E'.toAffine.Point, IsVC a ∧ C.1.map a.toAddMonoidHom = C'.1 := by
  obtain ⟨γ, hγ, hT⟩ := ((orbitClauses_modPi κ n hn).2.2.1 E E' C C').mp h
  obtain ⟨a, ha⟩ := exists_isVC γ hγ
  refine ⟨a, ⟨γ, hγ, ha⟩, ?_⟩
  have hfin : Finite C'.1 := Nat.finite_of_card_ne_zero (by rw [C'.2.2]; exact NeZero.ne n)
  refine AddSubgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨T, hTC, rfl⟩
    obtain ⟨T', hT', e⟩ := hT T hTC
    have : a T = T' := eq_of_heq ((ha T).symm.trans e)
    show a T ∈ C'.1
    rw [this]
    exact hT'
  · rw [C'.2.2, ← Nat.card_congr (C.1.equivMapOfInjective a.toAddMonoidHom a.injective).toEquiv, C.2.2]

/-- **The second degeneracy map at `(E, C, D)` is `(V, ψ(C))`, for every rational quotient `ψ : E → V` by `D`.** -/
theorem beta_join (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime)
    (hc : N.Coprime ℓ) (hℓN : ¬ ℓ ∣ N) (hq'ℓ : ¬ q' ∣ ℓ) (hNℓ : ((N * ℓ : ℕ) : κ) ≠ 0) (E : WeierstrassCurve κ)
    [E.IsElliptic] (C : Cyc E.toAffine.Point N) (D : Ord E.toAffine.Point ℓ) (Q : IsogQuot E D.1 ℓ)
    (hb : (betaMS κ N ℓ).toRingHom.IsIntegral) :
    (moduliPlace κ (N * ℓ) E (join hℓ hc (C, D)).1).restrictAlong (betaMS κ N ℓ) hb =
      moduliPlace κ N Q.V (C.1.map Q.φ) := by
  have hN0 : (N : κ) ≠ 0 := cast_ne_zero_of_cast_mul_ne_zero hNℓ
  have hℓ0 : (ℓ : κ) ≠ 0 := fun h => hNℓ (by rw [Nat.cast_mul, h, mul_zero])
  have := Q.ell
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨R, hR, hRo⟩ := exists_gen D.1 (isAddCyclic_of_prime_card D.2) D.2
  obtain ⟨A, hA, φ, hφ, hker, ⟨φ', hφ', h1, h2⟩, hlaw⟩ := quotient_package N ℓ hℓ hNℓ E R hRo
  have hkD : φ.ker = D.1 := hker.trans hR
  have hkc : Nat.card φ.ker = ℓ := by rw [hkD]; exact D.2
  have hkc' : Nat.card Q.φ.ker = ℓ := by rw [Q.ker_eq]; exact D.2
  obtain ⟨ρ, hρ, hρe⟩ := exists_comp_eq_of_dualPair_vendored q' φ hφ φ' hφ' ℓ hq'ℓ h1 h2 Q.φ Q.mem
    (fun P hP => AddMonoidHom.mem_ker.mp (by rw [Q.ker_eq, ← hkD]; exact hP))
  obtain ⟨ρ', hρ', hρ'e⟩ := exists_comp_eq_of_dualPair_vendored q' Q.φ Q.mem Q.φ' Q.mem' ℓ hq'ℓ Q.comp_left
    Q.comp_right φ hφ (fun P hP => AddMonoidHom.mem_ker.mp (by rw [hkD, ← Q.ker_eq]; exact hP))
  have hs := WeierstrassCurve.surjective_of_mem_rationalHomSet κ hφ
    (RH.HeckeMatchLevelOne.ne_zero_of_natCard_ker E ℓ hℓ hℓ0 φ hkc)
  have hs' := WeierstrassCurve.surjective_of_mem_rationalHomSet κ Q.mem
    (RH.HeckeMatchLevelOne.ne_zero_of_natCard_ker E ℓ hℓ hℓ0 Q.φ hkc')
  have L : ∀ P, ρ (φ P) = Q.φ P := fun P => (DFunLike.congr_fun hρe P).symm
  have L' : ∀ P, ρ' (Q.φ P) = φ P := fun P => (DFunLike.congr_fun hρ'e P).symm
  have i1 : ∀ P, ρ' (ρ P) = P := by
    intro P
    obtain ⟨P, rfl⟩ := hs P
    exact (congrArg ρ' (L P)).trans (L' P)
  have i2 : ∀ P, ρ (ρ' P) = P := by
    intro P
    obtain ⟨P, rfl⟩ := hs' P
    exact (congrArg ρ (L' P)).trans (L P)
  obtain ⟨γ, hγ, hpt⟩ := exists_variableChange_points A Q.V ρ hρ ρ' hρ' (AddMonoidHom.ext i1) (AddMonoidHom.ext i2)
  let a : A.toAffine.Point ≃+ Q.V.toAffine.Point :=
    { toFun := ρ, invFun := ρ', left_inv := i1, right_inv := i2, map_add' := map_add ρ }
  let CA : Cyc A.toAffine.Point N :=
    ⟨C.1.map φ, isAddCyclic_map_and_natCard_map_vendored φ ℓ N hℓ hℓN hkc C.1 C.2.1 C.2.2⟩
  let CV : Cyc Q.V.toAffine.Point N :=
    ⟨C.1.map Q.φ, isAddCyclic_map_and_natCard_map_vendored Q.φ ℓ N hℓ hℓN hkc' C.1 C.2.1 C.2.2⟩
  have hRD : R ∈ D.1 := hR ▸ AddSubgroup.mem_zmultiples R
  refine (hlaw hb (join hℓ hc (C, D)) (AddSubgroup.mem_sup_right hRD) CA ?_).trans
    (place_eq_of_isVC N hN0 a ⟨γ, hγ, hpt⟩ CA CV ?_)
  · intro T hT
    obtain ⟨c, hcC, d, hd, rfl⟩ := AddSubgroup.mem_sup.mp hT
    have hd0 : φ d = 0 := AddMonoidHom.mem_ker.mp (hkD ▸ hd)
    rw [map_add, hd0, add_zero]
    exact AddSubgroup.mem_map_of_mem φ hcC
  · show (C.1.map φ).map a.toAddMonoidHom = C.1.map Q.φ
    rw [AddSubgroup.map_map]
    congr 1
    exact AddMonoidHom.ext L

open Classical in
/-- The entry of the Hecke matrix, with the two maps of the roof exchanged. -/
theorem entry_eq_finsum (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (N ℓ : ℕ) [NeZero N] [NeZero ℓ] [Fact ℓ.Prime]
    (hq'N : ¬ q' ∣ N) (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (x y : ↥(ssPlaces q' N κ)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ y x =
      ∑ᶠ W : Place κ (charLDegeneracyRoof κ N ℓ),
        if W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 ∧ W.restrictAlong (heckeBetaC κ N ℓ) hβ = y.1 then
          (W.ramificationIndexAlong (heckeAlphaC κ N ℓ) : ℤ) else 0 := by
  obtain ⟨σ, hσα, hσβ⟩ :=
    (exists_algEquiv_modularFunctionFieldC_swap_and_charLDegeneracyRoof_swap κ q' N hq'N ℓ hℓq').2.2 hℓN
  rw [ssHeckeMatrixC, Matrix.of_apply, ← finsum_comp_equiv (autPlace σ)]
  refine finsum_congr fun W => ?_
  rw [restrictAlong_autPlace σ hβ hα hσα W, restrictAlong_autPlace σ hα hβ hσβ W,
    ramificationIndexAlong_autPlace σ hσα W, inertiaDegAlong_heckeAlphaC_eq_one κ N ℓ hα, Nat.cast_one, mul_one]

/-- The moduli place of `(E, C)`, on the field of level `N`, is the place that `HeckeMatch` reads. -/
theorem transport_eC_eq_resVS {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hNℓ : ((N * ℓ : ℕ) : κ) ≠ 0) (E : WeierstrassCurve κ)
    (C : AddSubgroup E.toAffine.Point) :
    (transport (eC hNℓ) (moduliPlace κ N E C)).toValuationSubring = resVS κ N E C := by
  ext z
  exact Iff.rfl

set_option maxHeartbeats 8000000 in
/-- **The Hecke column counts neighbours, at every level** (`HeckeMatch.geomFibreCount`). -/
theorem geomFibreCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N) (ℓ : ℕ)
    [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral) :
    GeomFibreCount q' κ N ℓ hα hβ := by
  classical
  intro E _ C hCc hCN x hx Q g hg y
  have hℓ : ℓ.Prime := Fact.out
  have hc : N.Coprime ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓN).symm
  have hq'ℓ : ¬ q' ∣ ℓ := fun h => hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ).mp h).symm
  have hℓ0 : (ℓ : κ) ≠ 0 := fun h => hq'ℓ ((CharP.cast_eq_zero_iff κ q' ℓ).mp h)
  have hN0 : (N : κ) ≠ 0 := fun h => hq'N ((CharP.cast_eq_zero_iff κ q' N).mp h)
  have hNℓ : ((N * ℓ : ℕ) : κ) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hN0 hℓ0
  have : HasPrincipalDivisors κ (charLDegeneracyRoof κ N ℓ) := hasPrincipalDivisors_charLDegeneracyRoof κ N ℓ hN0 hℓ0
  have hι : (inclMS κ N ℓ).toRingHom.IsIntegral :=
    isIntegral_of_comm (eC hNℓ) (eR hNℓ) (heckeAlphaC κ N ℓ) (inclMS κ N ℓ) (heckeAlphaC_eC hNℓ) hα
  have hb : (betaMS κ N ℓ).toRingHom.IsIntegral :=
    isIntegral_of_comm (eC hNℓ) (eR hNℓ) (heckeBetaC κ N ℓ) (betaMS κ N ℓ) (heckeBetaC_eC hNℓ) hβ
  let P := E.toAffine.Point
  let C₀ : Cyc P N := ⟨C, hCc, hCN⟩
  let G : Cyc P N → Place κ (modularFunctionFieldC κ N) := fun C' => transport (eC hNℓ) (moduliPlace κ N E C'.1)
  let F : Cyc P (N * ℓ) → Place κ (charLDegeneracyRoof κ N ℓ) :=
    fun H => transport (eR hNℓ) (moduliPlace κ (N * ℓ) E H.1)
  have hxG : x.1 = G C₀ := Place.ext (hx.trans (transport_eC_eq_resVS hNℓ E C).symm)
  have hGi : ∀ C₁ C₂ : Cyc P N, G C₁ = G C₂ ↔ moduliPlace κ N E C₁.1 = moduliPlace κ N E C₂.1 := fun C₁ C₂ =>
    (transport_injective (eC hNℓ)).eq_iff
  obtain ⟨hM1, -, -, hM4⟩ := orbitClauses_modPi κ N hN0
  obtain ⟨-, hN2, -, hN4⟩ := orbitClauses_modPi κ (N * ℓ) hNℓ
  -- the two degeneracy maps on a pair
  have hαF : ∀ (C' : Cyc P N) (D : Ord P ℓ),
      (F (join hℓ hc (C', D))).restrictAlong (heckeAlphaC κ N ℓ) hα = G C' := by
    intro C' D
    refine (restrictAlong_transport (eC hNℓ) (eR hNℓ) (heckeAlphaC κ N ℓ) (inclMS κ N ℓ) (heckeAlphaC_eC hNℓ) hα hι
      _).trans ?_
    exact congrArg (transport (eC hNℓ)) (alphaLaw_modPi κ N ℓ hNℓ E hι (join hℓ hc (C', D)) C'
      (fun T hT => nsmul_mem_of_mem_join D.2 hT))
  have hβF : ∀ D : Ord P ℓ, (F (join hℓ hc (C₀, D))).restrictAlong (heckeBetaC κ N ℓ) hβ = (g D).1 := by
    intro D
    refine (restrictAlong_transport (eC hNℓ) (eR hNℓ) (heckeBetaC κ N ℓ) (betaMS κ N ℓ) (heckeBetaC_eC hNℓ) hβ hb
      _).trans ?_
    refine (congrArg (transport (eC hNℓ))
      (beta_join q' N ℓ hℓ hc hℓN hq'ℓ hNℓ E C₀ D (Q D) hb)).trans (Place.ext ?_)
    exact (transport_eC_eq_resVS hNℓ (Q D).V (C.map (Q D).φ)).trans (hg D).symm
  -- the number of `C'` at the point `x`
  set m : ℕ := Nat.card {C' : Cyc P N // moduliPlace κ N E C'.1 = moduliPlace κ N E C₀.1} with hm
  have hordx : (G C₀).ord (jGeomGen κ N - algebraMap κ (modularFunctionFieldC κ N) E.j) = (m : ℤ) := by
    show (transport (eC hNℓ) (moduliPlace κ N E C₀.1)).ord _ = _
    rw [← eC_jF_sub hNℓ, ord_transport]
    exact hM4 E C₀
  have hmpos : (0 : ℤ) < m := by
    have h := hM1 E C₀
    rw [hM4 E C₀] at h
    exact h
  have hordα : ∀ W : Place κ (charLDegeneracyRoof κ N ℓ),
      W.ord (heckeAlphaC κ N ℓ (jGeomGen κ N) - algebraMap κ (charLDegeneracyRoof κ N ℓ) E.j) =
        W.ramificationIndexAlong (heckeAlphaC κ N ℓ) * (W.restrictAlong (heckeAlphaC κ N ℓ) hα).ord
          (jGeomGen κ N - algebraMap κ (modularFunctionFieldC κ N) E.j) := by
    intro W
    rw [← Place.ord_restrictAlong, map_sub, AlgHom.commutes]
  have hepos : ∀ W : Place κ (charLDegeneracyRoof κ N ℓ), 0 < W.ramificationIndexAlong (heckeAlphaC κ N ℓ) := by
    intro W
    letI := algebraAlong (heckeAlphaC κ N ℓ)
    have := isIntegral_along (heckeAlphaC κ N ℓ) hα
    exact W.ramificationIndex_pos
  have hsurj : ∀ W : Place κ (charLDegeneracyRoof κ N ℓ), W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 →
      ∃ H, F H = W := by
    intro W hW
    have h1 : 0 < W.ord (heckeAlphaC κ N ℓ (jGeomGen κ N) - algebraMap κ (charLDegeneracyRoof κ N ℓ) E.j) := by
      rw [hordα, hW, hxG, hordx]
      exact mul_pos (by exact_mod_cast hepos W) hmpos
    have h2 : 0 < (transport (eR hNℓ).symm W).ord
        (jF κ (N * ℓ) - algebraMap κ (modularFunctionFieldFullC κ (N * ℓ)) E.j) := by
      rwa [ord_transport_symm, eR_jF_sub]
    obtain ⟨H, hH⟩ := hN2 E _ h2
    refine ⟨H, ?_⟩
    show transport (eR hNℓ) (moduliPlace κ (N * ℓ) E H.1) = W
    rw [show moduliPlace κ (N * ℓ) E H.1 = transport (eR hNℓ).symm W from hH, transport_transport_symm]
  have hfib : ∀ W : Place κ (charLDegeneracyRoof κ N ℓ), W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 →
      (m : ℤ) * W.ramificationIndexAlong (heckeAlphaC κ N ℓ) = (Nat.card {H : Cyc P (N * ℓ) // F H = W} : ℤ) := by
    intro W hW
    obtain ⟨H, rfl⟩ := hsurj W hW
    have h1 := hordα (F H)
    rw [hW, hxG, hordx] at h1
    have h2 : (F H).ord (heckeAlphaC κ N ℓ (jGeomGen κ N) - algebraMap κ (charLDegeneracyRoof κ N ℓ) E.j) =
        (Nat.card {H' : Cyc P (N * ℓ) // F H' = F H} : ℤ) := by
      show (transport (eR hNℓ) (moduliPlace κ (N * ℓ) E H.1)).ord _ = _
      rw [← eR_jF_sub hNℓ, ord_transport]
      refine (hN4 E H).trans ?_
      congr 1
      exact (natCard_fibre_comp (transport (eR hNℓ)) (transport_injective (eR hNℓ))
        (fun H' : Cyc P (N * ℓ) => moduliPlace κ (N * ℓ) E H'.1) H).symm
    rw [← h2, h1, mul_comm]
  -- the column, times `m`, counts cyclic subgroups of order `N ℓ`
  set T : Finset (Place κ (charLDegeneracyRoof κ N ℓ)) := Place.fiberAlong (heckeAlphaC κ N ℓ) hα x.1 with hT
  have hmemT : ∀ W, W ∈ T ↔ W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 := fun W => Place.mem_fiberAlong
  have hleft : (m : ℤ) * ssHeckeMatrixC q' κ N ℓ hα hβ y x =
      (Nat.card {H : Cyc P (N * ℓ) // (F H).restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 ∧
        (F H).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1} : ℤ) := by
    rw [entry_eq_finsum q' N ℓ hq'N hℓq' hℓN hα hβ x y]
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
      intro W hW
      rw [Function.mem_support] at hW
      rw [Finset.mem_coe, hmemT]
      by_contra hx'
      exact hW (if_neg fun h => hx' h.1))]
    set T' := T.filter (fun W => W.restrictAlong (heckeBetaC κ N ℓ) hβ = y.1) with hT'
    have hLHS : (∑ W ∈ T, if W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 ∧
          W.restrictAlong (heckeBetaC κ N ℓ) hβ = y.1 then (W.ramificationIndexAlong (heckeAlphaC κ N ℓ) : ℤ) else 0) =
        ∑ W ∈ T', (W.ramificationIndexAlong (heckeAlphaC κ N ℓ) : ℤ) := by
      rw [hT', Finset.sum_filter]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hWx := (hmemT W).mp hW
      by_cases hWy : W.restrictAlong (heckeBetaC κ N ℓ) hβ = y.1
      · rw [if_pos ⟨hWx, hWy⟩, if_pos hWy]
      · rw [if_neg fun h => hWy h.2, if_neg hWy]
    rw [hLHS, Finset.mul_sum]
    have hT'x : ∀ W ∈ T', W.restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 := fun W hW =>
      (hmemT W).mp (Finset.mem_filter.mp hW).1
    have hfin : ∀ W : T', Finite {H : Cyc P (N * ℓ) // F H = W.1} := by
      intro W
      apply Nat.finite_of_card_ne_zero
      have h1 := hfib W.1 (hT'x W.1 W.2)
      have h2 : (0 : ℤ) < m * W.1.ramificationIndexAlong (heckeAlphaC κ N ℓ) :=
        mul_pos hmpos (by exact_mod_cast hepos W.1)
      omega
    have hsigma : Nat.card {H : Cyc P (N * ℓ) // (F H).restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 ∧
          (F H).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1} =
        Nat.card (Σ W : T', {H : Cyc P (N * ℓ) // F H = W.1}) :=
      Nat.card_congr
        { toFun := fun H => ⟨⟨F H.1, Finset.mem_filter.mpr ⟨(hmemT _).mpr H.2.1, H.2.2⟩⟩, H.1, rfl⟩
          invFun := fun p => ⟨p.2.1, by rw [p.2.2]; exact ⟨hT'x _ p.1.2, (Finset.mem_filter.mp p.1.2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun p => Sigma.subtype_ext (Subtype.ext p.2.2) rfl }
    rw [hsigma, Nat.card_sigma, Finset.sum_coe_sort T' (fun W => Nat.card {H : Cyc P (N * ℓ) // F H = W}),
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun W hW => hfib W (hT'x W hW)
  -- and so does `m` times the number of neighbours
  have hpair : ∀ C' : {C' : Cyc P N // moduliPlace κ N E C'.1 = moduliPlace κ N E C₀.1},
      Nonempty ({D : Ord P ℓ // (F (join hℓ hc (C'.1, D))).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1} ≃
        {D : Ord P ℓ // g D = y}) := by
    intro C'
    obtain ⟨a, ha, hCa⟩ := exists_isVC_of_place_eq N hN0 C'.1 C₀ C'.2
    refine ⟨(ordMap a).subtypeEquiv fun D => ?_⟩
    have h1 : F (join hℓ hc (C'.1, D)) = F (join hℓ hc (C₀, ordMap a D)) := by
      refine congrArg (transport (eR hNℓ)) (place_eq_of_isVC (N * ℓ) hNℓ a ha _ _ ?_)
      show (C'.1.1 ⊔ D.1).map a.toAddMonoidHom = C₀.1 ⊔ D.1.map a.toAddMonoidHom
      rw [AddSubgroup.map_sup, hCa]
    rw [h1, hβF]
    exact Subtype.ext_iff.symm
  have hright : Nat.card {H : Cyc P (N * ℓ) // (F H).restrictAlong (heckeAlphaC κ N ℓ) hα = x.1 ∧
        (F H).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1} = m * Nat.card {D : Ord P ℓ // g D = y} := by
    rw [hm, ← Nat.card_prod]
    refine Nat.card_congr (Equiv.trans (((joinEquiv hℓ (NeZero.ne N) hc).subtypeEquiv (p := fun p =>
      moduliPlace κ N E p.1.1 = moduliPlace κ N E C₀.1 ∧
        (F (join hℓ hc p)).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1) fun p => ?_).symm) ?_)
    · refine and_congr ?_ Iff.rfl
      show _ ↔ (F (join hℓ hc (p.1, p.2))).restrictAlong (heckeAlphaC κ N ℓ) hα = x.1
      rw [hαF, hxG, hGi]
    · refine Equiv.trans (β := Σ C' : {C' : Cyc P N // moduliPlace κ N E C'.1 = moduliPlace κ N E C₀.1},
          {D : Ord P ℓ // (F (join hℓ hc (C'.1, D))).restrictAlong (heckeBetaC κ N ℓ) hβ = y.1})
        { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
          invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2, s.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } ?_
      exact (Equiv.sigmaCongrRight fun C' => (hpair C').some).trans (Equiv.sigmaEquivProd _ _)
  refine mul_left_cancel₀ hmpos.ne' (hleft.trans ?_)
  rw [hright, Nat.cast_mul]

/-- **The supersingular Hecke matrix of every level is the matrix of right ideal classes of its Eichler order**
(`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`). -/
theorem ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  RH.HeckeMatchLevelOne.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount q' X₁ hss a b hdef
    Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ
    (geomFibreCount q' N hq'N ℓ hℓq' hℓN hα hβ) i j

end RH.FibreCount

#print axioms RH.FibreCount.geomFibreCount
#print axioms RH.FibreCount.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet
