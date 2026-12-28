import Vendor.Whole.Dec27.PastExtremal.HeckeMatrix
import Vendor.FLT.Definitions.Def_AlgebraicCurve_StandardAnnulus
import Vendor.FLT.Theorems.Thm_ModularCurve_inertiaDegAlong_heckeAlphaC_eq_one
import Vendor.FLT.Theorems.Thm_ModularCurve_finiteAlong_heckeAlphaC
import Vendor.FLT.Theorems.Thm_ModularCurve_separableAlong_heckeAlphaC_heckeBetaC
import Vendor.FLT.Theorems.Thm_ModularCurve_finrankAlong_heckeAlphaC_residueField_eq_add_one
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_ord_norm_eq_sum_fiberOver_of_isSeparable
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_ord_norm_sub_eq_ord_eval
import Vendor.FLT.Theorems.Thm_ModularCurve_swapBivar_eq_of_evalSymm
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_evalSymm_of_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos
import Vendor.FLT.Theorems.Thm_ModularCurve_placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth

/-!
# The supersingular network's entry is a root multiplicity

Tom, 2026-12-28: "Prove EntryMult".

At a level `p ≥ 5` over a valuation ring of `ℚ̄` and a prime `ℓ ≠ p`, the FLT body's entry `ssHeckeMatrixC (y, x)` (the
places `W` of the roof `κ(j, j_ℓ)` over `x` by `β` and `y` by `α`, weighted by `e_β`) is the multiplicity of `j(y)` as a
root of `Φ_ℓ(j(x), Y)`:

* along `α : κ(j) ⊂ κ(j, j_ℓ)`, `ord_W(j_ℓ − j(x)) = e_β(W)` if `W` lies over `x` by `β` and `0` otherwise
  (`ord_g_of_over`), so the entry is `Σ_{W over y} ord_W(j_ℓ − j(x))`;
* the norm formula (`ord_norm_eq_sum_fiberOver_of_isSeparable`, with `finiteAlong_heckeAlphaC`,
  `separableAlong_heckeAlphaC_heckeBetaC`, `inertiaDegAlong_heckeAlphaC_eq_one`) makes it `ord_y N(j_ℓ − j(x))`;
* the roof is `κ(j)(j_ℓ)` (`top_le_adjoin`) of degree `ℓ + 1` (`finrankAlong_heckeAlphaC_residueField_eq_add_one`), so
  the minimal polynomial of `j_ℓ` is `Φ_ℓ(j, T)` and `ord_y N(j_ℓ − j(x)) = ord_y Φ_ℓ(j, j(x))`
  (`ord_norm_sub_eq_ord_eval`);
* `ord_y` of a polynomial in `j` is its root multiplicity at `j(y)` (`ord_aeval`), and `Φ_ℓ` is symmetric
  (`swapBivar_eq_of_evalSymm`).

**`entry_eq_rootMult`**, and with `HeckeMatrix` **`serreMoments_supersingular`**: Serre's law for the supersingular
networks, `SerreMoments ℓ` for every prime `ℓ`, with no hypothesis left.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicCurve ModularCurve Polynomial Filter RationalFunctionField

namespace RH.PastExtremal.EntryMult

open RH.PastExtremal RH.PastExtremal.HeckeMatrix RH.PastExtremal.SupersingularSerre

/-! ## Places of level one (the dual-pair proof's dictionary, copied) -/

section Dictionary

variable {κ : Type} [Field κ] [DecidableEq κ]

theorem eq_iff_of_ord_pos (q' : ℕ) {P : Place κ (modularFunctionFieldC κ 1)} {c : κ}
    (h : 0 < P.ord (jGeomGen κ 1 - algebraMap κ (modularFunctionFieldC κ 1) c)) (y : ↥(ssPlaces q' 1 κ)) :
    P = y.1 ↔ c = (y.1).evalAt (jGeomGen κ 1) := by
  have hP := ModularCurve.eq_charLGeomPlaceOfPoint_of_ord_pos h
  have hy : y.1 = charLGeomPlaceOfPoint κ ((y.1).evalAt (jGeomGen κ 1)) :=
    ModularCurve.eq_charLGeomPlaceOfPoint_of_ord_pos (IsSupersingularPlace.isCentreOf_evalAt y.2).1
  constructor
  · intro e; exact charLGeomPlaceOfPoint_injective κ (hP.symm.trans (e.trans hy))
  · intro e; rw [hP, e]; exact hy.symm

theorem ord_jGeomGen_sub_evalAt (q' : ℕ) (x : ↥(ssPlaces q' 1 κ)) :
    (x.1).ord (jGeomGen κ 1 - algebraMap κ (modularFunctionFieldC κ 1) ((x.1).evalAt (jGeomGen κ 1))) = 1 := by
  have h := (placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth
    ((x.1).evalAt (jGeomGen κ 1))).1
  have hx : x.1 = charLGeomPlaceOfPoint κ ((x.1).evalAt (jGeomGen κ 1)) :=
    ModularCurve.eq_charLGeomPlaceOfPoint_of_ord_pos (IsSupersingularPlace.isCentreOf_evalAt x.2).1
  rw [← hx] at h
  unfold placeRamificationJ at h
  omega

end Dictionary

/-! ## The roof over `κ(j)` -/

section Roof

variable {κ : Type} [Field κ] [DecidableEq κ] {ℓ : ℕ} [NeZero ℓ]

/-- `Φ_ℓ(j, j_ℓ) = 0` in the roof. -/
theorem phi_roof (d : ModularPolynomialData ℓ) :
    d.Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom (charLDegeneracyRoof κ 1 ℓ))
      (heckeAlphaC κ 1 ℓ (jGeomGen κ 1))) (heckeBetaC κ 1 ℓ (jGeomGen κ 1)) = 0 := by
  set R := charLDegeneracyRoof κ 1 ℓ
  set f : R →+* LaurentSeries κ := R.val.toRingHom
  have hinj : Function.Injective f := Subtype.val_injective
  apply hinj
  rw [map_zero, Polynomial.hom_eval₂]
  have e : f.comp (Polynomial.eval₂RingHom (Int.castRingHom R) (heckeAlphaC κ 1 ℓ (jGeomGen κ 1))) =
      (Polynomial.aeval (R := ℤ) (jqNModC κ 1)).toRingHom := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Polynomial.aeval_X]
    rw [jqNModC_one]; rfl
  rw [e]
  have h := ModularPolynomialData.eval_jqNModC_mul_eq_zero d κ 1
  rw [show jqNModC κ (1 * ℓ) = jqNModC κ ℓ from TraceBound.jqNModC_congr κ (one_mul ℓ)] at h
  exact h

/-- **`j_ℓ` is integral over `j`** at every place of the roof where `j` is. -/
theorem jl_mem (d : ModularPolynomialData ℓ) (W : Place κ (charLDegeneracyRoof κ 1 ℓ))
    (hj : heckeAlphaC κ 1 ℓ (jGeomGen κ 1) ∈ W.toValuationSubring) :
    heckeBetaC κ 1 ℓ (jGeomGen κ 1) ∈ W.toValuationSubring := by
  have hfac : Polynomial.eval₂RingHom (Int.castRingHom (charLDegeneracyRoof κ 1 ℓ)) (heckeAlphaC κ 1 ℓ (jGeomGen κ 1)) =
      (SubringClass.subtype W.toValuationSubring).comp
        (Polynomial.eval₂RingHom (Int.castRingHom W.toValuationSubring) ⟨_, hj⟩) := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp
  refine W.mem_of_eval_monic_eq_zero
    (P := d.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (charLDegeneracyRoof κ 1 ℓ)) (heckeAlphaC κ 1 ℓ (jGeomGen κ 1))))
    (d.monic.map _) (fun i => ?_) ?_
  · rw [Polynomial.coeff_map, hfac, RingHom.comp_apply]
    exact SetLike.coe_mem _
  · rw [Polynomial.eval_map]
    exact phi_roof d

end Roof


/-! ## `ord` of a polynomial in `j` at a place of level one -/

section OrdPoly

theorem ord_multiset_prod {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) (s : Multiset F)
    (hs : ∀ f ∈ s, f ≠ 0) : v.ord s.prod = (s.map v.ord).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Place.ord_one]
  | cons f s ih =>
    have hf : f ≠ 0 := hs f (Multiset.mem_cons_self f s)
    have hs' : ∀ g ∈ s, g ≠ 0 := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    rw [Multiset.prod_cons, Place.ord_mul v hf (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs',
      Multiset.map_cons, Multiset.sum_cons]

theorem sum_ite_eq_count {K : Type*} [DecidableEq K] (a : K) (s : Multiset K) :
    (s.map fun b => if a = b then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h, Ne.symm h]

/-- **At a point of the line, `ord` of a polynomial is its root multiplicity.** -/
theorem ord_point_poly {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (a : K) {h : K[X]} (h0 : h ≠ 0) :
    (RationalFunctionField.placeOfPoint K a).ord (algebraMap K[X] (RatFunc K) h) = h.rootMultiplicity a := by
  have hs := IsAlgClosed.splits h
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  conv_lhs => rw [hs.eq_prod_roots]
  have hne : ∀ f ∈ (h.roots.map fun b => X - C b).map (algebraMap K[X] (RatFunc K)), f ≠ 0 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hf
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hg
    exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b)
  rw [map_mul, Place.ord_mul _ ((map_ne_zero_iff _ hinj).2 (C_ne_zero.2 hlc))
      ((map_multiset_prod (algebraMap K[X] (RatFunc K)) _) ▸ Multiset.prod_ne_zero fun h0' => hne 0 h0' rfl),
    AlgebraicCurve.StandardAnnulus.ord_placeOfPoint_C a hlc, zero_add, map_multiset_prod, ord_multiset_prod _ _ hne, Multiset.map_map,
    Multiset.map_map]
  have : (((placeOfPoint K a).ord ∘ ⇑(algebraMap K[X] (RatFunc K))) ∘ fun b => X - C b) =
      fun b => if a = b then (1 : ℤ) else 0 := by
    funext b
    simp only [Function.comp]
    exact AlgebraicCurve.StandardAnnulus.ord_placeOfPoint_X_sub_C a b
  rw [this, sum_ite_eq_count, count_roots]

theorem ratFuncEquiv_X (K : Type*) [Field K] : ratFuncEquivCharLOneC K RatFunc.X = jGeomGen K 1 := by
  apply Subtype.ext
  show ((RatFunc.algEquivOfTranscendental (jqModC K) (transcendental_jqModC K) RatFunc.X :
    IntermediateField.adjoin K {jqModC K}) : LaurentSeries K) = jqModC K
  rw [RatFunc.algEquivOfTranscendental_X]

/-- **At a supersingular place of level one, `ord` of a polynomial in `j` is its root multiplicity at `j(y)`.** -/
theorem ord_aeval {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (q' : ℕ) (y : ↥(ssPlaces q' 1 K))
    {h : K[X]} (h0 : h ≠ 0) :
    y.1.ord (Polynomial.aeval (jGeomGen K 1) h) = h.rootMultiplicity (y.1.evalAt (jGeomGen K 1)) := by
  set a := y.1.evalAt (jGeomGen K 1)
  have hy : y.1 = charLGeomPlaceOfPoint K a :=
    ModularCurve.eq_charLGeomPlaceOfPoint_of_ord_pos (IsSupersingularPlace.isCentreOf_evalAt y.2).1
  have halg : (Polynomial.aeval (RatFunc.X : RatFunc K)) = IsScalarTower.toAlgHom K K[X] (RatFunc K) :=
    Polynomial.algHom_ext (by simp [RatFunc.algebraMap_X])
  have he : Polynomial.aeval (jGeomGen K 1) h = ratFuncEquivCharLOneC K (algebraMap K[X] (RatFunc K) h) := by
    rw [← ratFuncEquiv_X, Polynomial.aeval_algEquiv, AlgHom.comp_apply, halg]
    rfl
  rw [hy, he, charLGeomPlaceOfPoint, charLGeomPlaceEquiv]
  rw [show (Place.congrEquiv (ratFuncEquivCharLOneC K).toRingEquiv (fun a => (ratFuncEquivCharLOneC K).commutes a))
      (placeOfPoint K a) = Place.congrRingEquiv (ratFuncEquivCharLOneC K).toRingEquiv
        (fun a => (ratFuncEquivCharLOneC K).commutes a) (placeOfPoint K a) from rfl]
  rw [show (ratFuncEquivCharLOneC K) (algebraMap K[X] (RatFunc K) h) =
      (ratFuncEquivCharLOneC K).toRingEquiv (algebraMap K[X] (RatFunc K) h) from rfl,
    Place.ord_congrRingEquiv, ord_point_poly a h0]

end OrdPoly

/-! ## The entry -/

section Entry

theorem eval_swap (Φ : Polynomial (Polynomial ℤ)) {S : Type*} [CommRing S] (a b : S) :
    Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) a) b =
      (swapBivar Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) b) a := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom S) b) a).comp swapBivar =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom S) a) b := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp [swapBivar_C_X]
    · simp [swapBivar_X]
  have := congrArg (fun f => f Φ) h
  simpa using this.symm

theorem phi_symm {ℓ : ℕ} [Fact ℓ.Prime] (d : ModularPolynomialData ℓ) {S : Type*} [CommRing S] (a b : S) :
    d.Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) a) b =
      d.Φ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) b) a := by
  rw [eval_swap, swapBivar_eq_of_evalSymm (ModularPolynomialData.evalSymm_of_prime ℓ d)]

end Entry

/-! ## The roof is generated by `j_ℓ` -/

section Gen

variable {κ : Type} [Field κ] [DecidableEq κ] {ℓ : ℕ} [NeZero ℓ]

theorem top_le_adjoin :
    letI := algebraAlong (heckeAlphaC κ 1 ℓ)
    (⊤ : IntermediateField (modularFunctionFieldC κ 1) (charLDegeneracyRoof κ 1 ℓ)) ≤
      IntermediateField.adjoin (modularFunctionFieldC κ 1) {heckeBetaC κ 1 ℓ (jGeomGen κ 1)} := by
  letI := algebraAlong (heckeAlphaC κ 1 ℓ)
  haveI := isScalarTower_along (heckeAlphaC κ 1 ℓ)
  set T := (IntermediateField.adjoin (modularFunctionFieldC κ 1)
    {heckeBetaC κ 1 ℓ (jGeomGen κ 1)}).restrictScalars κ
  have hle : charLDegeneracyRoof κ 1 ℓ ≤ T.map (charLDegeneracyRoof κ 1 ℓ).val := by
    unfold charLDegeneracyRoof
    rw [IntermediateField.adjoin_le_iff]
    have hα : ∀ f : modularFunctionFieldC κ 1, ((f : LaurentSeries κ)) ∈ T.map (charLDegeneracyRoof κ 1 ℓ).val :=
      fun f => ⟨heckeAlphaC κ 1 ℓ f, IntermediateField.algebraMap_mem _ f, by simp⟩
    have hβ : jqNModC κ ℓ ∈ T.map (charLDegeneracyRoof κ 1 ℓ).val :=
      ⟨heckeBetaC κ 1 ℓ (jGeomGen κ 1), IntermediateField.subset_adjoin _ _ rfl, rfl⟩
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hα (jGeomGen κ 1)
    · have h1 := hα (jGeomGen κ 1)
      rw [show ((jGeomGen κ 1 : modularFunctionFieldC κ 1) : LaurentSeries κ) = jqNModC κ 1 from
        (jqNModC_one κ).symm] at h1
      exact h1
    · exact hβ
    · have h1 := hβ
      rw [← TraceBound.jqNModC_congr κ (one_mul ℓ)] at h1
      exact h1
  intro u _
  obtain ⟨t, ht, htu⟩ := hle u.2
  have : t = u := Subtype.ext htu
  rw [← this]
  exact ht

end Gen

/-! ## The entry is a root multiplicity -/

section Main

/-- **The supersingular network's entry is a root multiplicity**, at a level `p ≥ 5` over a valuation ring of `ℚ̄` and a
prime `ℓ ≠ p`: `ssHeckeMatrixC (y, x) = mult_{j(y)} Φ_ℓ(j(x), Y)`. -/
theorem entry_eq_rootMult {p : ℕ} (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓp : ℓ ≠ p)
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (d : ModularPolynomialData ℓ)
    (x y : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x =
      ((fibrePoly d.Φ (x.1.evalAt (jGeomGen _ 1))).rootMultiplicity (y.1.evalAt (jGeomGen _ 1)) : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  set F := modularFunctionFieldC (IsLocalRing.ResidueField A) 1
  set R := charLDegeneracyRoof (IsLocalRing.ResidueField A) 1 ℓ
  letI : Algebra F R := algebraAlong (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ)
  haveI : IsScalarTower (IsLocalRing.ResidueField A) F R := isScalarTower_along (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ)
  haveI : Module.Finite F R := finiteAlong_heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ
  have hpℓ : ¬ p ∣ 1 * ℓ := by
    rw [one_mul]; intro h; exact hℓp ((Nat.prime_dvd_prime_iff_eq hp Fact.out).1 h).symm
  haveI : Algebra.IsSeparable F R := (separableAlong_heckeAlphaC_heckeBetaC (IsLocalRing.ResidueField A) (ℓ := p) 1 ℓ hpℓ).1
  haveI : Algebra.IsIntegral F R := isIntegral_along (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) hα
  set c : (IsLocalRing.ResidueField A) := x.1.evalAt (jGeomGen (IsLocalRing.ResidueField A) 1)
  set xb : R := heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ (jGeomGen (IsLocalRing.ResidueField A) 1)
  set g : R := xb - algebraMap F R (algebraMap (IsLocalRing.ResidueField A) F c)
  have hgβ : g = heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ (jGeomGen (IsLocalRing.ResidueField A) 1 - algebraMap (IsLocalRing.ResidueField A) F c) := by
    rw [map_sub, AlgHom.commutes]
    show xb - algebraMap F R (algebraMap (IsLocalRing.ResidueField A) F c) = xb - algebraMap (IsLocalRing.ResidueField A) R c
    rw [← IsScalarTower.algebraMap_apply]
  have hg0 : g ≠ 0 := by
    rw [hgβ]
    exact (map_ne_zero_iff _ (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.injective).2 (jGeomGen_sub_algebraMap_ne_zero (IsLocalRing.ResidueField A) 1 c)
  -- the norm formula
  have hnorm := Place.ord_norm_eq_sum_fiberOver_of_isSeparable (K := (IsLocalRing.ResidueField A)) y.1 hg0
  have hjy : jGeomGen (IsLocalRing.ResidueField A) 1 ∈ y.1.toValuationSubring := y.2.2.1.1
  -- each place over `y` contributes `e_β` if it lies over `x` by `β`, and nothing otherwise
  have hterm : ∀ w ∈ y.1.fiberOver R, ((w.inertiaDeg F : ℤ) * w.ord g) =
      if Place.restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w = x.1 then
        (Place.ramificationIndexAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) w : ℤ) else 0 := by
    intro w hw
    have hwy : Place.restrictAlong (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) hα w = y.1 := (Place.mem_fiberOver _).1 hw
    have hf : (w.inertiaDeg F : ℤ) = 1 := by
      have := inertiaDegAlong_heckeAlphaC_eq_one (IsLocalRing.ResidueField A) 1 ℓ hα w
      exact_mod_cast this
    rw [hf, one_mul, hgβ, Place.ord_restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w]
    by_cases hbx : Place.restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w = x.1
    · rw [if_pos hbx, hbx, ord_jGeomGen_sub_evalAt p x, mul_one]
    · rw [if_neg hbx]
      have hαm : heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ (jGeomGen (IsLocalRing.ResidueField A) 1) ∈ w.toValuationSubring := by
        have : jGeomGen (IsLocalRing.ResidueField A) 1 ∈ (Place.restrictAlong (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) hα w).toValuationSubring := by
          rw [hwy]; exact hjy
        exact this
      have hβm : jGeomGen (IsLocalRing.ResidueField A) 1 ∈ (Place.restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w).toValuationSubring :=
        jl_mem d w hαm
      set v := Place.restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w
      have hne := jGeomGen_sub_algebraMap_ne_zero (IsLocalRing.ResidueField A) 1 c
      have h0 : 0 ≤ v.ord (jGeomGen (IsLocalRing.ResidueField A) 1 - algebraMap (IsLocalRing.ResidueField A) F c) :=
        AlgebraicCurve.GaussReduction.ord_nonneg_of_mem_gen v
          (sub_mem hβm (v.algebraMap_mem' c)) hne
      have h1 : ¬ 0 < v.ord (jGeomGen (IsLocalRing.ResidueField A) 1 - algebraMap (IsLocalRing.ResidueField A) F c) := fun hpos =>
        hbx ((eq_iff_of_ord_pos p hpos x).2 rfl)
      have : v.ord (jGeomGen (IsLocalRing.ResidueField A) 1 - algebraMap (IsLocalRing.ResidueField A) F c) = 0 := by omega
      rw [this, mul_zero]
  -- the entry is the sum over the fibre
  have hentry : ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x = ∑ w ∈ y.1.fiberOver R, ((w.inertiaDeg F : ℤ) * w.ord g) := by
    rw [Finset.sum_congr rfl hterm]
    simp only [ssHeckeMatrixC, Matrix.of_apply]
    rw [finsum_eq_sum_of_support_subset _ (s := y.1.fiberOver R) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hwy : Place.restrictAlong (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) hα w = y.1 := (Place.mem_fiberOver _).1 hw
      have hf : (Place.inertiaDegAlong (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) hα w : ℤ) = 1 := by
        exact_mod_cast inertiaDegAlong_heckeAlphaC_eq_one (IsLocalRing.ResidueField A) 1 ℓ hα w
      by_cases hbx : Place.restrictAlong (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hβ w = x.1
      · rw [if_pos ⟨hbx, hwy⟩, if_pos hbx, hf, mul_one]
      · rw [if_neg (fun h => hbx h.1), if_neg hbx]
    · intro w hw
      rw [Function.mem_support] at hw
      rw [Finset.mem_coe, Place.mem_fiberOver]
      by_contra hc
      exact hw (if_neg fun h => hc h.2)
  -- the norm: the minimal polynomial of `j_ℓ` is `Φ_ℓ(j, T)`
  set PF : Polynomial F := d.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom F) (jGeomGen (IsLocalRing.ResidueField A) 1))
  have hPFm : PF.Monic := d.monic.map _
  have hPFdeg : PF.natDegree = ℓ + 1 := by
    show (d.Φ.map _).natDegree = ℓ + 1
    rw [d.monic.natDegree_map, d.natDegree_eq, ← pow_one ℓ, ModularCurve.dedekindPsi_prime_pow ℓ 1 Fact.out one_ne_zero,
      pow_one, pow_zero]
  have hroot : Polynomial.aeval xb PF = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap F R).comp (Polynomial.eval₂RingHom (Int.castRingHom F) (jGeomGen (IsLocalRing.ResidueField A) 1)) =
        Polynomial.eval₂RingHom (Int.castRingHom R) (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ (jGeomGen (IsLocalRing.ResidueField A) 1)) := by
      refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp
      rfl
    rw [e]
    exact phi_roof d
  have hint : IsIntegral F xb := ⟨PF, hPFm, by rw [← Polynomial.aeval_def]; exact hroot⟩
  have hadj : IntermediateField.adjoin F {xb} = ⊤ := eq_top_iff.2 top_le_adjoin
  have hfin : Module.finrank F R = ℓ + 1 :=
    finrankAlong_heckeAlphaC_residueField_eq_add_one 1 p hp (Nat.Prime.not_dvd_one hp) A hA ℓ hℓp
      (Nat.Prime.not_dvd_one Fact.out)
  have hdeg : (minpoly F xb).natDegree = Module.finrank F R := by
    have h := IntermediateField.adjoin.finrank hint
    rw [hadj, IntermediateField.finrank_top'] at h
    exact h.symm
  have hmin : minpoly F xb = PF :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPFm (minpoly.dvd F xb hroot)
      (by rw [hdeg, hfin, hPFdeg])).symm
  set Q : Polynomial y.1.toValuationSubring :=
    d.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom y.1.toValuationSubring) ⟨jGeomGen (IsLocalRing.ResidueField A) 1, hjy⟩)
  have hQ : Q.map (algebraMap y.1.toValuationSubring F) = minpoly F xb := by
    rw [hmin, Polynomial.map_map]
    congr 1
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp
    rfl
  have hev := Place.ord_norm_sub_eq_ord_eval y.1 Q hQ hdeg ⟨algebraMap (IsLocalRing.ResidueField A) F c, y.1.algebraMap_mem' c⟩
  -- `ord_y Φ_ℓ(j, j(x))` is the root multiplicity
  have hQe : ((Q.eval ⟨algebraMap (IsLocalRing.ResidueField A) F c, y.1.algebraMap_mem' c⟩ : y.1.toValuationSubring) : F) =
      Polynomial.aeval (jGeomGen (IsLocalRing.ResidueField A) 1) (fibrePoly d.Φ c) := by
    rw [show ((Q.eval _ : y.1.toValuationSubring) : F) = algebraMap y.1.toValuationSubring F (Q.eval _) from rfl,
      ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hQ, hmin]
    show (d.Φ.map _).eval _ = _
    rw [Polynomial.eval_map, phi_symm, Polynomial.aeval_def, fibrePoly, Polynomial.eval₂_map]
    congr 1
    all_goals first
      | rfl
      | (refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_; simp only [RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl)
  rw [hentry, ← hnorm]
  show y.1.ord (Algebra.norm F (xb - algebraMap F R (algebraMap (IsLocalRing.ResidueField A) F c))) = _
  rw [hev, hQe, ord_aeval p y (HeckeMatrix.fibrePoly_ne_zero d c)]

end Main

/-! ## Serre's law for the supersingular networks -/

section Serre

open RH.PastExtremal.TraceBound

/-- **The Hecke relation's diagonal at the residue field of `A`**: a loop of `c_m` sits at a root of `Φ_{ℓ^m}(X, X)`. -/
theorem cycDiag_at {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓp : ℓ ≠ p)
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (m : ℕ) [NeZero (ℓ ^ m)]
    (data : ModularPolynomialData (ℓ ^ m)) (x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) (hm : 1 ≤ m)
    (hloop : cycMat (ℓ : ℝ) (ssCnt p (IsLocalRing.ResidueField A) ℓ hα hβ) m x x ≠ 0) :
    ((diagPoly data).map (Int.castRingHom _)).eval (x.1.evalAt (jGeomGen _ 1)) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have hS : ssCnt p (IsLocalRing.ResidueField A) ℓ hα hβ = (Nmat p (IsLocalRing.ResidueField A) (pd ℓ)).transpose := by
    ext i j
    show (ssHeckeMatrixC p _ 1 ℓ hα hβ j i : ℝ) = ((fibrePoly (pd ℓ).Φ (jv i)).rootMultiplicity (jv j) : ℝ)
    exact_mod_cast entry_eq_rootMult hp A hA hℓp hα hβ (pd ℓ) i j
  rw [hS, cycMat_transpose, Matrix.transpose_apply] at hloop
  have hxx := congrFun (congrFun (nmat_eq_cycMat (K := IsLocalRing.ResidueField A) hp5 hℓ hℓp m) x) x
  rw [← hxx] at hloop
  have hpos : 0 < (fibrePoly (pd (ℓ ^ m)).Φ (jv x)).rootMultiplicity (jv x) := by
    have : ((fibrePoly (pd (ℓ ^ m)).Φ (jv x)).rootMultiplicity (jv x) : ℝ) ≠ 0 := hloop
    exact Nat.pos_of_ne_zero (by exact_mod_cast this)
  have hroot := (rootMultiplicity_pos (HeckeMatrix.fibrePoly_ne_zero _ _)).1 hpos
  rw [ModularPolynomialData.eq_all _ data (pd (ℓ ^ m)), TraceBound.diagPoly_eval]
  rw [IsRoot, fibrePoly, eval_map] at hroot
  convert hroot using 2
  all_goals first
    | rfl
    | (refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_; simp [jv])

/-- **Serre's law for the supersingular networks.** For every prime `ℓ`, the Ramanujan networks of degree `ℓ` at the
levels `p_j` have normalized spectra tending to Serre's `ℓ`-adic Plancherel law: `SerreMoments ℓ`, with no hypothesis. -/
theorem serreMoments_supersingular (ℓ : Nat.Primes) : SerreMoments ℓ := by
  have hℓ2 : 2 ≤ (ℓ : ℕ) := ℓ.2.two_le
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  have hlev : Tendsto (level ℓ) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (show id j ≤ j + ℓ + 5 by simp; omega) (le_level ℓ j)) tendsto_id
  refine serreMoments_of_loops hℓ2 (vert ℓ) (net ℓ) (fun j => (Classical.choose_spec (exists_net ℓ j)).1)
    (fun j => (Classical.choose_spec (exists_net ℓ j)).2.2) ?_ ?_
  · refine tendsto_atTop_mono (fun j => card_ssPlaces_ge (le_trans (by omega) (le_level ℓ j)) (fld ℓ j)) ?_
    have : Tendsto (fun j => ((level ℓ j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlev
    have h0 := (tendsto_atTop_add_const_right atTop (-1 : ℝ) this).atTop_div_const (by norm_num : (0 : ℝ) < 12)
    refine h0.congr fun j => ?_
    ring
  · intro m hm
    haveI : NeZero ((ℓ : ℕ) ^ m) := ⟨pow_ne_zero _ ℓ.2.ne_zero⟩
    obtain ⟨data⟩ := nonempty_modularPolynomialData ((ℓ : ℕ) ^ m)
    refine ⟨(diagPoly data).natDegree, ?_⟩
    filter_upwards [hlev.eventually_gt_atTop ((diagPoly data).leadingCoeff.natAbs)] with j hj
    rw [cntMat_net]
    have hp5 : 5 ≤ level ℓ j := le_trans (by omega) (le_level ℓ j)
    have h2 : 2 ≤ (ℓ : ℕ) ^ m := le_trans hℓ2 (Nat.le_self_pow (by omega) ℓ)
    obtain ⟨hD0, hDdeg⟩ := SquareDiag.diagPoly_map_of_lt h2 data (fld ℓ j) (level ℓ j) hj
    set D := (diagPoly data).map (Int.castRingHom (fld ℓ j))
    set S := Finset.univ.filter fun x => cycMat ((ℓ : ℕ) : ℝ) (ssCnt (level ℓ j) (fld ℓ j) ℓ (integralα ℓ j) (integralβ ℓ j)) m x x ≠ 0
    have hℓp : (ℓ : ℕ) ≠ level ℓ j := by have := le_level ℓ j; omega
    have hmaps : ∀ x ∈ S, x.1.evalAt (jGeomGen (fld ℓ j) 1) ∈ D.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots hD0).2
        (cycDiag_at (level_prime ℓ j) hp5 (vring ℓ j) (vring_spec ℓ j) ℓ.2 hℓp (integralα ℓ j) (integralβ ℓ j) m data x
          hm (Finset.mem_filter.1 hx).2))
    have hinj : Set.InjOn (fun x : vert ℓ j => x.1.evalAt (jGeomGen (fld ℓ j) 1)) S :=
      fun x _ y _ h => Subtype.ext (ss_evalAt_injOn hp5 x.2 y.2 h)
    calc S.card ≤ D.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' D
      _ = (diagPoly data).natDegree := hDdeg

end Serre

end RH.PastExtremal.EntryMult

#print axioms RH.PastExtremal.EntryMult.entry_eq_rootMult
#print axioms RH.PastExtremal.EntryMult.cycDiag_at
#print axioms RH.PastExtremal.EntryMult.serreMoments_supersingular
