import Vendor.Whole.Dec15.CdData.HePlace
import Vendor.FLT.Theorems.Thm_ModularCurve_eq_charLGeomPlaceOfPoint_of_ord_pos

/-!
# Level-one places of the Fermat tree's `X₀(1)` and the `j`-invariants of curves

For an algebraically closed `κ`, the places of `κ(j)` (the Fermat tree's `modularFunctionFieldC κ 1`) met by the
HeckeMatch and Ogg statements are the restrictions of moduli places `moduliPlace κ 1 W C`, `C` trivial. Here:

* `evalAt_jGeomGen_of_eq_comap_moduliPlace_one`: a place whose valuation subring is that restriction takes the value
  `W.j` at `j`, with no supersingularity hypothesis;
* `eq_of_evalAt_jGeomGen_eq`: two rational places of `κ(j)` at which `j` is integral and has the same value are equal
  (both are the Fermat tree's `charLGeomPlaceOfPoint κ c`);
* `ssPlaces_eq_iff_j_eq`: two supersingular places that are the restrictions of the moduli places of `W` and `W'` are
  equal exactly when `W.j = W'.j`.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicCurve ModularCurve IsLocalRing

namespace RH.HeckeMatchLevelOne

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **A place below the level-one moduli place of `W` takes the value `W.j` at `j`.** If `w` is a place of `κ(j)` whose
valuation subring is the restriction of `moduliPlace κ 1 W C` (`C` trivial), then `w(j) = W.j`. On the proof path: it
reads the `j`-value of the places in HeckeMatch's fibre count `GeomFibreCount` at level one, where the curve is not yet
known to be supersingular. -/
theorem evalAt_jGeomGen_of_eq_comap_moduliPlace_one (W : WeierstrassCurve κ) [W.IsElliptic]
    (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) (w : Place κ (modularFunctionFieldC κ 1))
    (hw : w.toValuationSubring = (moduliPlace κ 1 W C).toValuationSubring.comap
      (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom) :
    w.evalAt (jGeomGen κ 1) = W.j := by
  classical
  obtain ⟨x, hxj, Ω, _, _, _, D, hD⟩ := RH.CdData.isModuliPlaceOf_moduliPlace_one W C hC
  generalize hvdef : moduliPlace κ 1 W C = v at hD hw
  set ι := IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1) with hιdef
  set t : modularFunctionFieldC κ 1 := jGeomGen κ 1 - algebraMap κ _ W.j with htdef
  have hιj : ι (jGeomGen κ 1) = jModElt κ (jqModC_mem_full κ 1) := Subtype.ext rfl
  clear_value ι
  have hιt : ι t = jModElt κ (jqModC_mem_full κ 1) - algebraMap κ _ x.j := by
    rw [htdef, map_sub, hιj, AlgHom.commutes, hxj]
  have hjt : jGeomGen κ 1 = t + algebraMap κ _ W.j := by rw [htdef, sub_add_cancel]
  clear_value t
  have hembt : D.emb (ι t) =
      ((D.curve.j - algebraMap κ D.W.toValuationSubring x.j : D.W.toValuationSubring) : Ω) := by
    rw [hιt]
    exact D.emb_jModElt_sub
  have hφt : D.emb.toRingHom (ι t) ∈ D.W.toValuationSubring := by
    show D.emb (ι t) ∈ D.W.toValuationSubring
    rw [hembt]
    exact Subtype.mem _
  have ht_mem : ι t ∈ v.toValuationSubring := by
    rw [hD]
    exact hφt
  have ht_max : (⟨ι t, ht_mem⟩ : v.toValuationSubring) ∈ maximalIdeal v.toValuationSubring := by
    refine RH.CdData.mem_maximalIdeal_of_eq_comap D.W.toValuationSubring v.toValuationSubring D.emb.toRingHom hD
      (ι t) ht_mem hφt ?_
    have he : (⟨D.emb.toRingHom (ι t), hφt⟩ : D.W.toValuationSubring) =
        D.curve.j - algebraMap κ D.W.toValuationSubring x.j := Subtype.ext hembt
    rw [he]
    exact D.j_sub_mem_maximalIdeal
  have htw : t ∈ w.toValuationSubring := by
    rw [hw]
    exact ht_mem
  have htw_max : (⟨t, htw⟩ : w.toValuationSubring) ∈ maximalIdeal w.toValuationSubring :=
    RH.CdData.mem_maximalIdeal_of_eq_comap v.toValuationSubring w.toValuationSubring ι.toRingHom hw t htw ht_mem
      ht_max
  have ht0 : t ≠ 0 := by
    intro h
    apply jModElt_sub_algebraMap_ne_zero κ 1 x.j
    rw [← hιt, h, map_zero]
  have hord : 0 < w.ord t :=
    ComapPlace.ord_pos_of_mem_maximalIdeal w (a := ⟨t, htw⟩) htw_max (RH.CdData.mk_ne_zero _ htw ht0)
  have halg : algebraMap κ _ W.j ∈ w.toValuationSubring := w.algebraMap_mem' W.j
  have hjmem : jGeomGen κ 1 ∈ w.toValuationSubring := by
    rw [hjt]
    exact add_mem htw halg
  have hsub : jGeomGen κ 1 - algebraMap κ _ W.j = t := by rw [hjt, add_sub_cancel_right]
  rw [w.evalAt_congr hjmem halg (Or.inr (hsub ▸ hord)), w.evalAt_algebraMap]

omit [IsAlgClosed κ] [DecidableEq κ] in
/-- **A rational place of `κ(j)` is fixed by the value of `j`.** Two rational places of the Fermat tree's
`modularFunctionFieldC κ 1` at which `j` is integral with the same value are equal: both are
`charLGeomPlaceOfPoint κ c`. On the proof path: level-one supersingular places are read off the `j`-invariant of a curve. -/
theorem eq_of_evalAt_jGeomGen_eq {v w : Place κ (modularFunctionFieldC κ 1)} (hv : v.IsRational)
    (hw : w.IsRational) (hvj : jGeomGen κ 1 ∈ v.toValuationSubring) (hwj : jGeomGen κ 1 ∈ w.toValuationSubring)
    (h : v.evalAt (jGeomGen κ 1) = w.evalAt (jGeomGen κ 1)) : v = w := by
  have h1 := eq_charLGeomPlaceOfPoint_of_ord_pos
    (ord_sub_evalAt_pos_of_isRational hv hvj (jGeomGen_sub_algebraMap_ne_zero κ 1 _))
  have h2 := eq_charLGeomPlaceOfPoint_of_ord_pos
    (ord_sub_evalAt_pos_of_isRational hw hwj (jGeomGen_sub_algebraMap_ne_zero κ 1 _))
  rw [h1, h2]
  exact congrArg (charLGeomPlaceOfPoint κ) h

/-- **Level-one supersingular places are fixed by `j`.** Two places of the Fermat tree's `ssPlaces q' 1 κ` with the same
value at `j` are equal. -/
theorem ssPlace_eq_of_evalAt_jGeomGen_eq (q' : ℕ) {v w : Place κ (modularFunctionFieldC κ 1)}
    (hv : v ∈ ssPlaces q' 1 κ) (hw : w ∈ ssPlaces q' 1 κ)
    (h : v.evalAt (jGeomGen κ 1) = w.evalAt (jGeomGen κ 1)) : v = w :=
  eq_of_evalAt_jGeomGen_eq hv.1 hw.1 hv.2.1.1 hw.2.1.1 h

/-- **The `j`-invariant of the curve at a level-one supersingular place.** If `w ∈ ssPlaces q' 1 κ` is the restriction of
the moduli place of `(W, C)`, `C` trivial, then `w(j) = W.j` and `W.j` is supersingular. -/
theorem evalAt_eq_and_mem_ssJSet_of_eq_comap_moduliPlace_one (q' : ℕ) (W : WeierstrassCurve κ) [W.IsElliptic]
    (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) {w : Place κ (modularFunctionFieldC κ 1)}
    (hws : w ∈ ssPlaces q' 1 κ)
    (hw : w.toValuationSubring = (moduliPlace κ 1 W C).toValuationSubring.comap
      (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom) :
    w.evalAt (jGeomGen κ 1) = W.j ∧ W.j ∈ ssJSet q' κ := by
  have h := evalAt_jGeomGen_of_eq_comap_moduliPlace_one W C hC w hw
  exact ⟨h, h ▸ hws.2.2⟩

/-- **A level-one supersingular place is the restriction of the moduli place of any curve with its `j`.** For
`w ∈ ssPlaces q' 1 κ` and `W` with `W.j = w(j)`, the valuation subring of `w` is the restriction of
`moduliPlace κ 1 W C`, `C` trivial. -/
theorem eq_comap_moduliPlace_one_of_j_eq (q' : ℕ) {w : Place κ (modularFunctionFieldC κ 1)}
    (hws : w ∈ ssPlaces q' 1 κ) (W : WeierstrassCurve κ) [W.IsElliptic] (hW : W.j = w.evalAt (jGeomGen κ 1))
    (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) :
    w.toValuationSubring = (moduliPlace κ 1 W C).toValuationSubring.comap
      (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom := by
  obtain ⟨V, hV, hVval, hVj⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one q' W (hW ▸ hws.2.2) C hC
  rw [← hVval, ssPlace_eq_of_evalAt_jGeomGen_eq q' hws hV (by rw [hVj, hW])]

/-- **Level-one supersingular places of two curves agree exactly when their `j` do.** For `v, w ∈ ssPlaces q' 1 κ` the
restrictions of the moduli places of `(W, C)` and `(W', C')`, `C`, `C'` trivial: `v = w ↔ W.j = W'.j`. -/
theorem ssPlaces_eq_iff_j_eq (q' : ℕ) (W W' : WeierstrassCurve κ) [W.IsElliptic] [W'.IsElliptic]
    (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) (C' : AddSubgroup W'.toAffine.Point)
    (hC' : Nat.card C' = 1) {v w : Place κ (modularFunctionFieldC κ 1)}
    (hvs : v ∈ ssPlaces q' 1 κ) (hws : w ∈ ssPlaces q' 1 κ)
    (hv : v.toValuationSubring = (moduliPlace κ 1 W C).toValuationSubring.comap
      (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom)
    (hw : w.toValuationSubring = (moduliPlace κ 1 W' C').toValuationSubring.comap
      (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom) :
    v = w ↔ W.j = W'.j := by
  rw [← evalAt_jGeomGen_of_eq_comap_moduliPlace_one W C hC v hv,
    ← evalAt_jGeomGen_of_eq_comap_moduliPlace_one W' C' hC' w hw]
  exact ⟨fun h => h ▸ rfl, ssPlace_eq_of_evalAt_jGeomGen_eq q' hvs hws⟩

end RH.HeckeMatchLevelOne
