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

theorem vE (W : WeierstrassCurve κ) [W.IsElliptic]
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
  sorry

theorem vF (W : WeierstrassCurve κ) [W.IsElliptic]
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
  sorry

theorem vG (W : WeierstrassCurve κ) [W.IsElliptic]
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
  sorry
end RH.HeckeMatchLevelOne
