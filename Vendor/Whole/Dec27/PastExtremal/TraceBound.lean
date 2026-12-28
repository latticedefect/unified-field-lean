import Vendor.FLT.P2M.Sol.S_ModularCurve_card_eq_ssCountFormula_of_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_eval_jqNModC_mul_eq_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_evalAt_algebraMap_eq_evalAt_restrict
import Vendor.FLT.Theorems.Thm_ModularCurve_place_deg_eq_one_charLDegeneracyRoof
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Definitions.Def_U64_LatticeClasses
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.FLT.Definitions.Def_WeierstrassCurve_ReductionMap

/-!
# The trace of the supersingular step is bounded independently of the level

Tom, 2026-12-27: "don't we have this or stuff that can wire into this", "The trace bound".

`Serre.lean` reduced `NetworkDense` to Serre's moments, the traces of the network's step against Serre's law. Eichler's trace
formula says the trace of `T_ℓ` on the supersingular network of level `p` is a sum of class numbers that does not grow with `p`.
Here is its bound, from the FLT body alone:

* **`diag_root`**: a place `W` of the degeneracy roof `k(j(q), j(q^ℓ))` lying over the supersingular place `x` by both
  degeneracy maps puts `j(x)` on the diagonal of the modular curve: `Φ_ℓ(j(x), j(x)) = 0` in characteristic `p`. From
  `ModularPolynomialData.eval_jqNModC_mul_eq_zero` (`Φ_ℓ(j(q), j(q^ℓ)) = 0` over any ring), evaluated at `W`
  (`Place.evalAt_algebraMap_eq_evalAt_restrict`, the roof's places rational by `place_deg_eq_one_charLDegeneracyRoof`).
* **`diagPoly_map_ne_zero`**: the diagonal `Φ_ℓ(X, X)` keeps its degree mod every `p`: its leading coefficient is a unit
  (`ModularPolynomialData.isUnit_leadingCoeff_diag`).
* **`ss_evalAt_injOn`**: at level one, a supersingular place is determined by its `j`-value (`p ≥ 5`): the places over `j₀`
  are as many as the moduli points with `j = j₀` (`card_places_modularFunctionFieldFullC_over_eq_natCard_moduliPoint_j_eq`), and
  at level one there is one (`dedekindPsi 1 = 1`, and the counts at `0` and `1728`). The lemmas in the first section are the
  private ones of the proof of `card_eq_ssCountFormula_of_ssPlaces`, copied word for word.
* **`trace_le`**: for every half-step family whose counts are the supersingular Hecke matrix at `ℓ` (the family of
  `RH.FltInputs.ramanujan_every_level`), `Σᵢ countᵢᵢ ≤ (ℓ + 1) · deg Φ_ℓ(X, X)`, whatever the level `p ≥ 5`.
* **`every_level_trace_le`**: so for the Ramanujan family that `ramanujan_every_level` builds at every prime level `p ≥ 5` and
  every prime `ℓ ≠ p`, with no hypothesis left (the residue field is algebraically closed of characteristic `p` by
  `RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed`, `charP_residueField_of_liesOverPrime_def`).

**What it gives.** The supersingular networks have `h ≈ p/12` classes (`card_eq_ssCountFormula_of_ssPlaces`), so
`Tr T_ℓ / h → 0`: the first of Serre's moments, the law's mean `0`. **Not here:** the higher moments, `Tr T_{ℓ^m}`, which ask
the same of the cyclic self-isogenies of degree `ℓ^m` (and `Φ_{ℓ^m}(X, X)` at the square levels).
-/

attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA WeierstrassCurve.instIsEllipticBaseChange WeierstrassCurve.Univ.Affine.instAddGroupPointFieldBaseChangeMvPolynomialCoeffIntCurve WeierstrassCurve.Univ.instIsEllipticFieldPointedCurve WeierstrassCurve.Univ.instCommRingPoly ModularCurve.instFiniteProjectiveLine ModularCurve.unimodularRowSetoid WeierstrassCurve.Affine.instIsScalarTowerPolynomialRatFuncFunctionField_vendor WeierstrassCurve.Affine.instAlgebraRatFuncFunctionField_vendor WeierstrassCurve.Affine.instIsScalarTowerRatFuncFunctionField_vendor WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral WeierstrassCurve.VeluQuotientJGates.instIsElliptic27a4 ModularCurve.ElevenA1.instDecidableEquation ModularCurve.ElevenA1.instDecidableNonsingular -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL WeierstrassCurve.twoVeluCurve_a₁ WeierstrassCurve.twoVeluCurve_a₂ WeierstrassCurve.twoVeluCurve_a₃ WeierstrassCurve.xVeluCurve_a₃ WeierstrassCurve.xVeluCurve_a₂ WeierstrassCurve.xVeluCurve_a₁ WeierstrassCurve.veluWSum_empty WeierstrassCurve.veluQuotient_a₁ WeierstrassCurve.veluQuotient_a₃ WeierstrassCurve.veluQuotient_empty WeierstrassCurve.veluTSum_empty WeierstrassCurve.veluQuotient_a₂ WeierstrassCurve.veluQuotient2_a₂ WeierstrassCurve.veluQuotient2_a₃ WeierstrassCurve.veluQuotient2_a₁ WeierstrassCurve.veluPointMap2_zero WeierstrassCurve.Affine.Point.coordsOrZero_some WeierstrassCurve.Affine.Point.coordsOrZero_zero WeierstrassCurve.veluY_empty WeierstrassCurve.veluX_empty
attribute [-simp] WeierstrassCurve.map_veluU WeierstrassCurve.map_veluT WeierstrassCurve.map_veluW WeierstrassCurve.map_veluGy WeierstrassCurve.map_veluGx WeierstrassCurve.map_veluWSum_singleton WeierstrassCurve.map_veluTSum_singleton WeierstrassCurve.veluPointMap3_zero WeierstrassCurve.vcInvEmbedding_apply compl₂EDSAux_neg_two compl₂EDSAux_zero WeierstrassCurve.ωe_zero WeierstrassCurve.Univ.pointedCurve_a₁ WeierstrassCurve.Univ.polyToField_polynomial WeierstrassCurve.Coeff.A₁.sizeOf_spec compl₂EDS_zero compl₂EDS_one WeierstrassCurve.Univ.Affine.smulY_zero Param.C.sizeOf_spec EllSequence.redInvarDenom_zero compl₂EDSAux_two compl₂EDSAux_neg_one compl₂EDSAux_one WeierstrassCurve.Coeff.A₆.sizeOf_spec WeierstrassCurve.ψc_neg WeierstrassCurve.Univ.Affine.smulY_one WeierstrassCurve.Univ.Affine.smulX_one WeierstrassCurve.Coeff.A₂.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₄ compl₂EDS_neg WeierstrassCurve.Univ.pointedCurve_a₃ EllSequence.redInvarDenom_two WeierstrassCurve.Univ.pointedCurve_a₆ Param.D.sizeOf_spec WeierstrassCurve.ωe_one WeierstrassCurve.Univ.Affine.smulX_zero WeierstrassCurve.Coeff.A₃.sizeOf_spec EllSequence.redInvarDenom_one WeierstrassCurve.Coeff.A₄.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₂
attribute [-simp] Param.B.sizeOf_spec compl₂EDS_two ModularCurve.ProjectiveLine.map_mk WeierstrassCurve.Affine.IsogenyEndDatum.mk.injEq WeierstrassCurve.Affine.IsogenyHomDatum.mk.sizeOf_spec WeierstrassCurve.Affine.IsogenyHomDatum.mk.injEq WeierstrassCurve.Affine.IsogenyEndDatum.mk.sizeOf_spec AlgebraicCurve.Pic0.coe_pushforwardAlongDegZero WeierstrassCurve.Affine.pointMapOfPushforward_apply WeierstrassCurve.Affine.pointClass_zero WeierstrassCurve.Affine.pic0ToPoint_pointClass WeierstrassCurve.Affine.deg_placeOfPoint WeierstrassCurve.Affine.coe_pointDivisor WeierstrassCurve.Affine.pointEquivPlace_symm_placeOfPoint WeierstrassCurve.Affine.pointEquivPlace_apply WeierstrassCurve.Affine.genusOnePic0Equiv_symm_apply WeierstrassCurve.Affine.pointDivisor_zero WeierstrassCurve.Affine.pic0ToPoint_mk WeierstrassCurve.Affine.divisorSum_single WeierstrassCurve.Affine.genusOnePic0Equiv_apply WeierstrassCurve.Affine.ratFuncToFunctionField_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal WeierstrassCurve.reducePoint_zero WeierstrassCurve.Affine.Point.galoisRep_apply PeriodPair.weierstrassCurve_a₆ PeriodPair.weierstrassCurve_a₃ PeriodPair.weierstrassCurve_a₁ PeriodPair.ofTau_ω₂ PeriodPair.scale_ω₂ PeriodPair.ofTau_ω₁ PeriodPair.toPoint_zero PeriodPair.toPoint_of_mem PeriodPair.weierstrassCurve_a₂ PeriodPair.ofTau_lattice
attribute [-simp] PeriodPair.scale_ω₁ PeriodPair.weierstrassCurve_a₄ AddMonoid.End.DualEndData.symm_trace AddMonoid.End.dualEndData_intCast_norm AddMonoid.End.DualEndData.ofCharPoly_norm AddMonoid.End.DualEndData.mk.sizeOf_spec AddMonoid.End.DualEndData.mk.injEq AddMonoid.End.DualEndData.ofCharPoly_dual AddMonoid.End.dualEndData_intCast_dual AddMonoid.End.DualEndData.intLinComb_norm AddMonoid.End.DualEndData.ofCharPoly_trace AddMonoid.End.DualEndData.intLinComb_dual AddMonoid.End.DualEndData.symm_dual AddMonoid.End.DualEndData.intLinComb_trace AddMonoid.End.dualEndData_intCast_trace AddMonoid.End.DualEndData.symm_norm WeierstrassCurve.Affine.Point.netCol_one WeierstrassCurve.Affine.Point.xOrZero_zero WeierstrassCurve.Affine.Point.netPairing_zero_right WeierstrassCurve.Affine.Point.netW20_some WeierstrassCurve.Affine.Point.netCol_zero WeierstrassCurve.Affine.Point.netPairing_zero_left WeierstrassCurve.Affine.Point.xOrZero_some WeierstrassCurve.Affine.Point.netW20_zero TateCurve.cauchyMulInt_zero TateCurve.cauchyMulInt3_zero TateCurve.tent_one TateCurve.Gz_zero TateCurve.cauchyMulInt_one TateCurve.tent_zero TateCurve.Fz_zero TateCurve.xCoeffFull_succ TateCurve.a₆Coeff_zero TateCurve.a₄Coeff_succ TateCurve.a₄Coeff_zero TateCurve.cauchyMul_zero TateCurve.a₆Coeff_succ TateCurve.yCoeffFull_succ TateCurve.xCoeffFull_zero TateCurve.yCoeffFull_zero
attribute [-simp] TateCurve.yfun_zero TateCurve.xfun_zero TateCurve.yTerm_zero TateCurve.xTerm_zero TateCurve.curve_a₂ TateCurve.b_one TateCurve.curve_a₁ TateCurve.term_zero TateCurve.curve_a₆ TateCurve.curve_a₄ TateCurve.curve_a₃ FLT.DivisorConvolution.sigma_zero_right FLT.DivisorConvolution.sigma_one_right FLT.DivisorConvolution.sigmaConv_one FLT.DivisorConvolution.sigmaConv_zero FormalCoordinates.mk.injEq WeierstrassCurve.formalParam_zero WeierstrassCurve.SmoothLocusReductionData.reduceHom₀_apply WeierstrassCurve.formalParam_some FormalCoordinates.mk.sizeOf_spec WeierstrassCurve.SmoothLocusReductionData.mk.injEq WeierstrassCurve.reducePointSmooth_zero WeierstrassCurve.SmoothLocusReductionData.mk.sizeOf_spec WeierstrassCurve.mem_zeroComponentSubgroup_iff

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open AlgebraicCurve ModularCurve

namespace RH.PastExtremal.TraceBound

/-! ## The private lemmas of `card_eq_ssCountFormula_of_ssPlaces`, copied -/

private theorem jNGeomGen_mem_of_jGeomGen_mem (K : Type*) [Field K] (N : ℕ) [NeZero N]
    {w : Place K (modularFunctionFieldC K N)} (hj : jGeomGen K N ∈ w.toValuationSubring) :
    jNGeomGen K N ∈ w.toValuationSubring := by
  obtain ⟨data⟩ := nonempty_modularPolynomialData N
  have hfac : Polynomial.eval₂RingHom (Int.castRingHom (modularFunctionFieldC K N)) (jGeomGen K N)
      = (SubringClass.subtype w.toValuationSubring).comp
          (Polynomial.eval₂RingHom (Int.castRingHom w.toValuationSubring) ⟨jGeomGen K N, hj⟩) := by
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp
  refine w.mem_of_eval_monic_eq_zero
    (P := data.Φ.map (Polynomial.eval₂RingHom (Int.castRingHom (modularFunctionFieldC K N))
      (jGeomGen K N)))
    (data.monic.map _) (fun i => ?_) ?_
  · rw [Polynomial.coeff_map, hfac, RingHom.comp_apply]
    exact SetLike.coe_mem _
  · rw [Polynomial.eval_map]
    exact evalModularPair_jGeomGen_eq_zero K N data

private theorem mem_ssPlaces_and_evalAt_eq_iff_ord_pos (q N : ℕ) [NeZero N] (K : Type*) [Field K]
    [DecidableEq K] [IsAlgClosed K] {a : K} (ha : a ∈ ssJSet q K)
    (w : Place K (modularFunctionFieldC K N)) :
    (w ∈ ssPlaces q N K ∧ w.evalAt (jGeomGen K N) = a)
      ↔ 0 < w.ord (jGeomGen K N - algebraMap K (modularFunctionFieldC K N) a) := by
  constructor
  · rintro ⟨hss, hev⟩
    rw [mem_ssPlaces_iff, isSupersingularPlace_iff] at hss
    have hc : 0 < w.ord (jGeomGen K N
        - algebraMap K (modularFunctionFieldC K N) (w.evalAt (jGeomGen K N))) :=
      (exists_isCentreOf_of_isRational hss.1 hss.2.1).1
    rwa [hev] at hc
  · intro hpos
    have hrat : w.IsRational :=
      (Place.isRational_iff_deg_eq_one w).mpr (place_deg_eq_one_of_isAlgClosed K N w)
    have hj : jGeomGen K N ∈ w.toValuationSubring := by
      have h := add_mem (w.mem_of_ord_nonneg (jGeomGen_sub_algebraMap_ne_zero K N a) hpos.le)
        (w.algebraMap_mem' a)
      rwa [sub_add_cancel] at h
    have hjN : jNGeomGen K N ∈ w.toValuationSubring := jNGeomGen_mem_of_jGeomGen_mem K N hj
    have hev : w.evalAt (jGeomGen K N) = a := by
      rw [w.evalAt_congr hj (w.algebraMap_mem' a) (Or.inr hpos), w.evalAt_algebraMap]
    refine ⟨?_, hev⟩
    rw [mem_ssPlaces_iff, isSupersingularPlace_iff]
    refine ⟨hrat, ⟨hj, hjN⟩, ?_⟩
    rw [hev]
    exact ha

private theorem a4f_at (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)
    (F : IntermediateField K (LaurentSeries K)) (E : modularFunctionFieldFullC K N = F)
    (hmem : jqModC K ∈ F) (j₀ : K)
    (S : Finset (Place K F))
    (hS : ∀ P, P ∈ S ↔
      0 < P.ord ((⟨jqModC K, hmem⟩ : F) - algebraMap K F j₀)) :
    S.card = Nat.card {x : ModuliPoint N K // ModuliPoint.j x = j₀} := by
  subst E
  exact ModularCurve.card_places_modularFunctionFieldFullC_over_eq_natCard_moduliPoint_j_eq
    K N hN j₀ S hS

private theorem a4f_at_C (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (q N : ℕ) [Fact q.Prime] [CharP K q] [NeZero N] (hqN : ¬ q ∣ N) (j₀ : K)
    (S : Finset (Place K (modularFunctionFieldC K N)))
    (hS : ∀ P, P ∈ S ↔
      0 < P.ord ((⟨jqModC K, jqModC_mem K N⟩ : modularFunctionFieldC K N) -
        algebraMap K (modularFunctionFieldC K N) j₀)) :
    S.card = Nat.card {x : ModuliPoint N K // ModuliPoint.j x = j₀} := by
  have hN : (N : K) ≠ 0 := fun h => hqN ((CharP.cast_eq_zero_iff K q N).mp h)
  exact a4f_at K N hN (modularFunctionFieldC K N)
    (modularFunctionFieldC_eq_modularFunctionFieldFullC K q N hqN).symm
    (jqModC_mem K N) j₀ S hS

private theorem fibre_card (k : Type*) [Field k] [IsAlgClosed k] [DecidableEq k]
    (q N : ℕ) [Fact q.Prime] [CharP k q] [NeZero N] (hqN : ¬ q ∣ N)
    (W : Finset (Place k (modularFunctionFieldC k N)))
    (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces q N k) {a : k} (ha : a ∈ ssJSet q k) :
    (W.filter (fun w => w.evalAt (jGeomGen k N) = a)).card
      = Nat.card {x : ModuliPoint N k // ModuliPoint.j x = a} := by
  apply a4f_at_C k q N hqN
  intro P
  rw [Finset.mem_filter, hW]
  have hdef : (⟨jqModC k, jqModC_mem k N⟩ : modularFunctionFieldC k N) = jGeomGen k N := rfl
  rw [hdef]
  exact mem_ssPlaces_and_evalAt_eq_iff_ord_pos q N k ha P


/-! ## One supersingular place for each `j`-value at level one -/

theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  unfold dedekindPsi
  rw [Nat.divisors_one, Finset.filter_singleton, if_pos squarefree_one, Finset.sum_singleton]

theorem nuTwo_one : nuTwo 1 = 1 := by
  unfold nuTwo
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

theorem nuThree_one : nuThree 1 = 1 := by
  unfold nuThree
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p]

theorem cast_ne_zero_of_lt (hp5 : 5 ≤ p) {m : ℕ} (hm0 : 0 < m) (hm : m < 5) : (m : K) ≠ 0 := by
  intro h
  have h1 := (CharP.cast_eq_zero_iff K p m).1 h
  have h2 := Nat.le_of_dvd hm0 h1
  omega

/-- **At level one there is one moduli point over each `j₀`**, in characteristic `p ≥ 5`. -/
theorem natCard_moduliPoint_one (hp5 : 5 ≤ p) (j₀ : K) :
    Nat.card {x : ModuliPoint 1 K // ModuliPoint.j x = j₀} = 1 := by
  have h1 : ((1 : ℕ) : K) ≠ 0 := cast_ne_zero_of_lt hp5 one_pos (by norm_num)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt (K := K) hp5 two_pos (by norm_num)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast cast_ne_zero_of_lt (K := K) hp5 (by norm_num : 0 < 3) (by norm_num)
  by_cases h0 : j₀ = 0
  · subst h0
    have := three_mul_natCard_moduliPoint_j_eq_zero_eq_dedekindPsi_add_two_mul_nuThree_of_ne_zero 1 K h1 h2 h3
    rw [dedekindPsi_one, nuThree_one] at this
    omega
  by_cases h1728 : j₀ = 1728
  · subst h1728
    have := two_mul_natCard_moduliPoint_j_eq_1728_eq_dedekindPsi_add_nuTwo_of_ne_zero 1 K h1 h2 h3
    rw [dedekindPsi_one, nuTwo_one] at this
    omega
  · rw [natCard_moduliPoint_j_eq_eq_dedekindPsi_of_ne_zero 1 K h1 h2 h3 j₀ h0 h1728, dedekindPsi_one]

/-- **A supersingular place of level one is determined by its `j`-value**, for `p ≥ 5`. -/
theorem ss_evalAt_injOn (hp5 : 5 ≤ p) :
    Set.InjOn (fun w : Place K (modularFunctionFieldC K 1) => w.evalAt (jGeomGen K 1)) (ssPlaces p 1 K) := by
  intro w₁ h₁ w₂ h₂ heq
  set a := w₁.evalAt (jGeomGen K 1) with ha_def
  have ha : a ∈ ssJSet p K := h₁.2.2
  have hfin := ssPlaces_finite p 1 K
  set W : Finset (Place K (modularFunctionFieldC K 1)) := hfin.toFinset with hW_def
  have hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces p 1 K := fun w => Set.Finite.mem_toFinset _
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one (Fact.out)
  have hcard := fibre_card K p 1 hp1 W hW ha
  rw [natCard_moduliPoint_one hp5] at hcard
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard
  have m₁ : w₁ ∈ W.filter (fun w => w.evalAt (jGeomGen K 1) = a) :=
    Finset.mem_filter.2 ⟨(hW w₁).2 h₁, rfl⟩
  have m₂ : w₂ ∈ W.filter (fun w => w.evalAt (jGeomGen K 1) = a) :=
    Finset.mem_filter.2 ⟨(hW w₂).2 h₂, heq.symm⟩
  rw [hw, Finset.mem_singleton] at m₁ m₂
  rw [m₁, m₂]

/-! ## The diagonal of the modular curve -/

/-- The diagonal `Φ_ℓ(X, X)` of the modular polynomial, over `ℤ`. -/
def diagPoly {ℓ : ℕ} [NeZero ℓ] (data : ModularPolynomialData ℓ) : Polynomial ℤ :=
  data.Φ.eval₂ (RingHom.id (Polynomial ℤ)) Polynomial.X

/-- **The diagonal keeps its degree in every characteristic**: its leading coefficient is `±1`. -/
theorem diagPoly_map_ne_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (data : ModularPolynomialData ℓ) (L : Type*) [Field L] :
    (diagPoly data).map (Int.castRingHom L) ≠ 0 ∧
      ((diagPoly data).map (Int.castRingHom L)).natDegree = (diagPoly data).natDegree := by
  have hu := ModularPolynomialData.isUnit_leadingCoeff_diag ℓ hℓ.two_le (fun h => hℓ.not_isSquare h) data
  have hl : (Int.castRingHom L) (diagPoly data).leadingCoeff ≠ 0 := by
    show (Int.castRingHom L) (data.Φ.eval₂ (RingHom.id (Polynomial ℤ)) Polynomial.X).leadingCoeff ≠ 0
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> simp
  refine ⟨fun h => ?_, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hl⟩
  have h2 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom L) hl
  rw [h, Polynomial.leadingCoeff_zero] at h2
  exact hl h2.symm

/-- `Φ_ℓ(t, t)` read through the diagonal polynomial. -/
theorem diagPoly_eval {ℓ : ℕ} [NeZero ℓ] (data : ModularPolynomialData ℓ) {L : Type*} [CommRing L] (t : L) :
    ((diagPoly data).map (Int.castRingHom L)).eval t = data.Φ.eval₂ (Polynomial.aeval (R := ℤ) t).toRingHom t := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, diagPoly, Polynomial.hom_eval₂, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]
  congr 1

/-! ## Evaluation along a degeneracy map -/

theorem evalAt_along {F F' : Type*} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (w : Place K F') (hr : (Place.restrictAlong φ hφ w).IsRational) {g : F}
    (hg : g ∈ (Place.restrictAlong φ hφ w).toValuationSubring) :
    φ g ∈ w.toValuationSubring ∧ w.evalAt (φ g) = (Place.restrictAlong φ hφ w).evalAt g := by
  letI := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφ
  exact ⟨hg, Place.evalAt_algebraMap_eq_evalAt_restrict w hr hg⟩

/-- Evaluation at a rational place, as a ring map on its valuation ring. -/
def evRing {F : Type*} [Field F] [Algebra K F] (w : Place K F) (hw : w.IsRational) : w.toValuationSubring →+* K :=
  ((RingEquiv.ofBijective (algebraMap K w.ResidueField) ⟨w.algebraMap_residueField_injective, hw⟩).symm :
      w.ResidueField →+* K).comp (IsLocalRing.residue w.toValuationSubring)

theorem evRing_apply {F : Type*} [Field F] [Algebra K F] (w : Place K F) (hw : w.IsRational)
    (f : w.toValuationSubring) : evRing w hw f = w.evalAt f := by
  rw [w.evalAt_of_mem f.2]
  apply w.algebraMap_residueField_injective
  rw [w.algebraMap_residueInv hw]
  simp only [evRing, RingHom.comp_apply]
  exact (RingEquiv.ofBijective (algebraMap K w.ResidueField) ⟨w.algebraMap_residueField_injective, hw⟩).apply_symm_apply _

theorem jqNModC_congr (L : Type*) [CommRing L] {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    jqNModC L m = jqNModC L n := by
  subst h; rfl

/-- **A place of the roof over `x` by both maps puts `j(x)` on the diagonal**: `Φ_ℓ(j(x), j(x)) = 0`. -/
theorem diag_root {ℓ : ℕ} [NeZero ℓ] (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral) (data : ModularPolynomialData ℓ)
    (W : Place K (charLDegeneracyRoof K 1 ℓ)) {x : Place K (modularFunctionFieldC K 1)} (hx : x ∈ ssPlaces p 1 K)
    (hb : Place.restrictAlong (heckeBetaC K 1 ℓ) hβ W = x) (ha : Place.restrictAlong (heckeAlphaC K 1 ℓ) hα W = x) :
    ((diagPoly data).map (Int.castRingHom K)).eval (x.evalAt (jGeomGen K 1)) = 0 := by
  obtain ⟨hrat, ⟨hj, -⟩, -⟩ := hx
  have hW : W.IsRational := (Place.isRational_iff_deg_eq_one W).2 (place_deg_eq_one_charLDegeneracyRoof K 1 ℓ W)
  obtain ⟨hbm, hbe⟩ := evalAt_along (heckeBetaC K 1 ℓ) hβ W (hb ▸ hrat) (hb ▸ hj)
  obtain ⟨ham, hae⟩ := evalAt_along (heckeAlphaC K 1 ℓ) hα W (ha ▸ hrat) (ha ▸ hj)
  rw [hb] at hbe
  rw [ha] at hae
  set a : W.toValuationSubring := ⟨heckeAlphaC K 1 ℓ (jGeomGen K 1), ham⟩
  set b : W.toValuationSubring := ⟨heckeBetaC K 1 ℓ (jGeomGen K 1), hbm⟩
  set P : W.toValuationSubring := data.Φ.eval₂ (Polynomial.aeval (R := ℤ) a).toRingHom b
  set f : W.toValuationSubring →+* LaurentSeries K :=
    (charLDegeneracyRoof K 1 ℓ).val.toRingHom.comp W.toValuationSubring.subtype
  have hf_inj : Function.Injective f := fun u v h => Subtype.ext (Subtype.ext h)
  have hfa : f a = jqNModC K 1 := by
    rw [jqNModC_one]; rfl
  have hfb : f b = jqNModC K ℓ := rfl
  have hfP : f P = 0 := by
    have e : f.comp (Polynomial.aeval (R := ℤ) a).toRingHom = (Polynomial.aeval (R := ℤ) (f a)).toRingHom :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
    rw [Polynomial.hom_eval₂, e, hfa, hfb]
    have h := ModularPolynomialData.eval_jqNModC_mul_eq_zero data K 1
    rw [show jqNModC K (1 * ℓ) = jqNModC K ℓ from jqNModC_congr K (one_mul ℓ)] at h
    exact h
  have hP : P = 0 := hf_inj (by rw [hfP, map_zero])
  have hev : evRing W hW P = 0 := by rw [hP, map_zero]
  have e2 : (evRing W hW).comp (Polynomial.aeval (R := ℤ) a).toRingHom =
      (Polynomial.aeval (R := ℤ) (evRing W hW a)).toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
  rw [Polynomial.hom_eval₂, e2] at hev
  have hea : evRing W hW a = x.evalAt (jGeomGen K 1) := by rw [evRing_apply]; exact hae
  have heb : evRing W hW b = x.evalAt (jGeomGen K 1) := by rw [evRing_apply]; exact hbe
  rw [hea, heb] at hev
  rw [diagPoly_eval]
  exact hev

/-! ## The trace -/

/-- **The trace of the supersingular step at `ℓ` is bounded independently of the level**: for every half-step family whose
counts are the supersingular Hecke matrix (the family of `RH.FltInputs.ramanujan_every_level`), and every level `p ≥ 5`,
`Σᵢ countᵢᵢ ≤ (ℓ + 1) · deg Φ_ℓ(X, X)`. -/
theorem trace_le (hp5 : 5 ≤ p) [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)] {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
    (data : ModularPolynomialData ℓ) (F : YangMills.HalfStepFamily ↥(ssPlaces p 1 K)) (hFq : F.q = ℓ)
    (hcount : ∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p K 1 ℓ hα hβ j i) :
    (∑ i, (F.count i i : ℝ)) ≤ ((ℓ : ℝ) + 1) * (diagPoly data).natDegree := by
  set D := (diagPoly data).map (Int.castRingHom K) with hD
  obtain ⟨hD0, hDdeg⟩ := diagPoly_map_ne_zero hℓ data K
  have hroot : ∀ i, F.count i i ≠ 0 → D.IsRoot (i.1.evalAt (jGeomGen K 1)) := by
    intro i hi
    by_contra hnot
    apply hi
    have h0 : ssHeckeMatrixC p K 1 ℓ hα hβ i i = 0 := by
      simp only [ssHeckeMatrixC, Matrix.of_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
      rw [if_neg]
      rintro ⟨hb, ha⟩
      exact hnot (diag_root hα hβ data W i.2 hb ha)
    have h1 := hcount i i
    rw [h0] at h1
    exact_mod_cast h1
  have hle : ∀ i, (F.count i i : ℝ) ≤ (ℓ : ℝ) + 1 := by
    intro i
    have hw := F.ward i
    rw [hFq] at hw
    have h1 : F.count i i ≤ ℓ + 1 := hw ▸ Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast h1
  set S := Finset.univ.filter (fun i : ↥(ssPlaces p 1 K) => F.count i i ≠ 0)
  have hsum : (∑ i, (F.count i i : ℝ)) = ∑ i ∈ S, (F.count i i : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.count i i = 0
    · simp [h]
    · simp [h]
  have hS : S.card ≤ D.natDegree := by
    have hmaps : ∀ i ∈ S, i.1.evalAt (jGeomGen K 1) ∈ D.roots.toFinset := fun i hi =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots hD0).2 (hroot i (Finset.mem_filter.1 hi).2))
    have hinj : Set.InjOn (fun i : ↥(ssPlaces p 1 K) => i.1.evalAt (jGeomGen K 1)) S := by
      intro i _ j _ h
      exact Subtype.ext (ss_evalAt_injOn hp5 i.2 j.2 h)
    calc S.card ≤ D.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' D
  rw [hsum]
  calc ∑ i ∈ S, (F.count i i : ℝ) ≤ ∑ _i ∈ S, ((ℓ : ℝ) + 1) := Finset.sum_le_sum fun i _ => hle i
    _ = S.card * ((ℓ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (diagPoly data).natDegree * ((ℓ : ℝ) + 1) := by
        gcongr
        rw [← hDdeg]; exact_mod_cast hS
    _ = ((ℓ : ℝ) + 1) * (diagPoly data).natDegree := by ring

/-- **At every prime level `p ≥ 5`, for every prime `ℓ ≠ p`**: the Ramanujan network of `RH.FltInputs.ramanujan_every_level`
has its trace at `ℓ` at most `(ℓ + 1) · deg Φ_ℓ(X, X)`, independently of `p`. -/
theorem every_level_trace_le (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] (data : ModularPolynomialData ℓ) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧ F.Ramanujan ∧
      (∑ i, (F.count i i : ℝ)) ≤ ((ℓ : ℝ) + 1) * (diagPoly data).natDegree := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have hα := RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 ℓ
  have hβ := RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 ℓ
  obtain ⟨F, h1, h2, -, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hα hβ
  exact ⟨F, h1, h4, trace_le hp5 ℓ.prop hα hβ data F h1 h2⟩

end RH.PastExtremal.TraceBound

#print axioms RH.PastExtremal.TraceBound.natCard_moduliPoint_one
#print axioms RH.PastExtremal.TraceBound.ss_evalAt_injOn
#print axioms RH.PastExtremal.TraceBound.diagPoly_map_ne_zero
#print axioms RH.PastExtremal.TraceBound.diag_root
#print axioms RH.PastExtremal.TraceBound.trace_le
#print axioms RH.PastExtremal.TraceBound.every_level_trace_le
