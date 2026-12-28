import Vendor.Whole.Dec27.PastExtremal.HeckeRelation
import Vendor.Whole.Dec27.PastExtremal.SupersingularSerre
import Vendor.FLT.Theorems.Thm_ModularCurve_mem_ssJSet_of_mem_roots_fibrePoly
import Vendor.FLT.Theorems.Thm_ModularCurve_PhiGen_evalAtJ_injective

/-!
# The Hecke relation on the supersingular networks, mod `p`

Tom, 2026-12-27: "Build them".

`HeckeRelation.resultant_eq` is the Hecke relation `Res_Z(Φ_ℓ(X, Z), Φ_{ℓ^m}(Z, Y)) = Φ_{ℓ^{m+1}} Φ_{ℓ^{m−1}}^c` over `ℤ`. Read
at a supersingular `j(x)` in characteristic `p` and counted by root multiplicities at the supersingular `j(y)`:

* **`nmat_rel`**: the matrices `N_k(y, x) = mult_{j(y)} Φ_k(j(x), Y)` satisfy `N_{ℓ^m} N_ℓ = N_{ℓ^{m+1}} + c N_{ℓ^{m−1}}`, the
  sum over the middle running over the supersingular places (every root of `Φ_ℓ(j(x), Y)` is supersingular,
  `mem_ssJSet_of_mem_roots_fibrePoly`, and is the `j` of one place, `exists_ssPlace`, `TraceBound.ss_evalAt_injOn`);
  `N_1 = 1` (`fibrePoly_one`: `Φ_1(X, Y) = Y − X`).
* **`nmat_eq_cycMat`**: so `N_{ℓ^m}` is the cyclic Hecke matrix `c_m` of `N_ℓ`.
* **`cycDiag_of_entryMult`**: if the network's entry is the root multiplicity, `EntryMult p ℓ`
  (`ssHeckeMatrixC (y, x) = mult_{j(y)} Φ_ℓ(j(x), Y)`, **stated, not proved here**), a loop of `c_m` at `x` is a root of
  `Φ_{ℓ^m}(j(x), Y)` at `j(x)`: `CycDiag p ℓ`. **`serreMoments_of_entryMult`**: then `SerreMoments ℓ`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open AlgebraicCurve ModularCurve Polynomial Filter
attribute [-instance] ModularCurve.PhiGen.instNeZeroPhiGenCosetA WeierstrassCurve.instIsEllipticBaseChange WeierstrassCurve.Univ.Affine.instAddGroupPointFieldBaseChangeMvPolynomialCoeffIntCurve WeierstrassCurve.Univ.instIsEllipticFieldPointedCurve WeierstrassCurve.Univ.instCommRingPoly ModularCurve.instFiniteProjectiveLine ModularCurve.unimodularRowSetoid WeierstrassCurve.Affine.instIsScalarTowerPolynomialRatFuncFunctionField_vendor WeierstrassCurve.Affine.instAlgebraRatFuncFunctionField_vendor WeierstrassCurve.Affine.instIsScalarTowerRatFuncFunctionField_vendor WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral WeierstrassCurve.VeluQuotientJGates.instIsElliptic27a4 ModularCurve.ElevenA1.instDecidableEquation ModularCurve.ElevenA1.instDecidableNonsingular -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL WeierstrassCurve.twoVeluCurve_a₁ WeierstrassCurve.twoVeluCurve_a₂ WeierstrassCurve.twoVeluCurve_a₃ WeierstrassCurve.xVeluCurve_a₃ WeierstrassCurve.xVeluCurve_a₂ WeierstrassCurve.xVeluCurve_a₁ WeierstrassCurve.veluWSum_empty WeierstrassCurve.veluQuotient_a₁ WeierstrassCurve.veluQuotient_a₃ WeierstrassCurve.veluQuotient_empty WeierstrassCurve.veluTSum_empty WeierstrassCurve.veluQuotient_a₂ WeierstrassCurve.veluQuotient2_a₂ WeierstrassCurve.veluQuotient2_a₃ WeierstrassCurve.veluQuotient2_a₁ WeierstrassCurve.veluPointMap2_zero WeierstrassCurve.Affine.Point.coordsOrZero_some WeierstrassCurve.Affine.Point.coordsOrZero_zero WeierstrassCurve.veluY_empty WeierstrassCurve.veluX_empty
attribute [-simp] WeierstrassCurve.map_veluU WeierstrassCurve.map_veluT WeierstrassCurve.map_veluW WeierstrassCurve.map_veluGy WeierstrassCurve.map_veluGx WeierstrassCurve.map_veluWSum_singleton WeierstrassCurve.map_veluTSum_singleton WeierstrassCurve.veluPointMap3_zero WeierstrassCurve.vcInvEmbedding_apply compl₂EDSAux_neg_two compl₂EDSAux_zero WeierstrassCurve.ωe_zero WeierstrassCurve.Univ.pointedCurve_a₁ WeierstrassCurve.Univ.polyToField_polynomial WeierstrassCurve.Coeff.A₁.sizeOf_spec compl₂EDS_zero compl₂EDS_one WeierstrassCurve.Univ.Affine.smulY_zero Param.C.sizeOf_spec EllSequence.redInvarDenom_zero compl₂EDSAux_two compl₂EDSAux_neg_one compl₂EDSAux_one WeierstrassCurve.Coeff.A₆.sizeOf_spec WeierstrassCurve.ψc_neg WeierstrassCurve.Univ.Affine.smulY_one WeierstrassCurve.Univ.Affine.smulX_one WeierstrassCurve.Coeff.A₂.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₄ compl₂EDS_neg WeierstrassCurve.Univ.pointedCurve_a₃ EllSequence.redInvarDenom_two WeierstrassCurve.Univ.pointedCurve_a₆ Param.D.sizeOf_spec WeierstrassCurve.ωe_one WeierstrassCurve.Univ.Affine.smulX_zero WeierstrassCurve.Coeff.A₃.sizeOf_spec EllSequence.redInvarDenom_one WeierstrassCurve.Coeff.A₄.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₂
attribute [-simp] Param.B.sizeOf_spec compl₂EDS_two ModularCurve.ProjectiveLine.map_mk WeierstrassCurve.Affine.IsogenyEndDatum.mk.injEq WeierstrassCurve.Affine.IsogenyHomDatum.mk.sizeOf_spec WeierstrassCurve.Affine.IsogenyHomDatum.mk.injEq WeierstrassCurve.Affine.IsogenyEndDatum.mk.sizeOf_spec AlgebraicCurve.Pic0.coe_pushforwardAlongDegZero WeierstrassCurve.Affine.pointMapOfPushforward_apply WeierstrassCurve.Affine.pointClass_zero WeierstrassCurve.Affine.pic0ToPoint_pointClass WeierstrassCurve.Affine.deg_placeOfPoint WeierstrassCurve.Affine.coe_pointDivisor WeierstrassCurve.Affine.pointEquivPlace_symm_placeOfPoint WeierstrassCurve.Affine.pointEquivPlace_apply WeierstrassCurve.Affine.genusOnePic0Equiv_symm_apply WeierstrassCurve.Affine.pointDivisor_zero WeierstrassCurve.Affine.pic0ToPoint_mk WeierstrassCurve.Affine.divisorSum_single WeierstrassCurve.Affine.genusOnePic0Equiv_apply WeierstrassCurve.Affine.ratFuncToFunctionField_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal WeierstrassCurve.reducePoint_zero WeierstrassCurve.Affine.Point.galoisRep_apply PeriodPair.weierstrassCurve_a₆ PeriodPair.weierstrassCurve_a₃ PeriodPair.weierstrassCurve_a₁ PeriodPair.ofTau_ω₂ PeriodPair.scale_ω₂ PeriodPair.ofTau_ω₁ PeriodPair.toPoint_zero PeriodPair.toPoint_of_mem PeriodPair.weierstrassCurve_a₂ PeriodPair.ofTau_lattice
attribute [-simp] PeriodPair.scale_ω₁ PeriodPair.weierstrassCurve_a₄ AddMonoid.End.DualEndData.symm_trace AddMonoid.End.dualEndData_intCast_norm AddMonoid.End.DualEndData.ofCharPoly_norm AddMonoid.End.DualEndData.mk.sizeOf_spec AddMonoid.End.DualEndData.mk.injEq AddMonoid.End.DualEndData.ofCharPoly_dual AddMonoid.End.dualEndData_intCast_dual AddMonoid.End.DualEndData.intLinComb_norm AddMonoid.End.DualEndData.ofCharPoly_trace AddMonoid.End.DualEndData.intLinComb_dual AddMonoid.End.DualEndData.symm_dual AddMonoid.End.DualEndData.intLinComb_trace AddMonoid.End.dualEndData_intCast_trace AddMonoid.End.DualEndData.symm_norm WeierstrassCurve.Affine.Point.netCol_one WeierstrassCurve.Affine.Point.xOrZero_zero WeierstrassCurve.Affine.Point.netPairing_zero_right WeierstrassCurve.Affine.Point.netW20_some WeierstrassCurve.Affine.Point.netCol_zero WeierstrassCurve.Affine.Point.netPairing_zero_left WeierstrassCurve.Affine.Point.xOrZero_some WeierstrassCurve.Affine.Point.netW20_zero TateCurve.cauchyMulInt_zero TateCurve.cauchyMulInt3_zero TateCurve.tent_one TateCurve.Gz_zero TateCurve.cauchyMulInt_one TateCurve.tent_zero TateCurve.Fz_zero TateCurve.xCoeffFull_succ TateCurve.a₆Coeff_zero TateCurve.a₄Coeff_succ TateCurve.a₄Coeff_zero TateCurve.cauchyMul_zero TateCurve.a₆Coeff_succ TateCurve.yCoeffFull_succ TateCurve.xCoeffFull_zero TateCurve.yCoeffFull_zero
attribute [-simp] TateCurve.yfun_zero TateCurve.xfun_zero TateCurve.yTerm_zero TateCurve.xTerm_zero TateCurve.curve_a₂ TateCurve.b_one TateCurve.curve_a₁ TateCurve.term_zero TateCurve.curve_a₆ TateCurve.curve_a₄ TateCurve.curve_a₃ FLT.DivisorConvolution.sigma_zero_right FLT.DivisorConvolution.sigma_one_right FLT.DivisorConvolution.sigmaConv_one FLT.DivisorConvolution.sigmaConv_zero FormalCoordinates.mk.injEq WeierstrassCurve.formalParam_zero WeierstrassCurve.SmoothLocusReductionData.reduceHom₀_apply WeierstrassCurve.formalParam_some FormalCoordinates.mk.sizeOf_spec WeierstrassCurve.SmoothLocusReductionData.mk.injEq WeierstrassCurve.reducePointSmooth_zero WeierstrassCurve.SmoothLocusReductionData.mk.sizeOf_spec WeierstrassCurve.mem_zeroComponentSubgroup_iff


namespace RH.PastExtremal.HeckeMatrix

open RH.PastExtremal RH.PastExtremal.HeckeRelation RH.PastExtremal.SupersingularSerre

/-! ## The private lemmas of `card_eq_ssCountFormula_of_ssPlaces`, copied (as in `TraceBound.lean`) -/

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

/-! ## Supersingular `j`-values are places -/

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p]

/-- **Every supersingular `j`-value is the `j` of a level-one supersingular place**, `p ≥ 5`. -/
theorem exists_ssPlace (hp5 : 5 ≤ p) {a : K} (ha : a ∈ ssJSet p K) :
    ∃ x : ↥(ssPlaces p 1 K), x.1.evalAt (jGeomGen K 1) = a := by
  classical
  have hfin := ssPlaces_finite p 1 K
  have hW : ∀ w, w ∈ hfin.toFinset ↔ w ∈ ssPlaces p 1 K := fun w => Set.Finite.mem_toFinset _
  have hcard := fibre_card K p 1 (Nat.Prime.not_dvd_one Fact.out) hfin.toFinset hW ha
  rw [TraceBound.natCard_moduliPoint_one hp5] at hcard
  have hne : (hfin.toFinset.filter fun w => w.evalAt (jGeomGen K 1) = a).Nonempty := by
    rw [← Finset.card_pos, hcard]; norm_num
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hwW, hwa⟩ := Finset.mem_filter.1 hw
  exact ⟨⟨w, (hW w).1 hwW⟩, hwa⟩

/-- The `j`-value of a level-one supersingular place. -/
def jv (x : ↥(ssPlaces p 1 K)) : K := x.1.evalAt (jGeomGen K 1)

theorem jv_mem (x : ↥(ssPlaces p 1 K)) : jv x ∈ ssJSet p K := x.2.2.2

/-! ## Root multiplicities -/

theorem rootMult_prod {L : Type*} [Field L] (s : Multiset L[X]) (hs : ∀ f ∈ s, f ≠ 0) (a : L) :
    s.prod.rootMultiplicity a = (s.map (rootMultiplicity a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    have hf : f ≠ 0 := hs f (Multiset.mem_cons_self f s)
    have hs' : ∀ g ∈ s, g ≠ 0 := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, rootMultiplicity_mul (mul_ne_zero hf hp), ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem rootMult_pow {L : Type*} [Field L] {f : L[X]} (hf : f ≠ 0) (a : L) (n : ℕ) :
    (f ^ n).rootMultiplicity a = n * f.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih]; ring

/-- `Φ_1(X, Y) = Y − X`. -/
theorem fibrePoly_one (d : ModularPolynomialData 1) {L : Type*} [Field L] (a : L) : fibrePoly d.Φ a = X - C a := by
  have hdeg : d.Φ.natDegree = 1 := by rw [d.natDegree_eq, ModularCurve.dedekindPsi_one]
  have hX := d.monic.eq_X_add_C hdeg
  set g := d.Φ.coeff 0
  have h0 := d.eval_eq_zero
  rw [hX, eval₂_add, eval₂_X, eval₂_C] at h0
  have hjq : jqN 1 = jq := by rw [jqN, qExpand_one_apply]
  rw [hjq] at h0
  have hg : g = -Polynomial.X := by
    apply ModularCurve.PhiGen.evalAtJ_injective
    rw [map_neg, evalAtJ_X]
    linear_combination h0
  rw [fibrePoly, hX, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hg]
  simp [sub_eq_add_neg]

/-! ## The root-multiplicity matrices -/

variable (p K) in
/-- `N_k(y, x)`: the multiplicity of `j(y)` as a root of `Φ_k(j(x), Y)`. -/
def Nmat {k : ℕ} [NeZero k] (d : ModularPolynomialData k) : Matrix ↥(ssPlaces p 1 K) ↥(ssPlaces p 1 K) ℝ :=
  fun y x => ((fibrePoly d.Φ (jv x)).rootMultiplicity (jv y) : ℝ)

theorem fibrePoly_ne_zero {k : ℕ} [NeZero k] (d : ModularPolynomialData k) (a : K) : fibrePoly d.Φ a ≠ 0 :=
  (HeckeRelation.fibrePoly_monic d a).1.ne_zero

/-- **A sum over the roots of `Φ_ℓ(j(x), Y)` is a sum over the supersingular places**, weighted by `N_ℓ`. -/
theorem sum_roots [Fintype ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {ℓ : ℕ} [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (dℓ : ModularPolynomialData ℓ) (x : ↥(ssPlaces p 1 K)) (f : K → ℝ) :
    ((fibrePoly dℓ.Φ (jv x)).roots.map f).sum = ∑ x', Nmat p K dℓ x' x * f (jv x') := by
  classical
  set P := fibrePoly dℓ.Φ (jv x)
  have hP : P ≠ 0 := fibrePoly_ne_zero dℓ _
  rw [Finset.sum_multiset_map_count]
  have hinj : Set.InjOn (fun x' : ↥(ssPlaces p 1 K) => jv x') (Finset.univ : Finset ↥(ssPlaces p 1 K)) :=
    fun a _ b _ h => Subtype.ext (TraceBound.ss_evalAt_injOn hp5 a.2 b.2 h)
  have hR : ∑ x', Nmat p K dℓ x' x * f (jv x') =
      ∑ r ∈ Finset.univ.image (fun x' : ↥(ssPlaces p 1 K) => jv x'), (P.rootMultiplicity r : ℝ) * f r := by
    rw [Finset.sum_image fun a ha b hb h => hinj ha hb h]
    rfl
  rw [hR, Finset.sum_congr rfl fun r _ => by rw [count_roots, nsmul_eq_mul]]
  apply Finset.sum_subset
  · intro r hr
    have hr' := Multiset.mem_toFinset.1 hr
    obtain ⟨x', hx'⟩ := exists_ssPlace hp5 (mem_ssJSet_of_mem_roots_fibrePoly p hℓp dℓ (jv_mem x) hr')
    exact Finset.mem_image.2 ⟨x', Finset.mem_univ _, hx'⟩
  · intro r _ hr
    have : P.rootMultiplicity r = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro h
      exact absurd (Multiset.mem_toFinset.2 ((mem_roots hP).2 h)) hr
    rw [this, Nat.cast_zero, zero_mul]

/-- **The Hecke relation on the supersingular places.** -/
theorem nmat_rel [Fintype ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {ℓ m : ℕ} (hℓ : ℓ.Prime) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (hm : 1 ≤ m) [NeZero ℓ] [NeZero (ℓ ^ m)] [NeZero (ℓ ^ (m + 1))] [NeZero (ℓ ^ (m - 1))]
    (dℓ : ModularPolynomialData ℓ) (dM : ModularPolynomialData (ℓ ^ m)) (dN : ModularPolynomialData (ℓ ^ (m + 1)))
    (dD : ModularPolynomialData (ℓ ^ (m - 1))) (x y : ↥(ssPlaces p 1 K)) :
    ∑ x', Nmat p K dM y x' * Nmat p K dℓ x' x =
      Nmat p K dN y x + ((if m = 1 then ℓ + 1 else ℓ : ℕ) : ℝ) * Nmat p K dD y x := by
  have hres := congrArg (fun R => fibrePoly R (jv x)) (resultant_eq hℓ hm dℓ dM dN dD)
  rw [fib_resultant dℓ dM (jv x) (IsAlgClosed.splits _)] at hres
  have hmul : fibrePoly (dN.Φ * dD.Φ ^ (if m = 1 then ℓ + 1 else ℓ)) (jv x) =
      fibrePoly dN.Φ (jv x) * fibrePoly dD.Φ (jv x) ^ (if m = 1 then ℓ + 1 else ℓ) := by
    simp only [fibrePoly, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmul] at hres
  have h := congrArg (rootMultiplicity (jv y)) hres
  rw [rootMult_prod _ (fun f hf => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hf; exact fibrePoly_ne_zero dM z),
    rootMultiplicity_mul (mul_ne_zero (fibrePoly_ne_zero dN _) (pow_ne_zero _ (fibrePoly_ne_zero dD _))),
    rootMult_pow (fibrePoly_ne_zero dD _), Multiset.map_map] at h
  have key : ((fibrePoly dℓ.Φ (jv x)).roots.map fun z => ((fibrePoly dM.Φ z).rootMultiplicity (jv y) : ℝ)).sum =
      ((fibrePoly dN.Φ (jv x)).rootMultiplicity (jv y) : ℝ) +
        ((if m = 1 then ℓ + 1 else ℓ : ℕ) : ℝ) * ((fibrePoly dD.Φ (jv x)).rootMultiplicity (jv y) : ℝ) := by
    have e : ((fibrePoly dℓ.Φ (jv x)).roots.map fun z => ((fibrePoly dM.Φ z).rootMultiplicity (jv y) : ℝ)).sum =
        ((((fibrePoly dℓ.Φ (jv x)).roots.map (rootMultiplicity (jv y) ∘ fun z => fibrePoly dM.Φ z)).sum : ℕ) : ℝ) := by
      rw [Nat.cast_multiset_sum, Multiset.map_map]
      rfl
    rw [e, h]
    push_cast
    ring
  rw [sum_roots hp5 hℓp dℓ x] at key
  unfold Nmat
  rw [← key]
  exact Finset.sum_congr rfl fun x' _ => mul_comm _ _

/-! ## The cyclic matrices are the root-multiplicity matrices -/

theorem cycMat_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (m : ℕ) :
    cycMat q T m * T = T * cycMat q T m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [cycMat]
    | 1, _ => simp [cycMat]
    | 2, _ =>
      simp only [cycMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    | k + 3, ih =>
      have h1 := ih (k + 2) (by omega)
      have h0 := ih (k + 1) (by omega)
      show (T * cycMat q T (k + 2) - q • cycMat q T (k + 1)) * T = T * (T * cycMat q T (k + 2) - q • cycMat q T (k + 1))
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h1, h0]

theorem cycMat_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (m : ℕ) :
    cycMat q T.transpose m = (cycMat q T m).transpose := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [cycMat]
    | 1, _ => simp [cycMat]
    | 2, _ => simp [cycMat, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul]
    | k + 3, ih =>
      show T.transpose * cycMat q T.transpose (k + 2) - q • cycMat q T.transpose (k + 1) =
        (T * cycMat q T (k + 2) - q • cycMat q T (k + 1)).transpose
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_mul, ← Matrix.transpose_mul, cycMat_comm, Matrix.transpose_mul]

/-- The modular polynomial data at `k`. -/
def pd (k : ℕ) [NeZero k] : ModularPolynomialData k := Classical.choice (nonempty_modularPolynomialData k)

theorem nmat_one [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) (d : ModularPolynomialData 1) :
    Nmat p K d = 1 := by
  ext y x
  unfold Nmat
  rw [fibrePoly_one, rootMultiplicity_X_sub_C, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · have hj : jv y ≠ jv x := fun e => h (Subtype.ext (TraceBound.ss_evalAt_injOn hp5 y.2 x.2 e))
    simp [h, hj]

theorem nmat_congr {k k' : ℕ} [NeZero k] [NeZero k'] (h : k = k') (d : ModularPolynomialData k)
    (d' : ModularPolynomialData k') : Nmat p K d = Nmat p K d' := by
  unfold Nmat
  rw [phi_congr h d d']

/-- **The cyclic Hecke matrix of `N_ℓ` is `N_{ℓ^m}`.** -/
theorem nmat_eq_cycMat [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)] (hp5 : 5 ≤ p) {ℓ : ℕ} (hℓ : ℓ.Prime) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    [NeZero ℓ] (m : ℕ) :
    haveI : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.ne_zero⟩
    Nmat p K (pd (ℓ ^ m)) = cycMat (ℓ : ℝ) (Nmat p K (pd ℓ)) m := by
  have hpow : ∀ k, NeZero (ℓ ^ k) := fun k => ⟨pow_ne_zero k hℓ.ne_zero⟩
  have hrel : ∀ m', 1 ≤ m' → Nmat p K (pd (ℓ ^ m')) * Nmat p K (pd ℓ) =
      Nmat p K (pd (ℓ ^ (m' + 1))) + ((if m' = 1 then ℓ + 1 else ℓ : ℕ) : ℝ) • Nmat p K (pd (ℓ ^ (m' - 1))) := by
    intro m' hm'
    ext y x
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact nmat_rel hp5 hℓ hℓp hm' _ _ _ _ x y
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => rw [nmat_congr (pow_zero ℓ) _ (pd 1), nmat_one hp5]; rfl
    | 1, _ => rw [nmat_congr (pow_one ℓ) _ (pd ℓ)]; rfl
    | 2, _ =>
      have h := hrel 1 le_rfl
      rw [if_pos rfl, nmat_congr (pow_one ℓ) _ (pd ℓ), nmat_congr (show ℓ ^ (1 - 1) = 1 by simp) _ (pd 1),
        nmat_one hp5] at h
      show Nmat p K (pd (ℓ ^ 2)) = Nmat p K (pd ℓ) * Nmat p K (pd ℓ) - ((ℓ : ℝ) + 1) • 1
      rw [h]
      push_cast
      abel
    | k + 3, ih =>
      have h := hrel (k + 2) (by omega)
      rw [if_neg (by omega)] at h
      have e1 := ih (k + 2) (by omega)
      have e0 := ih (k + 1) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega, e1, e0] at h
      show Nmat p K (pd (ℓ ^ (k + 3))) =
        Nmat p K (pd ℓ) * cycMat (ℓ : ℝ) (Nmat p K (pd ℓ)) (k + 2) - (ℓ : ℝ) • cycMat (ℓ : ℝ) (Nmat p K (pd ℓ)) (k + 1)
      rw [← cycMat_comm, h]
      abel

/-! ## The diagonal -/

/-- **The network's entry is the root multiplicity** of `j(y)` in `Φ_ℓ(j(x), Y)`, at level `p`. Stated, not proved here. -/
def EntryMult (p ℓ : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p] [Fintype ↥(ssPlaces p 1 K)]
    [DecidableEq ↥(ssPlaces p 1 K)] [NeZero ℓ] (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral) (d : ModularPolynomialData ℓ) (x y : ↥(ssPlaces p 1 K)),
      (ssHeckeMatrixC p K 1 ℓ hα hβ y x : ℝ) = ((fibrePoly d.Φ (x.1.evalAt (jGeomGen K 1))).rootMultiplicity
        (y.1.evalAt (jGeomGen K 1)) : ℝ)

/-- **The Hecke relation's diagonal from the entry**: with `EntryMult p ℓ` at a prime level `p ≥ 5`, `ℓ ≠ p` prime,
`CycDiag p ℓ` holds. -/
theorem cycDiag_of_entryMult {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hE : EntryMult p ℓ) : CycDiag p ℓ := by
  intro K _ _ _ _ _ _ _ hα hβ m _ data x hm hloop
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hS : ssCnt p K ℓ hα hβ = (Nmat p K (pd ℓ)).transpose := by
    ext i j
    show (ssHeckeMatrixC p K 1 ℓ hα hβ j i : ℝ) = ((fibrePoly (pd ℓ).Φ (jv i)).rootMultiplicity (jv j) : ℝ)
    exact hE K hα hβ (pd ℓ) i j
  rw [hS, cycMat_transpose, Matrix.transpose_apply] at hloop
  have hxx := congrFun (congrFun (nmat_eq_cycMat (K := K) hp5 hℓ hℓp m) x) x
  rw [← hxx] at hloop
  have hpos : 0 < (fibrePoly (pd (ℓ ^ m)).Φ (jv x)).rootMultiplicity (jv x) := by
    have : ((fibrePoly (pd (ℓ ^ m)).Φ (jv x)).rootMultiplicity (jv x) : ℝ) ≠ 0 := hloop
    exact Nat.pos_of_ne_zero (by exact_mod_cast this)
  have hroot := (rootMultiplicity_pos (fibrePoly_ne_zero _ _)).1 hpos
  rw [ModularPolynomialData.eq_all _ data (pd (ℓ ^ m))]
  rw [TraceBound.diagPoly_eval]
  rw [IsRoot, fibrePoly, eval_map] at hroot
  convert hroot using 2
  all_goals first
    | rfl
    | (refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_; simp [jv])

/-- **Serre's moments for the supersingular networks from the entry.** -/
theorem serreMoments_of_entryMult (ℓ : Nat.Primes) (h : ∀ᶠ p in atTop, p.Prime → EntryMult p ℓ) :
    SerreMoments ℓ := by
  refine serreMoments_of_cycDiag ℓ ?_
  filter_upwards [h, eventually_ge_atTop (5 + (ℓ : ℕ) + 1)] with p hp hp5 hpp
  exact cycDiag_of_entryMult hpp (by omega) ℓ.2 (by omega) (hp hpp)

end RH.PastExtremal.HeckeMatrix

#print axioms RH.PastExtremal.HeckeMatrix.nmat_rel
#print axioms RH.PastExtremal.HeckeMatrix.nmat_eq_cycMat
#print axioms RH.PastExtremal.HeckeMatrix.cycDiag_of_entryMult
#print axioms RH.PastExtremal.HeckeMatrix.serreMoments_of_entryMult
