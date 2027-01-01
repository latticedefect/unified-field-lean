import Vendor.Whole.Jan01.CuspBridge.AlpogeNorm

/-!
# The cusp bridge: OpenAI's automorphic quotient is Alpöge's `Γ₁\G¹`, with its measure

Tom, 2027-01-01: "we have it, build it, connect it".

OpenAI's `A.Space = G ⧸ A.center` (left cosets `g · centre`) is, through `WeilSpace.spaceEquiv`, the quotient `G¹ ⧸ Γ1` of the
norm-one group by the rational points; `glEquiv` carries `G¹` onto Alpöge's `normOneGL F n` and `Γ1` onto `rationalGLOne F n`
(`AlpogeNorm.lean`), and `g ↦ g⁻¹` turns left cosets `h Γ1` into Alpöge's right cosets `Γ₁ x` (`RightCosetSpace`).

Proved here, for every number field `F`, `C`, `A : Atlas C n` with `A.Sound`, `0 < n`, with no hypothesis:
* `normOneEquiv A hA : G1 A hA ≃* normOneGL F n` (restriction of `glEquiv`, continuous both ways);
* `alpogeEquiv A hA hn : A.Space ≃ᵐ RightCosetSpace (rationalGLOne F n)`, with
  `alpogeEquiv_smul`: `alpogeEquiv (h • y) = rightMul (normOneEquiv h)⁻¹ (alpogeEquiv y)` for `h ∈ G¹`;
* **`map_space_eq`**: for every Haar measure `μ` on `normOneGL F n`,
  `A.space.map (alpogeEquiv A hA hn) = c • quotientMeasure (rationalGLOne F n) μ` for some `c > 0`.
Joined by name: Alpöge's `quotientMeasure`, `measurePreserving_rightMul`, `isFiniteMeasure_quotientMeasure`,
`isMulRightInvariant_normOneGL`, `measure_fundamentalDomain_pos_lt_top`; `WeilSpace` (`spaceEquiv`, `fFun_smul`,
`smulInvariant_map`, `countable_Γ1`, `discrete_Γ1`); `Weil.invariant_unique`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.AlpogeSpace

open NumberField IsDedekindDomain Filter Topology Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open RH.CuspBridge.WeilSpace RH.CuspBridge.AlpogeNorm
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}
variable (A : Atlas C n) (hA : A.Sound)

/-! ## 1. `G¹ ≅ normOneGL` -/

/-- `glEquiv` restricted to the norm-one groups. -/
def normOneEquiv : G1 A hA ≃* normOneGL F n where
  toFun h := ⟨glEquiv C n (h : MGL n (Adeles C)), (mem_G1_iff A hA (h : MGL n (Adeles C))).1 h.2⟩
  invFun x := ⟨(glEquiv C n).symm x, (mem_G1_iff A hA _).2 (by simp)⟩
  left_inv h := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (map_mul (glEquiv C n) (a : MGL n (Adeles C)) b)

lemma normOneEquiv_coe (h : G1 A hA) :
    ((normOneEquiv A hA h : normOneGL F n) : AdelicGLn.AdelicGL F n) = glEquiv C n (h : MGL n (Adeles C)) := rfl

lemma continuous_normOneEquiv : Continuous (normOneEquiv A hA) :=
  ((glEquiv C n).continuous.comp continuous_subtype_val).subtype_mk _

lemma continuous_normOneEquiv_symm : Continuous (normOneEquiv A hA).symm :=
  ((glEquiv C n).symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma normOneEquiv_mem_iff (h : G1 A hA) :
    h ∈ Γ1 A hA ↔ normOneEquiv A hA h ∈ rationalGLOne F n := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    change AdelicGLn.diagonal F n γ = glEquiv C n (h : MGL n (Adeles C))
    rw [← glEquiv_rational_eq_diagonal A hA, hγ]
    rfl
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    apply (glEquiv C n).injective
    rw [glEquiv_rational_eq_diagonal A hA]
    exact hγ

/-! ## 2. `G¹ ⧸ Γ1 ≃ Γ₁ \ normOneGL` -/

/-- `[h] ↦ Γ₁ (φ h)⁻¹`. -/
def psi : G1 A hA ⧸ Γ1 A hA → RightCosetSpace (rationalGLOne F n) :=
  Quotient.lift (s := QuotientGroup.leftRel (Γ1 A hA))
    (fun h => RightCosetSpace.mk _ (normOneEquiv A hA h)⁻¹) fun a b hab => by
      have hm := (normOneEquiv_mem_iff A hA _).1 (QuotientGroup.leftRel_apply.1 hab)
      refine RightCosetSpace.mk_eq_mk_iff.2 ⟨⟨_, hm⟩, ?_⟩
      change normOneEquiv A hA (a⁻¹ * b) * (normOneEquiv A hA b)⁻¹ = (normOneEquiv A hA a)⁻¹
      rw [map_mul, map_inv]
      group

/-- `Γ₁ x ↦ [φ⁻¹ x⁻¹]`. -/
def psiInv : RightCosetSpace (rationalGLOne F n) → G1 A hA ⧸ Γ1 A hA :=
  Quotient.lift (s := MulAction.orbitRel (rationalGLOne F n) (normOneGL F n))
    (fun x => (QuotientGroup.mk ((normOneEquiv A hA).symm x⁻¹) : G1 A hA ⧸ Γ1 A hA)) fun a b h => by
      obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 h
      refine QuotientGroup.eq.2 ((normOneEquiv_mem_iff A hA _).2 ?_)
      have e : normOneEquiv A hA (((normOneEquiv A hA).symm a⁻¹)⁻¹ * (normOneEquiv A hA).symm b⁻¹) =
          (γ : normOneGL F n) := by
        rw [map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, ← hγ]
        change (((γ : normOneGL F n) * b)⁻¹)⁻¹ * b⁻¹ = _
        group
      rw [e]
      exact γ.2

lemma psiInv_psi (x : G1 A hA ⧸ Γ1 A hA) : psiInv A hA (psi A hA x) = x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk ((normOneEquiv A hA).symm ((normOneEquiv A hA h)⁻¹)⁻¹) : G1 A hA ⧸ Γ1 A hA) = _
  rw [inv_inv, MulEquiv.symm_apply_apply]

lemma psi_psiInv (y : RightCosetSpace (rationalGLOne F n)) : psi A hA (psiInv A hA y) = y := by
  obtain ⟨x, rfl⟩ := RightCosetSpace.mk_surjective _ y
  change RightCosetSpace.mk _ (normOneEquiv A hA ((normOneEquiv A hA).symm x⁻¹))⁻¹ = _
  rw [MulEquiv.apply_symm_apply, inv_inv]

lemma psi_smul (h : G1 A hA) (x : G1 A hA ⧸ Γ1 A hA) :
    psi A hA (h • x) = RightCosetSpace.rightMul _ (normOneEquiv A hA h)⁻¹ (psi A hA x) := by
  obtain ⟨h', rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk]
  change RightCosetSpace.mk _ (normOneEquiv A hA (h * h'))⁻¹ =
    RightCosetSpace.mk _ ((normOneEquiv A hA h')⁻¹ * (normOneEquiv A hA h)⁻¹)
  rw [map_mul, mul_inv_rev]

section Meas

variable [BorelSpace (MGL n (Adeles C))]

lemma measurable_psi : Measurable (psi A hA) :=
  measurable_from_quotient.2 ((RightCosetSpace.measurable_mk _).comp
    ((continuous_inv.comp (continuous_normOneEquiv A hA)).measurable))

lemma measurable_psiInv : Measurable (psiInv A hA) :=
  measurable_from_quotient.2 ((measurable_quotient_mk'' (s := QuotientGroup.leftRel (Γ1 A hA))).comp
    (((continuous_normOneEquiv_symm A hA).comp continuous_inv).measurable))

/-- `G¹ ⧸ Γ1 ≃ᵐ Γ₁ \ normOneGL`. -/
def quotEquiv : (G1 A hA ⧸ Γ1 A hA) ≃ᵐ RightCosetSpace (rationalGLOne F n) where
  toFun := psi A hA
  invFun := psiInv A hA
  left_inv := psiInv_psi A hA
  right_inv := psi_psiInv A hA
  measurable_toFun := measurable_psi A hA
  measurable_invFun := measurable_psiInv A hA

end Meas

/-! ## 3. OpenAI's quotient is Alpöge's, with its measure -/

/-- **`A.Space ≃ᵐ Γ₁ \ normOneGL`.** -/
def alpogeEquiv (hn : 0 < n) : A.Space ≃ᵐ RightCosetSpace (rationalGLOne F n) :=
  have := hA.borel
  (spaceEquiv A hA hn).symm.trans (quotEquiv A hA)

lemma alpogeEquiv_apply (hn : 0 < n) (y : A.Space) :
    alpogeEquiv A hA hn y = psi A hA (fFun A hA hn y) := rfl

lemma alpogeEquiv_smul (hn : 0 < n) (h : G1 A hA) (y : A.Space) :
    alpogeEquiv A hA hn ((h : MGL n (Adeles C)) • y) =
      RightCosetSpace.rightMul _ (normOneEquiv A hA h)⁻¹ (alpogeEquiv A hA hn y) := by
  rw [alpogeEquiv_apply, alpogeEquiv_apply, fFun_smul, psi_smul]

/-- **OpenAI's `A.space` is a positive multiple of Alpöge's `quotientMeasure`.** -/
theorem map_space_eq (hn : 0 < n) (μ : Measure (normOneGL F n)) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      A.space.map (alpogeEquiv A hA hn) = c • RightCosetSpace.quotientMeasure (rationalGLOne F n) μ := by
  have := hA.borel
  have := hA.finite
  have : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL (n := n) C
  have : SecondCountableTopology (G1 A hA) :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have : LocallyCompactSpace (G1 A hA) :=
    (isClosed_G1 A hA).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := countable_Γ1 A hA
  have := discrete_Γ1 A hA
  have hfin := isFiniteMeasure_quotientMeasure (K := F) (n := n) μ
  have := isMulRightInvariant_normOneGL (K := F) (n := n) μ
  set ν := RightCosetSpace.quotientMeasure (rationalGLOne F n) μ
  have hpi := measurable_psiInv A hA
  have hp := measurable_psi A hA
  have hf := measurable_fFun A hA hn
  -- the two measures on `G¹ ⧸ Γ1`
  have : SMulInvariantMeasure (MGL n (Adeles C)) A.Space A.space :=
    ⟨fun g _ hs => (hA.invariant g).measure_preimage hs.nullMeasurableSet⟩
  have h1 := smulInvariant_map A hA hn A.space
  have h2 : SMulInvariantMeasure (G1 A hA) (G1 A hA ⧸ Γ1 A hA) (ν.map (psiInv A hA)) :=
    ⟨fun h B hB => by
      have hmeas : MeasurableSet ((fun y : G1 A hA ⧸ Γ1 A hA => h • y) ⁻¹' B) :=
        RH.CuspBridge.Weil.measurable_smul_quot (Γ1 A hA) h hB
      rw [Measure.map_apply hpi hmeas, Measure.map_apply hpi hB]
      have e : psiInv A hA ⁻¹' ((fun y => h • y) ⁻¹' B) =
          RightCosetSpace.rightMul _ (normOneEquiv A hA h)⁻¹ ⁻¹' (psiInv A hA ⁻¹' B) := by
        ext y
        simp only [mem_preimage]
        have := psi_smul A hA h (psiInv A hA y)
        rw [psi_psiInv] at this
        rw [← this, psiInv_psi]
      rw [e]
      exact (RightCosetSpace.measurePreserving_rightMul (Γ := rationalGLOne F n) μ _).measure_preimage
        (hpi hB).nullMeasurableSet⟩
  have hν0 : ν ≠ 0 := by
    intro h0
    have hpos := (RightCosetSpace.measure_fundamentalDomain_pos_lt_top (rationalGLOne F n) μ).1
    have hq : ν univ = μ (RightCosetSpace.fundamentalDomain (rationalGLOne F n)) := by
      change (Measure.map (RightCosetSpace.mk (rationalGLOne F n))
        (μ.restrict (RightCosetSpace.fundamentalDomain (rationalGLOne F n)))) univ = _
      rw [Measure.map_apply (RightCosetSpace.measurable_mk _)
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    rw [h0, Measure.coe_zero, Pi.zero_apply] at hq
    rw [← hq] at hpos
    exact lt_irrefl _ hpos
  have backν : (ν.map (psiInv A hA)).map (psi A hA) = ν := by
    rw [Measure.map_map hp hpi]
    have : psi A hA ∘ psiInv A hA = id := funext (psi_psiInv A hA)
    rw [this, Measure.map_id]
  have hne : ν.map (psiInv A hA) ≠ 0 := fun h => hν0 (by rw [← backν, h, Measure.map_zero])
  obtain ⟨c, hc⟩ := RH.CuspBridge.Weil.invariant_unique (Γ1 A hA) (μ₂ := ν.map (psiInv A hA))
    (A.space.map (fFun A hA hn)) hne
  have hmap : A.space.map (alpogeEquiv A hA hn) = c • ν := by
    have : (alpogeEquiv A hA hn : A.Space → _) = psi A hA ∘ fFun A hA hn := rfl
    rw [this, ← Measure.map_map hp hf, hc, Measure.map_smul, backν]
  refine ⟨c, pos_iff_ne_zero.2 fun hc0 => ?_, hmap⟩
  · rw [hc0, zero_smul] at hmap
    have := congrArg (fun m : Measure _ => m univ) hmap
    simp only [Measure.coe_zero, Pi.zero_apply] at this
    rw [Measure.map_apply (alpogeEquiv A hA hn).measurable MeasurableSet.univ, preimage_univ] at this
    exact hA.nonzero (Measure.measure_univ_eq_zero.1 this)

end RH.CuspBridge.AlpogeSpace

#print axioms RH.CuspBridge.AlpogeSpace.normOneEquiv
#print axioms RH.CuspBridge.AlpogeSpace.alpogeEquiv
#print axioms RH.CuspBridge.AlpogeSpace.alpogeEquiv_smul
#print axioms RH.CuspBridge.AlpogeSpace.map_space_eq
