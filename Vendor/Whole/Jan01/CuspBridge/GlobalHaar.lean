import Vendor.Whole.Jan01.CuspBridge.GlobalPeriod
import Vendor.Whole.Jan01.CuspBridge.WeilSpace

/-!
# The cusp bridge, part B4 (closure, second piece): `A.haar` on compacts against `A.space`

Tom, 2027-01-01: "keep going" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4, cuspidality on the closure).

For `G = MGL n (Adeles C)`, `A : Atlas C n` with `A.Sound`, `0 < n`, proved here with no hypothesis:
* `right_mul_bound`: for a Haar measure `μ` and a compact `V`, right translation by `v ∈ V` changes `μ`-integrals over a set
  `K` by at most a fixed factor, into integrals over `K * V` (the modular factor `map (· * v) μ = c(v) • μ` is bounded on `V`,
  by evaluation on a compact neighbourhood of `1`);
* `space_bound`: for compact `L`, `∫⁻ y in L, ‖f ⟦y⟧‖ ∂A.haar ≤ M · ∫⁻ ‖f‖ ∂A.space` for every measurable `f : A.Space → ℂ`.
  The proof: `A.haar` is a multiple of the image of `haar(G¹) ⊗ Lebesgue` under `(h, s) ↦ h · Z(s)` (both left invariant,
  by uniqueness of Haar measure); the integrand does not see `s`; on `G¹`, Weil's unfolding of the transported `A.space`
  is a nonzero multiple of `haar(G¹)` (`Weil.unfold_eq_smul_haar`), and a compact set meets each `Γ1`-coset in at most
  `N` points (`Weil.count_le`);
* `period_bound`: for compact `K`, `∫⁻ y in K, ∫⁻ u, ‖f (A.project (u * y⁻¹))‖ ∂A.period ∂A.haar ≤ M · ∫⁻ ‖f‖ ∂A.space`,
  from the last two and `period_lintegral` (`GlobalPeriod.lean`); it is proved in `GlobalClosure.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory Measure
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped ENNReal NNReal Pointwise

/-! ## 1. Right translation of a Haar measure -/

section RightMul

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

lemma right_mul_bound (μ : Measure G) [IsHaarMeasure μ] {V : Set G} (hV : IsCompact V) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ v ∈ V, ∀ (Φ : G → ℝ≥0∞) (K : Set G),
      ∫⁻ y in K, Φ (y * v) ∂μ ≤ M * ∫⁻ y in K * V, Φ y ∂μ := by
  obtain ⟨E, hEc, hE⟩ := exists_compact_mem_nhds (1 : G)
  have hE0 : μ E ≠ 0 := (measure_pos_of_mem_nhds μ hE).ne'
  have hEV : IsCompact (E * V⁻¹) := hEc.mul hV.inv
  refine ⟨μ (E * V⁻¹) / μ E, ENNReal.div_ne_top hEV.measure_lt_top.ne hE0, fun v hv Φ K => ?_⟩
  let e : G ≃ᵐ G := MeasurableEquiv.mulRight v
  set c := haarScalarFactor (map (· * v) μ) μ with hc
  have hmap : map (· * v) μ = c • μ := isMulLeftInvariant_eq_smul _ _
  -- the factor is bounded
  have hcle : (c : ℝ≥0∞) ≤ μ (E * V⁻¹) / μ E := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hE0) (Or.inl hEc.measure_lt_top.ne)]
    have h1 : map (· * v) μ E = c * μ E := by rw [hmap]; rfl
    rw [← h1, map_apply (measurable_mul_const v) hEc.measurableSet]
    refine measure_mono fun y hy => ⟨y * v, hy, v⁻¹, Set.inv_mem_inv.2 hv, by group⟩
  -- change of variables
  have h2 : ∫⁻ y in K, Φ (y * v) ∂μ = c * ∫⁻ z in (fun z => z * v⁻¹) ⁻¹' K, Φ z ∂μ := by
    have h3 : ∫⁻ y in K, Φ (y * v) ∂μ = ∫⁻ z, Φ z ∂((μ.restrict K).map e) :=
      (lintegral_map_equiv Φ e).symm
    have h4 : (μ.restrict K).map e = (μ.map e).restrict ((fun z => z * v⁻¹) ⁻¹' K) := by
      rw [e.restrict_map]
      congr 2
      ext y; simp [e, MeasurableEquiv.mulRight]
    rw [h3, h4]
    have h5 : μ.map e = c • μ := hmap
    rw [h5, restrict_smul, lintegral_smul_measure]
    rfl
  rw [h2]
  calc (c : ℝ≥0∞) * ∫⁻ z in (fun z => z * v⁻¹) ⁻¹' K, Φ z ∂μ
      ≤ μ (E * V⁻¹) / μ E * ∫⁻ y in K * V, Φ y ∂μ := by
        gcongr
        exact fun z hz => Set.mem_mul.2 ⟨z * v⁻¹, hz, v, hv, by group⟩

end RightMul

/-! ## 2. `A.haar` on compacts against `A.space` -/

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}
variable (A : Atlas C n) (hA : A.Sound)
include hA

open RH.CuspBridge.WeilSpace in
/-- **`A.haar` on a compact set, against OpenAI's `A.space`.** -/
theorem space_bound (hn : 0 < n) {L : Set (MGL n (Adeles C))} (hL : IsCompact L) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ f : A.Space → ℂ, Measurable f →
      ∫⁻ y in L, ‖f (y : A.Space)‖ₑ ∂A.haar ≤ M * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
  haveI := hA.borel
  haveI := hA.haar
  haveI := hA.finite
  haveI := hA.quotientBorel
  haveI : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL C
  haveI : SecondCountableTopology (G1 A hA) := Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  haveI : LocallyCompactSpace (G1 A hA) := (isClosed_G1 A hA).isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI := countable_Γ1 A hA
  haveI := discrete_Γ1 A hA
  haveI hSI : SMulInvariantMeasure (MGL n (Adeles C)) A.Space A.space :=
    ⟨fun g _ hs => (hA.invariant g).measure_preimage hs.nullMeasurableSet⟩
  set μ₁ : Measure (G1 A hA) := Measure.haar with hμ₁
  -- the Lebesgue-times-Haar model of `A.haar`
  let m : G1 A hA × ℝ → MGL n (Adeles C) := fun p => (p.1 : MGL n (Adeles C)) * Z A hA p.2
  have hm : Continuous m :=
    (continuous_subtype_val.comp continuous_fst).mul ((continuous_Z A hA).comp continuous_snd)
  have hmm : Measurable m := hm.measurable
  have hshc : Continuous (sh A : MGL n (Adeles C) → ℝ) :=
    ((continuous_norm A hA).log fun g => (anorm_pos A hA g).ne').neg.div_const _
  let rr : MGL n (Adeles C) → G1 A hA := fun y => ⟨r A hA y, norm_r A hA hn y⟩
  have hrr : Continuous rr := (continuous_r A hA).subtype_mk _
  have hsh : ∀ p : G1 A hA × ℝ, sh A (m p) = -p.2 := by
    intro p
    have hd := (dim_pos (F := F) hn).ne'
    simp only [m, sh, anorm_mul A hA, show A.norm (p.1 : MGL n (Adeles C)) = 1 from p.1.2, one_mul,
      norm_Z A hA hn, Real.log_exp]
    field_simp
  have hrm : ∀ p : G1 A hA × ℝ, rr (m p) = p.1 := by
    intro p
    refine Subtype.ext ?_
    change m p * Z A hA (sh A (m p)) = p.1
    rw [hsh, mul_assoc, ← Z_add, add_neg_cancel, Z_zero, mul_one]
  have hmψ : ∀ y, m (rr y, -sh A y) = y := by
    intro y
    change r A hA y * Z A hA (-sh A y) = y
    rw [r, mul_assoc, ← Z_add, add_neg_cancel, Z_zero, mul_one]
  set ν : Measure (MGL n (Adeles C)) := (μ₁.prod volume).map m with hν
  have hinv : IsMulLeftInvariant ν := ⟨fun g => by
    rw [hν, Measure.map_map (measurable_const_mul g) hmm]
    have hT : ((fun x : MGL n (Adeles C) => g * x) ∘ m) =
        m ∘ Prod.map (fun h : G1 A hA => rr g * h) (fun s : ℝ => s - sh A g) := by
      funext p
      change g * ((p.1 : MGL n (Adeles C)) * Z A hA p.2) =
        (g * Z A hA (sh A g) * (p.1 : MGL n (Adeles C))) * Z A hA (p.2 - sh A g)
      rw [show p.2 - sh A g = -sh A g + p.2 by ring, Z_add]
      simp only [mul_assoc]
      rw [← mul_assoc (p.1 : MGL n (Adeles C)) (Z A hA (-sh A g)), ← Z_comm A hA (-sh A g),
        mul_assoc (Z A hA (-sh A g)), ← mul_assoc (Z A hA (sh A g)) (Z A hA (-sh A g)), ← Z_add,
        add_neg_cancel, Z_zero, one_mul]
    rw [hT, ← Measure.map_map hmm ((measurable_const_mul _).prodMap (measurable_sub_const _))]
    congr 1
    exact ((measurePreserving_mul_left μ₁ (rr g)).prod (measurePreserving_sub_right volume (sh A g))).map_eq⟩
  have hfin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hν, map_apply hmm hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono (t := (fun y => (rr y, -sh A y)) '' K) fun p hp => ⟨m p, hp, ?_⟩)
      ((hK.image (hrr.prodMk hshc.neg)).measure_lt_top)
    exact Prod.ext (hrm p) (by simp [hsh])⟩
  have hpos : IsOpenPosMeasure ν := hm.isOpenPosMeasure_map fun y => ⟨_, hmψ y⟩
  haveI : IsHaarMeasure ν := ⟨⟩
  have hAν : A.haar = haarScalarFactor A.haar ν • ν := isMulLeftInvariant_eq_smul _ _
  -- the compact pieces
  set K1 : Set (G1 A hA) := rr '' L with hK1def
  have hK1 : IsCompact K1 := hL.image hrr
  obtain ⟨T, hT⟩ := hL.exists_bound_of_continuousOn hshc.continuousOn
  -- Weil's unfolding on `G¹`
  set μt : Measure (G1 A hA ⧸ Γ1 A hA) := A.space.map (fFun A hA hn) with hμt
  haveI : SMulInvariantMeasure (G1 A hA) (G1 A hA ⧸ Γ1 A hA) μt := smulInvariant_map A hA hn A.space
  haveI : IsFiniteMeasure μt := by rw [hμt]; infer_instance
  have hU := RH.CuspBridge.Weil.unfold_eq_smul_haar (Γ1 A hA) μt
  set c₁ := haarScalarFactor (RH.CuspBridge.Weil.unfold (Γ1 A hA) μt) (Measure.haar : Measure (G1 A hA))
  have hc₁ : (c₁ : ℝ≥0∞) ≠ 0 := by
    intro h0
    have h0' : RH.CuspBridge.Weil.unfold (Γ1 A hA) μt = 0 := by
      rw [hU, ENNReal.coe_eq_zero.1 h0, zero_smul]
    have hle : μt univ ≤ RH.CuspBridge.Weil.unfold (Γ1 A hA) μt univ := by
      rw [RH.CuspBridge.Weil.unfold_apply _ _ MeasurableSet.univ, ← lintegral_one]
      refine lintegral_mono fun x => ?_
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [RH.CuspBridge.Weil.orbitQ_mk, RH.CuspBridge.Weil.orbitMeasure, sum_apply _ MeasurableSet.univ]
        refine le_trans ?_ (ENNReal.le_tsum (1 : Γ1 A hA))
        simp
    rw [h0', Measure.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, hμt,
      map_apply (measurable_fFun A hA hn) MeasurableSet.univ, preimage_univ] at hle
    exact hA.nonzero (measure_univ_eq_zero.1 hle)
  set N := ∑' γ : Γ1 A hA, (Subtype.val ⁻¹' (K1⁻¹ * K1) : Set (Γ1 A hA)).indicator (1 : Γ1 A hA → ℝ≥0∞) γ
  have hN : N ≠ ∞ := (RH.CuspBridge.Weil.tsum_indicator_lt_top (Γ1 A hA)
    (RH.CuspBridge.Weil.finite_inter_compact (Γ1 A hA) (hK1.inv.mul hK1))).ne
  set c := haarScalarFactor A.haar ν
  refine ⟨c * ENNReal.ofReal (2 * T) * ((c₁ : ℝ≥0∞)⁻¹ * N),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc₁) hN), fun f hf => ?_⟩
  set Φ : MGL n (Adeles C) → ℝ≥0∞ := fun y => ‖f (y : A.Space)‖ₑ with hΦ
  have hΦm : Measurable Φ := hf.enorm.comp (measurable_quotient_mk'' (s := QuotientGroup.leftRel A.center))
  set Φ₁ : G1 A hA → ℝ≥0∞ := fun h => Φ h with hΦ₁
  have hΦ₁m : Measurable Φ₁ := hΦm.comp measurable_subtype_coe
  -- step 1: from `A.haar` to `haar(G¹) ⊗ Lebesgue`
  have step1 : ∫⁻ y in L, Φ y ∂A.haar ≤ c * ((∫⁻ h in K1, Φ₁ h ∂μ₁) * ENNReal.ofReal (2 * T)) := by
    rw [hAν, restrict_smul, lintegral_smul_measure]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_indicator hL.measurableSet, hν, lintegral_map (hΦm.indicator hL.measurableSet) hmm]
    have hpt : ∀ p : G1 A hA × ℝ, L.indicator Φ (m p) ≤
        K1.indicator Φ₁ p.1 * (Icc (-T) T).indicator (1 : ℝ → ℝ≥0∞) p.2 := by
      intro p
      by_cases hp : m p ∈ L
      · have h1 : p.1 ∈ K1 := ⟨m p, hp, hrm p⟩
        have h2 : p.2 ∈ Icc (-T) T := by
          have := hT (m p) hp
          rw [Real.norm_eq_abs, hsh, abs_neg] at this
          exact abs_le.1 this
        rw [indicator_of_mem hp, indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one]
        refine le_of_eq ?_
        change ‖f (m p : A.Space)‖ₑ = ‖f ((p.1 : MGL n (Adeles C)) : A.Space)‖ₑ
        congr 2
        refine QuotientGroup.eq.2 ?_
        change ((p.1 : MGL n (Adeles C)) * Z A hA p.2)⁻¹ * p.1 ∈ A.center
        rw [mul_inv_rev, inv_mul_cancel_right, Z_neg]
        exact Z_mem_center A hA _
      · rw [indicator_of_notMem hp]; exact zero_le
    calc ∫⁻ p, L.indicator Φ (m p) ∂μ₁.prod volume
        ≤ ∫⁻ p : G1 A hA × ℝ, K1.indicator Φ₁ p.1 * (Icc (-T) T).indicator (1 : ℝ → ℝ≥0∞) p.2 ∂μ₁.prod volume :=
          lintegral_mono hpt
      _ = (∫⁻ h, K1.indicator Φ₁ h ∂μ₁) * ∫⁻ s, (Icc (-T) T).indicator (1 : ℝ → ℝ≥0∞) s ∂volume :=
          lintegral_prod_mul (hΦ₁m.indicator hK1.measurableSet).aemeasurable
            (measurable_one.indicator measurableSet_Icc).aemeasurable
      _ = (∫⁻ h in K1, Φ₁ h ∂μ₁) * ENNReal.ofReal (2 * T) := by
          rw [lintegral_indicator hK1.measurableSet, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          congr 2; ring
  -- step 2: Weil's unfolding
  have step2 : ∫⁻ h in K1, Φ₁ h ∂μ₁ ≤ (c₁ : ℝ≥0∞)⁻¹ * N * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
    have hunf : ∫⁻ h in K1, Φ₁ h ∂(RH.CuspBridge.Weil.unfold (Γ1 A hA) μt) = c₁ * ∫⁻ h in K1, Φ₁ h ∂μ₁ := by
      rw [hU, restrict_smul, lintegral_smul_measure]; rfl
    have hbound : ∫⁻ h in K1, Φ₁ h ∂(RH.CuspBridge.Weil.unfold (Γ1 A hA) μt) ≤ N * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
      rw [← lintegral_indicator hK1.measurableSet]
      refine (lintegral_bind_le _ _ _).trans ?_
      have hin : ∀ x : G1 A hA ⧸ Γ1 A hA, ∫⁻ h, K1.indicator Φ₁ h ∂(RH.CuspBridge.Weil.orbitQ (Γ1 A hA) x) ≤
          N * ‖f (eFun A hA x)‖ₑ := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H g =>
          rw [RH.CuspBridge.Weil.orbitQ_mk, RH.CuspBridge.Weil.orbitMeasure, lintegral_sum_measure]
          have hterm : ∀ γ : Γ1 A hA, ∫⁻ h, K1.indicator Φ₁ h ∂(dirac (g * γ)) =
              K1.indicator (1 : G1 A hA → ℝ≥0∞) (g * γ) * ‖f (eFun A hA (g : G1 A hA ⧸ Γ1 A hA))‖ₑ := by
            intro γ
            rw [lintegral_dirac' _ (hΦ₁m.indicator hK1.measurableSet)]
            have hΦγ : Φ₁ (g * γ) = ‖f (eFun A hA (g : G1 A hA ⧸ Γ1 A hA))‖ₑ := by
              change ‖f (((g * γ : G1 A hA) : MGL n (Adeles C)) : A.Space)‖ₑ =
                ‖f ((g : MGL n (Adeles C)) : A.Space)‖ₑ
              congr 2
              refine QuotientGroup.eq.2 ?_
              obtain ⟨δ, hδ⟩ : (((γ : G1 A hA)) : MGL n (Adeles C)) ∈ A.rational.range := γ.2
              change ((g : MGL n (Adeles C)) * ((γ : G1 A hA) : MGL n (Adeles C)))⁻¹ * g ∈ A.center
              rw [mul_inv_rev, inv_mul_cancel_right, ← hδ, ← map_inv]
              exact rational_mem_center A hA _
            by_cases hmem : g * γ ∈ K1
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, Pi.one_apply, one_mul, hΦγ]
            · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul]
          simp_rw [hterm]
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact RH.CuspBridge.Weil.count_le (Γ1 A hA) hK1 g
      calc ∫⁻ x, ∫⁻ h, K1.indicator Φ₁ h ∂(RH.CuspBridge.Weil.orbitQ (Γ1 A hA) x) ∂μt
          ≤ ∫⁻ x, N * ‖f (eFun A hA x)‖ₑ ∂μt := lintegral_mono hin
        _ = N * ∫⁻ x, ‖f (eFun A hA x)‖ₑ ∂μt := lintegral_const_mul _ (hf.enorm.comp (measurable_eFun A hA))
        _ = N * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
          congr 1
          rw [hμt]
          refine (lintegral_map (f := fun x => ‖f (eFun A hA x)‖ₑ) (hf.enorm.comp (measurable_eFun A hA))
            (measurable_fFun A hA hn)).trans ?_
          simp only [eFun_fFun]
    calc ∫⁻ h in K1, Φ₁ h ∂μ₁ = (c₁ : ℝ≥0∞)⁻¹ * (c₁ * ∫⁻ h in K1, Φ₁ h ∂μ₁) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc₁ ENNReal.coe_ne_top, one_mul]
      _ ≤ (c₁ : ℝ≥0∞)⁻¹ * (N * ∫⁻ x, ‖f x‖ₑ ∂A.space) := by rw [← hunf]; gcongr
      _ = _ := by ring
  calc ∫⁻ y in L, ‖f (y : A.Space)‖ₑ ∂A.haar = ∫⁻ y in L, Φ y ∂A.haar := rfl
    _ ≤ c * ((∫⁻ h in K1, Φ₁ h ∂μ₁) * ENNReal.ofReal (2 * T)) := step1
    _ ≤ c * (((c₁ : ℝ≥0∞)⁻¹ * N * ∫⁻ x, ‖f x‖ₑ ∂A.space) * ENNReal.ofReal (2 * T)) := by gcongr
    _ = _ := by ring

end RH.CuspBridge

#print axioms RH.CuspBridge.right_mul_bound
#print axioms RH.CuspBridge.space_bound
