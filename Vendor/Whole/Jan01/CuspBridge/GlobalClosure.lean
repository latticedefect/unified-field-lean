import Vendor.Whole.Jan01.CuspBridge.GlobalHaar

/-!
# The cusp bridge, part B4 (closure, last piece): every vector of `globalRep` is cuspidal; `A.Cusp` from irreducibility

Tom, 2027-01-01: "keep going" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For every number field `F`, `C : Completions F`, gln `π : CuspidalRep F` and `A : Atlas C π.n` with `A.Sound`, with no
hypothesis:
* `period_bound`: for compact `K` and every measurable `f : A.Space → ℂ`,
  `∫⁻ y in K, ∫⁻ u, ‖f (A.project (u * y⁻¹))‖ ∂A.period ∂A.haar ≤ M · ∫⁻ ‖f‖ ∂A.space`
  (`period_lintegral`, Tonelli, `right_mul_bound` on the compact image of the fundamental domain, `space_bound`).
* `cuspidal_of_mem_space`: **every vector of the closure `space π A hA` is `A.Cuspidal`.** `Atlas.Cuspidal` is a statement
  for `A.haar`-almost every `g`; with `y = g⁻¹` (`Measure.quasiMeasurePreserving_inv`), on every compact `K` the period
  integral of `w` differs from that of a vector `w'` of the span (which vanishes, `cuspidal_span`) by at most
  `M · ∫⁻ ‖w − w'‖ ≤ M · A.space(univ)^{1/2} · ‖w − w'‖₂`, which is as small as we like.
* `cusp_of_irred'`: **`A.Cusp (globalRep π A hA)` from irreducibility alone.**
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory Measure
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped ENNReal NNReal Pointwise

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}
section Bound

variable (A : Atlas C n) (hA : A.Sound)
include hA

lemma project_mul_inv (u y : MGL n (Adeles C)) : A.project (u * y⁻¹) = ((y * u⁻¹ : MGL n (Adeles C)) : A.Space) := by
  rw [Atlas.project, mul_inv_rev, inv_inv]

/-- **The period integrals on a compact set, against `A.space`.** -/
theorem period_bound (hn : 0 < n) (l r : ℕ) (h : l + r = n) {K : Set (MGL n (Adeles C))} (hK : IsCompact K) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ f : A.Space → ℂ, Measurable f →
      ∫⁻ y in K, ∫⁻ u, ‖f (A.project (u.val * y⁻¹))‖ₑ ∂A.period l r h ∂A.haar ≤ M * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
  haveI := hA.borel
  haveI := hA.haar
  haveI := hA.quotientBorel
  haveI := hA.prob l r h
  haveI : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL C
  letI := instMeasurableSpaceForallBlkAd F n l
  haveI := borelSpace_blk F n l
  -- a compact set containing the fundamental domain
  set Dc : Set (Blk n l → Ad F) := Set.univ.pi fun _ : Blk n l =>
      (closure (GroundTheory.Global.fundamentalSetInfinite F) ×ˢ
        (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) : Set (Ad F))
  have hDc : IsCompact Dc :=
    isCompact_univ_pi fun _ => (GroundTheory.Global.isCompact_closure_fundamentalSetInfinite F).prod
      (GroundTheory.Global.isCompact_integralFiniteAdeles F)
  have hDDc : blkDom F n l ⊆ Dc := fun X hX p _ =>
    ⟨subset_closure (hX p (Set.mem_univ p)).1, (hX p (Set.mem_univ p)).2⟩
  have hU := continuous_uniU A hA l r h
  set V : Set (MGL n (Adeles C)) := (fun X => ((uniU A hA l r h X).val)⁻¹) '' Dc
  have hV : IsCompact V := hDc.image (continuous_MGL_inv.comp (continuous_subtype_val.comp hU))
  obtain ⟨M₁, hM₁, hR⟩ := right_mul_bound A.haar hV
  obtain ⟨M₂, hM₂, hS⟩ := space_bound A hA hn (hK.mul hV)
  refine ⟨M₁ * M₂, ENNReal.mul_ne_top hM₁ hM₂, fun f hf => ?_⟩
  set μ := blkHaar F n l
  set D := blkDom F n l
  have hD0 : μ D ≠ 0 := blkHaar_dom_ne_zero F n l
  have hDt : μ D ≠ ∞ := (blkHaar_dom_lt_top F n l).ne
  set Φ : MGL n (Adeles C) → ℝ≥0∞ := fun y => ‖f (y : A.Space)‖ₑ
  have hΦm : Measurable Φ := hf.enorm.comp (measurable_quotient_mk'' (s := QuotientGroup.leftRel A.center))
  have hproj : Continuous (A.project) := QuotientGroup.continuous_mk.comp continuous_MGL_inv
  -- the inner integral, through the fundamental domain
  have hin : ∀ y : MGL n (Adeles C), ∫⁻ u, ‖f (A.project (u.val * y⁻¹))‖ₑ ∂A.period l r h =
      (μ D)⁻¹ * ∫⁻ X in D, Φ (y * ((uniU A hA l r h X).val)⁻¹) ∂μ := by
    intro y
    have hq : Measurable fun u : A.unip l r h => ‖f (A.project (u.val * y⁻¹))‖ₑ :=
      hf.enorm.comp (hproj.comp (continuous_subtype_val.mul continuous_const)).measurable
    have hinv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ u : A.unip l r h,
        ‖f (A.project ((x * u).val * y⁻¹))‖ₑ = ‖f (A.project (u.val * y⁻¹))‖ₑ := by
      rintro x ⟨γ, hγ⟩ u
      congr 2
      rw [project_mul_inv A hA, project_mul_inv A hA]
      refine QuotientGroup.eq.2 ?_
      change (y * (x.val * u.val)⁻¹)⁻¹ * (y * u.val⁻¹) ∈ A.center
      have e : (y * (x.val * u.val)⁻¹)⁻¹ * (y * u.val⁻¹) = x.val := by group
      rw [e, ← hγ]
      exact RH.CuspBridge.WeilSpace.rational_mem_center A hA γ
    have e := period_lintegral A hA l r h _ hq hinv
    have e2 : ∫⁻ X in D, ‖f (A.project ((uniU A hA l r h X).val * y⁻¹))‖ₑ ∂μ =
        ∫⁻ X in D, Φ (y * ((uniU A hA l r h X).val)⁻¹) ∂μ := by
      congr 1
    rw [← e2, ← e, ← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hD0)]
  have hjoint : Measurable (Function.uncurry fun (y : MGL n (Adeles C)) (X : Blk n l → Ad F) =>
      Φ (y * ((uniU A hA l r h X).val)⁻¹)) :=
    hΦm.comp (continuous_fst.mul (continuous_MGL_inv.comp (continuous_subtype_val.comp
      (hU.comp continuous_snd)))).measurable
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hbd : ∀ X ∈ D, ∫⁻ y in K, Φ (y * ((uniU A hA l r h X).val)⁻¹) ∂A.haar ≤
      M₁ * M₂ * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
    intro X hX
    calc ∫⁻ y in K, Φ (y * ((uniU A hA l r h X).val)⁻¹) ∂A.haar
        ≤ M₁ * ∫⁻ y in K * V, Φ y ∂A.haar := hR _ ⟨X, hDDc hX, rfl⟩ Φ K
      _ ≤ M₁ * (M₂ * ∫⁻ x, ‖f x‖ₑ ∂A.space) := by gcongr; exact hS f hf
      _ = _ := by ring
  calc (μ D)⁻¹ * ∫⁻ X in D, ∫⁻ y in K, Φ (y * ((uniU A hA l r h X).val)⁻¹) ∂A.haar ∂μ
      ≤ (μ D)⁻¹ * ∫⁻ X in D, M₁ * M₂ * ∫⁻ x, ‖f x‖ₑ ∂A.space ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_blkDom F n l) hbd)
    _ = M₁ * M₂ * ∫⁻ x, ‖f x‖ₑ ∂A.space := by
        rw [setLIntegral_const, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hD0 hDt, mul_one]

end Bound

/-- **Every vector of the closure is `A.Cuspidal`.** -/
theorem cuspidal_of_mem_space (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound) {w : Lp ℂ 2 A.space}
    (hw : w ∈ space π A hA) : A.Cuspidal w := by
  haveI := hA.borel
  haveI := hA.haar
  haveI := hA.finite
  haveI := hA.quotientBorel
  haveI : SecondCountableTopology (MGL π.n (Adeles C)) := secondCountable_MGL C
  obtain ⟨f, hfm, hfe⟩ := exists_measurable_rep π A hA w
  refine (cuspidal_iff π A hA w hfm hfe).1 ?_
  intro l r h hl hr
  haveI := hA.prob l r h
  have hproj : Continuous (A.project) := QuotientGroup.continuous_mk.comp continuous_MGL_inv
  have hqi := quasiMeasurePreserving_inv A.haar
  set J : MGL π.n (Adeles C) → ℂ := fun y => ∫ u, f (A.project (u.val * y⁻¹)) ∂A.period l r h with hJdef
  suffices hJ : ∀ᵐ y ∂A.haar, J y = 0 by
    filter_upwards [hqi.ae hJ] with g hg
    simpa [J] using hg
  have hc : A.space univ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hK : ∀ K : Set (MGL π.n (Adeles C)), IsCompact K → ∀ᵐ y ∂(A.haar.restrict K), J y = 0 := by
    intro K hKc
    obtain ⟨M, hM, hbound⟩ := period_bound A hA π.pos l r h hKc
    have hJm : Measurable fun y => ‖J y‖ₑ := by
      have hF : StronglyMeasurable (Function.uncurry fun (y : MGL π.n (Adeles C)) (u : A.unip l r h) =>
          f (A.project (u.val * y⁻¹))) :=
        (hfm.comp (hproj.comp ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_MGL_inv.comp continuous_fst))).measurable).stronglyMeasurable
      exact hF.integral_prod_right.measurable.enorm
    -- the comparison with a vector of the span
    have hle : ∀ w' ∈ spanV π A hA, ∫⁻ y in K, ‖J y‖ₑ ∂A.haar ≤
        M * (ENNReal.ofReal ‖w - w'‖ * A.space univ ^ (1 / 2 : ℝ)) := by
      intro w' hw'
      obtain ⟨f', hf'm, hf'e⟩ := exists_measurable_rep π A hA w'
      have c' := (cuspidal_iff π A hA w' hf'm hf'e).2 (cuspidal_span π A hA hw')
      have i1 := (hA.regular w f hfm hfe).2 l r h
      have i2 := (hA.regular w' f' hf'm hf'e).2 l r h
      have hpt : ∀ᵐ y ∂A.haar.restrict K,
          ‖J y‖ₑ ≤ ∫⁻ u, ‖(f - f') (A.project (u.val * y⁻¹))‖ₑ ∂A.period l r h := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hqi.ae (c' l r h hl hr), hqi.ae i1, hqi.ae i2] with y hy0 hy1 hy2
        have e : J y = ∫ u, (f - f') (A.project (u.val * y⁻¹)) ∂A.period l r h := by
          rw [hJdef]
          simp only [Pi.sub_apply]
          rw [integral_sub hy1 hy2, hy0, sub_zero]
        rw [e]
        exact enorm_integral_le_lintegral_enorm _
      have hL1 : ∫⁻ x, ‖(f - f') x‖ₑ ∂A.space ≤ ENNReal.ofReal ‖w - w'‖ * A.space univ ^ (1 / 2 : ℝ) := by
        rw [← eLpNorm_one_eq_lintegral_enorm]
        have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := A.space)
          (by norm_num) (hfm.sub hf'm).aestronglyMeasurable
        have he : eLpNorm (f - f') 2 A.space = ENNReal.ofReal ‖w - w'‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub w w', hfe, hf'e] with x h1 h2 h3
          rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
        rw [he] at h12
        convert h12 using 3
        norm_num
      calc ∫⁻ y in K, ‖J y‖ₑ ∂A.haar
          ≤ ∫⁻ y in K, ∫⁻ u, ‖(f - f') (A.project (u.val * y⁻¹))‖ₑ ∂A.period l r h ∂A.haar :=
            lintegral_mono_ae hpt
        _ ≤ M * ∫⁻ x, ‖(f - f') x‖ₑ ∂A.space := hbound _ (hfm.sub hf'm)
        _ ≤ _ := by gcongr
    have hcl : w ∈ closure (spanV π A hA : Set (Lp ℂ 2 A.space)) := by
      rwa [← Submodule.topologicalClosure_coe]
    have hzero : ∫⁻ y in K, ‖J y‖ₑ ∂A.haar = 0 := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hc)) (Or.inr hM)
      simp only [zero_mul, mul_zero] at h3
      refine le_antisymm (ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun ε hε => ?_)) zero_le
      obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
      refine (hle w' hw').trans ?_
      rw [dist_eq_norm] at hd
      gcongr
    have := (lintegral_eq_zero_iff hJm).1 hzero
    filter_upwards [this] with y hy
    simpa using hy
  have hU : ∀ᵐ y ∂(A.haar.restrict (⋃ k, compactCovering (MGL π.n (Adeles C)) k)), J y = 0 :=
    (ae_restrict_iUnion_iff _ _).2 fun k => hK _ (isCompact_compactCovering _ k)
  rwa [iUnion_compactCovering, Measure.restrict_univ] at hU

/-- **B4, assembled: `globalRep π A hA` is OpenAI's `Atlas.Cusp`, given its irreducibility.** -/
theorem cusp_of_irred' (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound) (hirr : (globalRep π A hA).Irred) :
    A.Cusp (globalRep π A hA) :=
  cusp_of_irred π A hA hirr fun v => cuspidal_of_mem_space π A hA (show space π A hA from v).2

end RH.CuspBridge

#print axioms RH.CuspBridge.period_bound
#print axioms RH.CuspBridge.cuspidal_of_mem_space
#print axioms RH.CuspBridge.cusp_of_irred'
