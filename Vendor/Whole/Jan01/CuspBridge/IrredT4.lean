import Vendor.Whole.Jan01.CuspBridge.IrredTransport

/-!
# The cusp bridge, B4 irreducibility (T4): the transported representation is cuspidal with one central character

Tom, 2027-01-01: "we have it, build it, connect it" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For `π : CuspidalRep F`, `A : Atlas C π.n` with `A.Sound`, a Haar measure `μ` on `G¹ = normOneGL F π.n` with
`A.space ↦ quotientMeasure Γ₁ μ` (`exists_haar_map`) and the transport `tr` (`IrredTransport.lean`):
* `cusp_borel`: gln's `cusp` holds for **every** Borel measurable structure on the block (the structure is gln's, `subst`);
  `ct_alpoge`: so for Alpöge's `unipMeasure` and domain;
* `symm_mk`, `ff_symm_mk`: `alpogeEquiv⁻¹ (Γ₁ x) = [φ⁻¹(x⁻¹)]`, and the twisted descended vector there is `ψ x`;
  `tr_gen_ae`: `tr (gen ψ) = ψ` on `Γ₁\G¹`, a.e.;
* **`tr_mem_cuspidal`**: `tr v ∈ cuspidalL2 μ` for every `v ∈ space π A hA` (generators, then closure: `isClosed_cuspidalL2`);
* `scalar_of_central`: an element of `G¹` central in `G¹` is a scalar (it commutes with the transvections, which lie in
  `G¹`; then `Cusp.eq_scalar_of_forall`);
* **`tr_central`**: every `v ∈ space π A hA` has, for every central `w ∈ G¹`, `tr v (w y) = c · tr v (y)` for `μ`-a.e.
  `y`, with `c` the central character of `π` (`char_common`): the hypothesis `hcen` of `IrredCusp.exists_isCuspForm`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.Irred

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.AutomorphicForm
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.CuspBridge RH.CuspBridge.WeilSpace RH.CuspBridge.AlpogeSpace
open scoped NumberField.AdeleRing

variable {F : Type} [Field F] [NumberField F] {C : Completions F}

/-! ## 1. gln's `cusp` in Alpöge's measure -/

/-- gln's `cusp`, for every Borel measurable structure on the block. -/
theorem cusp_borel {n : ℕ} {φ : G F n → ℂ} (hφ : IsCuspForm φ) {i : ℕ} (hi : 0 < i) (hin : i < n)
    [m : MeasurableSpace (Blk n i → Ad F)] [hb : BorelSpace (Blk n i → Ad F)]
    (μ : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad F))
    (hD : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ)
    (g : G F n) : ∫ x in D, φ (uni x * g) ∂μ = 0 := by
  have e : m = instMeasurableSpaceForallBlkAd F n i := hb.measurable_eq
  subst e
  exact hφ.cusp i hi hin μ D hD g

/-- gln's `cusp` on Alpöge's domain with Alpöge's measure. -/
theorem ct_alpoge {n : ℕ} {φ : G F n → ℂ} (hφ : IsCuspForm φ) {i : ℕ} (hi : 0 < i) (hin : i < n) (g : G F n) :
    ∫ X in unipFundamentalDomain F n i, φ (unipGL X * g) ∂unipMeasure F n i = 0 := by
  have hD := isAddFundamentalDomain_unipFundamentalDomain (K := F) (n := n) (r := i)
  rw [← GPS.blkLattice_eq] at hD
  have h := cusp_borel (m := MeasurableSpace.pi) (hb := Pi.borelSpace) hφ hi hin (unipMeasure F n i) _ hD g
  simpa only [GPS.uni_eq_unipGL] using h

/-! ## 2. The transported vectors -/

section Vec

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)

lemma symm_mk (x : normOneGL F π.n) :
    (alpogeEquiv A hA π.pos).symm (mk (rationalGLOne F π.n) x) =
      (QuotientGroup.mk (((normOneEquiv A hA).symm x⁻¹ : G1 A hA) : MGL π.n (Adeles C)) : A.Space) := rfl

lemma ff_symm_mk {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) (x : normOneGL F π.n) :
    ff π A hA ψ hψ ((alpogeEquiv A hA π.pos).symm (mk (rationalGLOne F π.n) x)) = ψ (x : G F π.n) := by
  rw [symm_mk]
  change twist A (tw π A hA) ψ ((((normOneEquiv A hA).symm x⁻¹ : G1 A hA) : MGL π.n (Adeles C)))⁻¹ = _
  have hk : ((((normOneEquiv A hA).symm x⁻¹ : G1 A hA) : MGL π.n (Adeles C)))⁻¹ =
      (((normOneEquiv A hA).symm x : G1 A hA) : MGL π.n (Adeles C)) := by
    rw [← Subgroup.coe_inv, ← map_inv, inv_inv]
  rw [hk, twist, (mem_G1 A hA).1 ((normOneEquiv A hA).symm x).2, Complex.ofReal_one, Complex.one_cpow, one_mul,
    ← normOneEquiv_coe, MulEquiv.apply_symm_apply]

/-- A vector of `π` on `Γ₁\G¹`. -/
def psiQ {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) : RightCosetSpace (rationalGLOne F π.n) → ℂ :=
  Quotient.lift (s := MulAction.orbitRel (rationalGLOne F π.n) (normOneGL F π.n)) (fun x => ψ (x : G F π.n))
    fun a b hab => by
      obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 hab
      rw [← hγ]
      obtain ⟨γ', hγ'⟩ := Subgroup.mem_subgroupOf.1 γ.2
      change ψ (((γ : normOneGL F π.n) : G F π.n) * (b : G F π.n)) = ψ b
      rw [← hγ']
      exact (isCuspForm_of_mem π hψ).inv γ' _

lemma psiQ_mk {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) (x : normOneGL F π.n) :
    psiQ π hψ (mk (rationalGLOne F π.n) x) = ψ (x : G F π.n) := rfl

variable (μ : Measure (normOneGL F π.n)) [μ.IsHaarMeasure]
  (hμ : A.space.map (alpogeEquiv A hA π.pos) = quotientMeasure (rationalGLOne F π.n) μ)

lemma tr_gen_ae {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) :
    tr A hA π.pos μ hμ (gen π A hA ψ hψ) =ᵐ[quotientMeasure (rationalGLOne F π.n) μ] psiQ π hψ := by
  have hq := (mp_alpoge_symm A hA π.pos μ hμ).quasiMeasurePreserving
  filter_upwards [tr_apply A hA π.pos μ hμ (gen π A hA ψ hψ),
    hq.ae_eq_comp (MemLp.coeFn_toLp (memLp_ff (hA := hA) hψ))] with y h1 h2
  obtain ⟨x, rfl⟩ := mk_surjective (rationalGLOne F π.n) y
  rw [h1]
  have h2' : (gen π A hA ψ hψ) ((alpogeEquiv A hA π.pos).symm (mk (rationalGLOne F π.n) x)) =
      ff π A hA ψ hψ ((alpogeEquiv A hA π.pos).symm (mk (rationalGLOne F π.n) x)) := h2
  rw [h2', ff_symm_mk, psiQ_mk]

/-- **The transported vectors of `π` are cuspidal in Alpöge's sense.** -/
lemma tr_gen_mem {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) :
    tr A hA π.pos μ hμ (gen π A hA ψ hψ) ∈ cuspidalL2 μ := by
  intro r hr hrn
  filter_upwards [ae_ctFun_congr μ r (tr_gen_ae π A hA μ hμ hψ)] with y hy
  rw [constantTermL2, hy, Pi.zero_apply]
  change ∫ X in unipFundamentalDomain F π.n r, psiQ π hψ (mk _ (unipOne F π.n r X * y)) ∂unipMeasure F π.n r = 0
  simp_rw [psiQ_mk, Subgroup.coe_mul, coe_unipOne]
  exact ct_alpoge (isCuspForm_of_mem π hψ) hr hrn (y : G F π.n)

/-- **T4, cuspidality: the whole transported space is cuspidal.** -/
theorem tr_mem_cuspidal {v : Lp ℂ 2 A.space} (hv : v ∈ space π A hA) : tr A hA π.pos μ hμ v ∈ cuspidalL2 μ := by
  set T : Submodule ℂ (Lp ℂ 2 A.space) :=
    (cuspidalL2 μ).comap (tr A hA π.pos μ hμ).toLinearMap
  have hT : IsClosed (T : Set (Lp ℂ 2 A.space)) :=
    (isClosed_cuspidalL2 μ).preimage (tr A hA π.pos μ hμ).continuous
  have hspan : spanV π A hA ≤ T := by
    rw [spanV, Submodule.span_le]
    rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
    exact tr_gen_mem π A hA μ hμ hψ
  exact Submodule.topologicalClosure_minimal _ hspan hT hv

end Vec

/-! ## 3. Central elements of `G¹` are scalars -/

section Central

variable {n : ℕ}

/-- A transvection, as an element of `G¹`. -/
def transv (i j : Fin n) (h : i ≠ j) : normOneGL F n :=
  ⟨⟨Matrix.transvection i j 1, Matrix.transvection i j (-1),
    by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel, Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel, Matrix.transvection_zero]⟩, by
    rw [mem_normOneGL_iff_detModule]
    have hdet : AdelicGLn.det F n ⟨Matrix.transvection i j 1, Matrix.transvection i j (-1),
        by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel, Matrix.transvection_zero],
        by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel, Matrix.transvection_zero]⟩ = 1 :=
      Units.ext (by rw [AdelicGLn.coe_det]; exact Matrix.det_transvection_of_ne i j h 1)
    rw [detModule, MonoidHom.comp_apply, hdet, map_one]⟩

lemma entry_comm {w : normOneGL F n} (hw : ∀ y, w * y = y * w) {i j : Fin n} (h : i ≠ j) (a b : Fin n) :
    (if j = b then ((w : AdelicGLn.AdelicGL F n) : Matrix (Fin n) (Fin n) (Ad F)) a i else 0) =
      (if i = a then ((w : AdelicGLn.AdelicGL F n) : Matrix (Fin n) (Fin n) (Ad F)) j b else 0) := by
  have h1 := congrArg (fun y : normOneGL F n => ((y : AdelicGLn.AdelicGL F n) : Matrix (Fin n) (Fin n) (Ad F)) a b)
    (hw (transv i j h))
  simp only [Subgroup.coe_mul, Units.val_mul, transv] at h1
  rw [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply,
    Matrix.add_apply, add_right_inj, Matrix.mul_apply, Matrix.mul_apply] at h1
  simp only [Matrix.single_apply] at h1
  simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h1

/-- **An element of `G¹` central in `G¹` is a scalar.** -/
theorem scalar_of_central (hn : 0 < n) {w : normOneGL F n} (hw : ∀ y, w * y = y * w) :
    ∃ u : (Ad F)ˣ, (w : AdelicGLn.AdelicGL F n) = Matrix.GeneralLinearGroup.scalar (Fin n) u := by
  refine eq_scalar_of_forall _ ⟨0, hn⟩ fun a b => ?_
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases ha : a = ⟨0, hn⟩
    · rw [ha]
    · have := entry_comm hw ha a ⟨0, hn⟩
      simpa using this
  · rw [if_neg hab]
    have := entry_comm hw (Ne.symm hab) a a
    simpa [hab, Ne.symm hab] using this

end Central

/-! ## 4. The central character of the transported space -/

section Cen

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)
  (μ : Measure (normOneGL F π.n)) [μ.IsHaarMeasure]
  (hμ : A.space.map (alpogeEquiv A hA π.pos) = quotientMeasure (rationalGLOne F π.n) μ)

lemma psiQ_rightMul {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) {w : normOneGL F π.n} (hw : ∀ y, w * y = y * w)
    {u : (Ad F)ˣ} (hu : (w : AdelicGLn.AdelicGL F π.n) = Matrix.GeneralLinearGroup.scalar (Fin π.n) u) {c : ℂ}
    (hc : ∀ g, ψ (blockScalarDiagonal π.n u * g) = c * ψ g) (y : RightCosetSpace (rationalGLOne F π.n)) :
    psiQ π hψ (rightMul _ w y) = c * psiQ π hψ y := by
  obtain ⟨x, rfl⟩ := mk_surjective (rationalGLOne F π.n) y
  rw [rightMul_mk, psiQ_mk, psiQ_mk, ← hw x, Subgroup.coe_mul, hu, scalar_eq_bsd, hc]

/-- The condition `ρ(w) tr v = c tr v`, on generators. -/
lemma rr_tr_gen {ψ : G F π.n → ℂ} (hψ : ψ ∈ π.vectors) {w : normOneGL F π.n} (hw : ∀ y, w * y = y * w)
    {u : (Ad F)ˣ} (hu : (w : AdelicGLn.AdelicGL F π.n) = Matrix.GeneralLinearGroup.scalar (Fin π.n) u) {c : ℂ}
    (hc : ∀ g, ψ (blockScalarDiagonal π.n u * g) = c * ψ g) :
    rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ (gen π A hA ψ hψ)) =
      c • tr A hA π.pos μ hμ (gen π A hA ψ hψ) := by
  haveI := isFiniteMeasure_quotientMeasure (K := F) (n := π.n) μ
  refine Lp.ext ?_
  have hr := (measurePreserving_rightMul (Γ := rationalGLOne F π.n) μ w).quasiMeasurePreserving
  filter_upwards [coeFn_rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ (gen π A hA ψ hψ)),
    hr.ae_eq_comp (tr_gen_ae π A hA μ hμ hψ), Lp.coeFn_smul c (tr A hA π.pos μ hμ (gen π A hA ψ hψ)),
    tr_gen_ae π A hA μ hμ hψ] with y h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4, smul_eq_mul]
  have h2' : (tr A hA π.pos μ hμ (gen π A hA ψ hψ)) (rightMul _ w y) = psiQ π hψ (rightMul _ w y) := h2
  rw [h2', psiQ_rightMul π hψ hw hu hc]

/-- **T4, the central character**: for every central `w ∈ G¹` there is `c` with `tr v (w y) = c · tr v (y)` for
`μ`-a.e. `y`, for every `v ∈ space π A hA`. -/
theorem tr_central {v : Lp ℂ 2 A.space} (hv : v ∈ space π A hA) (w : normOneGL F π.n) (hw : ∀ y, w * y = y * w) :
    ∃ c : ℂ, ∀ᵐ y ∂μ, (tr A hA π.pos μ hμ v) (mk (rationalGLOne F π.n) (w * y)) =
      c * (tr A hA π.pos μ hμ v) (mk (rationalGLOne F π.n) y) := by
  haveI := isFiniteMeasure_quotientMeasure (K := F) (n := π.n) μ
  obtain ⟨u, hu⟩ := scalar_of_central π.pos hw
  obtain ⟨φ₀, hφ₀⟩ := π.nonempty
  obtain ⟨c, hc⟩ := (isCuspForm_of_mem π hφ₀).cen u
  refine ⟨c, ?_⟩
  set L : Lp ℂ 2 A.space →L[ℂ] Lp ℂ 2 (quotientMeasure (rationalGLOne F π.n) μ) :=
    (rightRegularRep (rationalGLOne F π.n) μ w : _ →L[ℂ] _).comp (tr A hA π.pos μ hμ).toContinuousLinearMap -
      c • (tr A hA π.pos μ hμ).toContinuousLinearMap
  have hker : v ∈ LinearMap.ker L.toLinearMap := by
    have hcl : IsClosed ((LinearMap.ker L.toLinearMap : Submodule ℂ _) : Set (Lp ℂ 2 A.space)) :=
      L.isClosed_ker
    have hspan : spanV π A hA ≤ LinearMap.ker L.toLinearMap := by
      rw [spanV, Submodule.span_le]
      rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
      change L (gen π A hA ψ hψ) = 0
      simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      rw [sub_eq_zero]
      exact rr_tr_gen π A hA μ hμ hψ hw hu (char_common π hφ₀ hψ hc)
    exact Submodule.topologicalClosure_minimal _ hspan hcl hv
  have heq : rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ v) = c • tr A hA π.pos μ hμ v := by
    have h0 : L v = 0 := LinearMap.mem_ker.1 hker
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply] at h0
    exact sub_eq_zero.1 h0
  have hae : (fun x => (tr A hA π.pos μ hμ v) (rightMul _ w x)) =ᵐ[quotientMeasure (rationalGLOne F π.n) μ]
      fun x => c * (tr A hA π.pos μ hμ v) x := by
    filter_upwards [coeFn_rightRegularRep (rationalGLOne F π.n) μ w (tr A hA π.pos μ hμ v),
      Lp.coeFn_smul c (tr A hA π.pos μ hμ v)] with x h1 h2
    rw [← h1, heq, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [(quasiMeasurePreserving_mk (rationalGLOne F π.n) μ).ae_eq_comp hae] with y hy
  simp only [Function.comp_apply, rightMul_mk] at hy
  rw [hw y]
  exact hy

end Cen

end RH.CuspBridge.Irred

end

#print axioms RH.CuspBridge.Irred.cusp_borel
#print axioms RH.CuspBridge.Irred.ct_alpoge
#print axioms RH.CuspBridge.Irred.tr_mem_cuspidal
#print axioms RH.CuspBridge.Irred.scalar_of_central
#print axioms RH.CuspBridge.Irred.tr_central
