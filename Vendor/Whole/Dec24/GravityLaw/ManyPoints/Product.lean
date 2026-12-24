import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff

/-!
# The state space of `N` points of space

Each point of space carries a point of Hartnoll–Yang's table. `HN N` is `L²` of the `N`-fold product of the open tile with
the product of the hyperbolic areas.

* `prodVec f`: the product `f₀(z₀) ⋯ f_{N−1}(z_{N−1})`; `inner_prodVec`: `⟪⊗f, ⊗g⟫ = ∏ ⟪f_i, g_i⟫`.
* `slot_induction`: a property that is closed and linear in each factor holds for all products once it holds on bases.
* `eq_zero_of_orthogonal`: only `0` is orthogonal to every product.
* `prodBasis b`: the products of Hilbert bases of the one-point space are a Hilbert basis of `HN N`.
* `tensorU U`: the tensor product of unitary operators; `tensorU_prodVec`, `tensorU_unique`.

On the proof path: the uncoupled quantum theory of `N` points of space, on which the lattice coupling acts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ## 1. The space -/

/-- The hyperbolic area on the open tile. -/
abbrev muT : Measure ℍ := (volume : Measure ℍ).restrict tile

theorem volume_tile_lt_top : (volume : Measure ℍ) tile < ⊤ := by
  have h := lintegral_tile (G := fun _ => 1) measurable_const
  rw [setLIntegral_one] at h
  rw [h]
  have hsub : table ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ) := by
    rintro ⟨x, y⟩ hp
    have h1 := table_height hp
    have h2 : 0 < y := hp.2.2.1
    refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
    simp only at h1
    show 1 / 2 < y
    nlinarith
  refine (lintegral_mono_set hsub).trans_lt ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ]
  refine ENNReal.mul_lt_top ?_ (by simp)
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1 / 2) (by norm_num)
  have h3 := hi.2
  rw [hasFiniteIntegral_iff_norm] at h3
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal ?_) h3
  have hy0 : (0 : ℝ) < y := lt_trans (by norm_num) hy
  rw [Real.rpow_neg hy0.le, Real.norm_of_nonneg (by positivity)]
  norm_num

instance : IsFiniteMeasure muT := ⟨by rw [Measure.restrict_apply_univ]; exact volume_tile_lt_top⟩

/-- The product of the hyperbolic areas on `N` copies of the open tile. -/
abbrev muN (N : ℕ) : Measure (Fin N → ℍ) := Measure.pi fun _ => muT

/-- **The state space of `N` points of space**: the square-integrable functions on `N` copies of the table. -/
abbrev HN (N : ℕ) : Type := Lp ℂ 2 (muN N)

variable {N : ℕ}

theorem ae_mem_tile (N : ℕ) : ∀ᵐ z ∂muN N, ∀ i, z i ∈ tile := by
  refine ae_all_iff.2 fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) i).ae (ae_restrict_mem measurableSet_tile)

/-! ## 2. Products -/

theorem memLp_prod {f : Fin N → ℍ → ℂ} (hf : ∀ i, MemLp (f i) 2 muT) :
    MemLp (fun z : Fin N → ℍ => ∏ i, f i (z i)) 2 (muN N) := by
  have hm : AEStronglyMeasurable (fun z : Fin N → ℍ => ∏ i, f i (z i)) (muN N) := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun i _ => ?_
    exact (hf i).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) i)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h := Integrable.fintype_prod (μ := fun _ : Fin N => muT) (f := fun i z => ‖f i z‖ ^ 2)
    fun i => (memLp_two_iff_integrable_sq_norm (hf i).1).1 (hf i)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [norm_prod, Finset.prod_pow]

/-- The product `f₀(z₀) ⋯ f_{N−1}(z_{N−1})` of `N` one-point states. -/
def prodVec (f : Fin N → H) : HN N := (memLp_prod fun i => Lp.memLp (f i)).toLp _

theorem prodVec_ae (f : Fin N → H) : (prodVec f : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∏ i, (f i : ℍ → ℂ) (z i) :=
  MemLp.coeFn_toLp _

/-- The product in terms of representatives of the factors. -/
theorem prodVec_ae_of (f : Fin N → H) {F : Fin N → ℍ → ℂ} (h : ∀ i, (f i : ℍ → ℂ) =ᵐ[muT] F i) :
    (prodVec f : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∏ i, F i (z i) := by
  have h1 : ∀ᵐ z ∂muN N, ∀ i, (f i : ℍ → ℂ) (z i) = F i (z i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) i).ae (h i)
  filter_upwards [prodVec_ae f, h1] with z a b
  rw [a]
  exact Finset.prod_congr rfl fun i _ => b i

/-- **The inner product of two products is the product of the inner products.** -/
theorem inner_prodVec (f g : Fin N → H) : ⟪prodVec f, prodVec g⟫_ℂ = ∏ i, ⟪f i, g i⟫_ℂ := by
  rw [L2.inner_def]
  simp only [L2.inner_def]
  rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin N => muT) (𝕜 := ℂ)
    (f := fun i (x : ℍ) => ⟪(f i : ℍ → ℂ) x, (g i : ℍ → ℂ) x⟫_ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [prodVec_ae f, prodVec_ae g] with z a b
  rw [a, b]
  simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]

theorem norm_prodVec (f : Fin N → H) : ‖prodVec f‖ = ∏ i, ‖f i‖ := by
  have h : ((‖prodVec f‖ ^ 2 : ℝ) : ℂ) = (((∏ i, ‖f i‖) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (prodVec f)
    have h2 : ∀ i, ⟪f i, f i⟫_ℂ = (‖f i‖ : ℂ) ^ 2 := fun i => inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f i)
    rw [inner_prodVec] at h1
    simp only [h2] at h1
    rw [Finset.prod_pow] at h1
    exact h1.symm
  have h' : ‖prodVec f‖ ^ 2 = (∏ i, ‖f i‖) ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 h'

/-- The product as a bounded linear function of its factor at the point `a`. -/
def slot (f : Fin N → H) (a : Fin N) : H →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun g => prodVec (Function.update f a g)
      map_add' := fun g h => by
        refine Lp.ext ?_
        have e : ∀ᵐ z ∂muN N, ((g + h : H) : ℍ → ℂ) (z a) = (g : ℍ → ℂ) (z a) + (h : ℍ → ℂ) (z a) :=
          (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) a).ae (Lp.coeFn_add g h)
        filter_upwards [prodVec_ae (Function.update f a (g + h)), prodVec_ae (Function.update f a g),
          prodVec_ae (Function.update f a h),
          Lp.coeFn_add (prodVec (Function.update f a g)) (prodVec (Function.update f a h)), e] with z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i => (Function.update f a g i : ℍ → ℂ) (z i)) (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i => (Function.update f a h i : ℍ → ℂ) (z i)) (Finset.mem_univ a)]
        simp only [Function.update_self]
        rw [h5]
        have k : ∀ x : H, ∏ i ∈ Finset.univ.erase a, (Function.update f a x i : ℍ → ℂ) (z i) =
            ∏ i ∈ Finset.univ.erase a, (f i : ℍ → ℂ) (z i) := fun x =>
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [k, k, k, add_mul]
      map_smul' := fun c g => by
        refine Lp.ext ?_
        have e : ∀ᵐ z ∂muN N, ((c • g : H) : ℍ → ℂ) (z a) = c * (g : ℍ → ℂ) (z a) :=
          (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) a).ae (Lp.coeFn_smul c g)
        filter_upwards [prodVec_ae (Function.update f a (c • g)), prodVec_ae (Function.update f a g),
          Lp.coeFn_smul c (prodVec (Function.update f a g)), e] with z h1 h2 h4 h5
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i => (Function.update f a g i : ℍ → ℂ) (z i)) (Finset.mem_univ a)]
        simp only [Function.update_self]
        rw [h5]
        have k : ∀ x : H, ∏ i ∈ Finset.univ.erase a, (Function.update f a x i : ℍ → ℂ) (z i) =
            ∏ i ∈ Finset.univ.erase a, (f i : ℍ → ℂ) (z i) := fun x =>
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [k, k, smul_eq_mul, mul_assoc] }
    (∏ i ∈ Finset.univ.erase a, ‖f i‖) fun g => by
      show ‖prodVec (Function.update f a g)‖ ≤ _
      rw [norm_prodVec, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, mul_comm]
      refine le_of_eq (congrArg (· * ‖g‖) (Finset.prod_congr rfl fun i hi => ?_))
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem slot_apply (f : Fin N → H) (a : Fin N) (g : H) : slot f a g = prodVec (Function.update f a g) := rfl

/-- **Induction over the factors.** A property of `N`-tuples of states that is a closed linear condition on each factor
holds for all tuples if it holds for tuples of basis vectors. -/
theorem slot_induction {κ : Type*} (b : Fin N → HilbertBasis κ ℂ H) (P : (Fin N → H) → Prop)
    (hS : ∀ f a, ∃ S : Submodule ℂ H, IsClosed (S : Set H) ∧ ∀ g, g ∈ S ↔ P (Function.update f a g))
    (h0 : ∀ J : Fin N → κ, P fun i => b i (J i)) (f : Fin N → H) : P f := by
  have key : ∀ (s : Finset (Fin N)) (f : Fin N → H), (∀ i, i ∉ s → ∃ k, f i = b i k) → P f := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      choose J hJ using fun i => hf i (Finset.notMem_empty i)
      rw [show f = fun i => b i (J i) from funext hJ]
      exact h0 J
    | insert a s ha ih =>
      intro f hf
      obtain ⟨S, hc, hmem⟩ := hS f a
      have h1 : Submodule.span ℂ (range (b a)) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine (hmem _).2 (ih _ fun i hi => ?_)
        by_cases hia : i = a
        · subst hia; exact ⟨k, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hia]
          exact hf i (by simp [hia, hi])
      have h2 : (Submodule.span ℂ (range (b a))).topologicalClosure ≤ S :=
        Submodule.topologicalClosure_minimal _ h1 hc
      rw [(b a).dense_span] at h2
      have h3 := (hmem (f a)).1 (h2 trivial)
      rwa [Function.update_eq_self] at h3
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

/-! ## 3. Products are total -/

/-- **Only `0` is orthogonal to every product.** -/
theorem eq_zero_of_orthogonal (F : HN N) (h : ∀ f : Fin N → H, ⟪prodVec f, F⟫_ℂ = 0) : F = 0 := by
  have hint : Integrable (F : (Fin N → ℍ) → ℂ) (muN N) := (Lp.memLp F).integrable (by norm_num)
  have hbox : ∀ A : Fin N → Set ℍ, (∀ i, MeasurableSet (A i)) → ∫ z in Set.pi univ A, F z ∂muN N = 0 := by
    intro A hA
    have h1 := h fun i => indicatorConstLp 2 (hA i) (measure_ne_top _ _) (1 : ℂ)
    rw [L2.inner_def] at h1
    rw [← integral_indicator (MeasurableSet.univ_pi hA), ← h1]
    refine integral_congr_ae ?_
    filter_upwards [prodVec_ae_of _ fun i => indicatorConstLp_coeFn (p := 2) (hs := hA i)
      (hμs := measure_ne_top muT _) (c := (1 : ℂ))] with z hz
    rw [hz, RCLike.inner_apply]
    by_cases hm : z ∈ Set.pi univ A
    · rw [indicator_of_mem hm]
      have : ∀ i, (A i).indicator (fun _ => (1 : ℂ)) (z i) = 1 := fun i => indicator_of_mem (hm i trivial) _
      simp only [this]
      simp
    · rw [indicator_of_notMem hm]
      obtain ⟨i, hi⟩ : ∃ i, z i ∉ A i := by simpa [Set.mem_pi] using hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
      simp
  have hall : ∀ s : Set (Fin N → ℍ), MeasurableSet s → ∫ z in s, F z ∂muN N = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (C := fun s _ => ∫ z in s, F z ∂muN N = 0)
      generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨A, hA, rfl⟩
      exact hbox A fun i => hA i trivial
    · intro t ht h1
      have h2 := integral_add_compl ht hint
      have h3 := hbox (fun _ => univ) fun _ => MeasurableSet.univ
      rw [Set.pi_univ, setIntegral_univ] at h3
      rw [h1, h3, zero_add] at h2
      exact h2
    · intro f hd hf h1
      rw [integral_iUnion hf hd hint.integrableOn]
      simp [h1]
  refine Lp.ext ?_
  have h2 := ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hint.integrableOn)
    fun s hs _ => hall s hs
  exact h2.trans (Lp.coeFn_zero ℂ 2 _).symm

/-! ## 4. The product basis -/

section basis

variable {κ : Type*} (b : Fin N → HilbertBasis κ ℂ H)

theorem orthonormal_prod : Orthonormal ℂ fun J : Fin N → κ => prodVec fun i => b i (J i) := by
  classical
  rw [orthonormal_iff_ite]
  intro J K
  rw [inner_prodVec]
  simp only [orthonormal_iff_ite.1 (b _).orthonormal]
  by_cases h : J = K
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Two vectors with the same inner products against products of basis vectors are equal. -/
theorem ext_prod {F G : HN N} (h : ∀ J : Fin N → κ, ⟪prodVec fun i => b i (J i), F⟫_ℂ =
    ⟪prodVec fun i => b i (J i), G⟫_ℂ) : F = G := by
  rw [← sub_eq_zero]
  refine eq_zero_of_orthogonal _ fun f => ?_
  refine slot_induction b (fun f => ⟪prodVec f, F - G⟫_ℂ = 0) (fun f a => ?_) (fun J => ?_) f
  · refine ⟨LinearMap.ker ((innerSL ℂ (F - G)) ∘L slot f a : H →ₗ[ℂ] ℂ), ?_, fun g => ?_⟩
    · exact ((innerSL ℂ (F - G)) ∘L slot f a).isClosed_ker
    · rw [LinearMap.mem_ker]
      show ⟪F - G, prodVec (Function.update f a g)⟫_ℂ = 0 ↔ _
      rw [← inner_conj_symm, map_eq_zero]
  · rw [inner_sub_right, h, sub_self]

/-- **The products of basis vectors are a Hilbert basis of the state space of `N` points.** -/
def prodBasis : HilbertBasis (Fin N → κ) ℂ (HN N) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_prod b) (by
    rw [eq_bot_iff]
    intro F hF
    rw [Submodule.mem_bot]
    refine ext_prod b fun J => ?_
    rw [inner_zero_right]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self J)) hF)

theorem prodBasis_apply (J : Fin N → κ) : prodBasis b J = prodVec fun i => b i (J i) := by
  rw [prodBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end basis

/-! ## 5. Tensor products of unitary operators -/

section tensor

/-- The image of a Hilbert basis under a unitary operator. -/
def mapBasis {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : HilbertBasis κ ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    HilbertBasis κ ℂ E := HilbertBasis.ofRepr (U.symm.trans b.repr)

theorem mapBasis_apply {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : HilbertBasis κ ℂ E)
    (U : E ≃ₗᵢ[ℂ] E) (k : κ) : mapBasis b U k = U (b k) := by
  classical
  rw [← (mapBasis b U).repr_symm_single, ← b.repr_symm_single]
  rfl

/-- A Hilbert basis of the one-point space. -/
theorem exists_basis : ∃ (w : Set H) (_ : HilbertBasis w ℂ H), True :=
  let ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  ⟨w, b, trivial⟩

/-- The unitary operator of the state space that takes the products of `b` to the products of the `U_i b`. -/
def tensorU (U : Fin N → H ≃ₗᵢ[ℂ] H) : HN N ≃ₗᵢ[ℂ] HN N :=
  (prodBasis fun _ : Fin N => exists_basis.choose_spec.choose).repr.trans
    (prodBasis fun i : Fin N => mapBasis exists_basis.choose_spec.choose (U i)).repr.symm

/-- **The tensor product of unitary operators acts factor by factor.** -/
theorem tensorU_prodVec (U : Fin N → H ≃ₗᵢ[ℂ] H) (f : Fin N → H) :
    tensorU U (prodVec f) = prodVec fun i => U i (f i) := by
  classical
  refine slot_induction (fun _ : Fin N => exists_basis.choose_spec.choose)
    (fun f => tensorU U (prodVec f) = prodVec fun i => U i (f i)) (fun f a => ?_) (fun J => ?_) f
  · let A : H →L[ℂ] HN N := (tensorU U).toContinuousLinearEquiv.toContinuousLinearMap ∘L slot f a
    let B : H →L[ℂ] HN N := slot (fun i => U i (f i)) a ∘L (U a).toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨LinearMap.eqLocus (A : H →ₗ[ℂ] HN N) B, isClosed_eq A.continuous B.continuous, fun g => ?_⟩
    rw [LinearMap.mem_eqLocus]
    have hA : A g = tensorU U (prodVec (Function.update f a g)) := rfl
    have hB : B g = prodVec fun i => U i (Function.update f a g i) := by
      show prodVec (Function.update (fun i => U i (f i)) a (U a g)) = _
      congr 1
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    show A g = B g ↔ _
    rw [hA, hB]
  · rw [← prodBasis_apply]
    show (prodBasis _).repr.symm ((prodBasis _).repr _) = _
    rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single, prodBasis_apply]
    simp only [mapBasis_apply]

/-- **It is the only bounded operator that does.** -/
theorem tensorU_unique (U : Fin N → H ≃ₗᵢ[ℂ] H) (T : HN N →L[ℂ] HN N)
    (h : ∀ f, T (prodVec f) = prodVec fun i => U i (f i)) (F : HN N) : T F = tensorU U F := by
  let b := prodBasis fun _ : Fin N => exists_basis.choose_spec.choose
  have hd : Dense (Submodule.span ℂ (range b) : Set (HN N)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
  have := ContinuousLinearMap.ext_on (f := T) (g := (tensorU U).toContinuousLinearEquiv.toContinuousLinearMap) hd (by
    rintro _ ⟨J, rfl⟩
    show T (b J) = tensorU U (b J)
    rw [prodBasis_apply, h, tensorU_prodVec])
  exact congrArg (fun S : HN N →L[ℂ] HN N => S F) this

theorem tensorU_mul (U V : Fin N → H ≃ₗᵢ[ℂ] H) : tensorU (fun i => U i * V i) = tensorU U * tensorU V := by
  refine LinearIsometryEquiv.ext fun F => ?_
  refine (tensorU_unique (fun i => U i * V i)
    ((tensorU U).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (tensorU V).toContinuousLinearEquiv.toContinuousLinearMap) (fun f => ?_) F).symm
  show tensorU U (tensorU V (prodVec f)) = _
  rw [tensorU_prodVec, tensorU_prodVec]
  rfl

end tensor

end RH.GravityLaw.ManyPoints
