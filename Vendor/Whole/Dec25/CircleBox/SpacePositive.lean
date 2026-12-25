import Vendor.Whole.Dec25.CircleBox.SpaceLoops

/-!
# A positive Hilbert–Schmidt operator has a nonnegative kernel

* `nonneg_of_rect`: an integrable real function on `Y × Y`, `Y` a second countable metrizable space with a finite Borel measure, whose
  integral over every rectangle is nonnegative, is nonnegative almost everywhere.
* `exists_kernel`: an operator that is diagonal in a countable Hilbert basis with square-summable real entries, and maps nonnegative
  functions to nonnegative functions, has a nonnegative square-integrable kernel (`HasK`).
* `HasK.ae_unique`: two kernels of one operator agree almost everywhere.
* `HasK.transpose`: the operator of a kernel is symmetric only if the transposed kernel is also a kernel of it.

Mathlib and the tree have no kernel theorem for positive operators. Used by name: `HasK`, `exists_row`, `parseval` (`SpaceKernel.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open MeasureTheory Filter Set Function

open scoped Topology ENNReal ComplexConjugate InnerProductSpace

/-! ## 1. Rectangles -/

section rect

variable {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Nonnegative integrals over the finite unions of a countable basis give a function that is nonnegative almost everywhere. -/
theorem nonneg_of_basis {B : ℕ → Set Y} (hB : ∀ U : Set Y, IsOpen U → ∃ s : Set ℕ, U = ⋃ i ∈ s, B i) (hBm : ∀ i, MeasurableSet (B i))
    {φ : Y → ℝ} (hφ : Integrable φ ν) (h : ∀ S : Finset ℕ, 0 ≤ ∫ y in ⋃ i ∈ S, B i, φ y ∂ν) : 0 ≤ᵐ[ν] φ := by
  classical
  have hopen : ∀ U : Set Y, IsOpen U → 0 ≤ ∫ y in U, φ y ∂ν := fun U hU => by
    obtain ⟨s, rfl⟩ := hB U hU
    let F : ℕ → Set Y := fun n => ⋃ i ∈ (Finset.range n).filter (· ∈ s), B i
    have hF : (⋃ i ∈ s, B i) = ⋃ n, F n := by
      ext y
      simp only [F, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨i, hi, hy⟩ => ⟨i + 1, i, ⟨Nat.lt_succ_self i, hi⟩, hy⟩, fun ⟨_, i, ⟨_, hi⟩, hy⟩ => ⟨i, hi, hy⟩⟩
    have hmono : Monotone F := fun m n hmn => by
      refine biUnion_subset_biUnion_left fun i hi => ?_
      have := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 this.1).trans_le hmn), this.2⟩
    rw [hF]
    have hm : ∀ n, MeasurableSet (F n) := fun n => Finset.measurableSet_biUnion _ fun i _ => hBm i
    exact ge_of_tendsto (tendsto_setIntegral_of_monotone hm hmono hφ.integrableOn) (Eventually.of_forall fun n => h _)
  refine ae_nonneg_of_forall_setIntegral_nonneg hφ fun S hS _ => ?_
  let ρ : Measure Y := ν.withDensity fun y => ‖φ y‖ₑ
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hφ.2.ne
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨U, hSU, hU, -, hlt⟩ := hS.exists_isOpen_sdiff_lt (μ := ρ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'
  have h1 := hopen U hU
  have h2 : ∫ y in U, φ y ∂ν = (∫ y in S, φ y ∂ν) + ∫ y in U \ S, φ y ∂ν := by
    rw [← setIntegral_union disjoint_sdiff_right (hU.measurableSet.diff hS) hφ.integrableOn hφ.integrableOn, union_sdiff_cancel hSU]
  have h3 : ∫ y in U \ S, φ y ∂ν ≤ δ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← withDensity_apply _ (hU.measurableSet.diff hS)]
    exact hlt.le
  linarith

/-- **Nonnegative on rectangles is nonnegative.** -/
theorem nonneg_of_rect {φ : Y × Y → ℝ} (hφ : Integrable φ (ν.prod ν))
    (h : ∀ E F : Set Y, MeasurableSet E → MeasurableSet F → 0 ≤ ∫ x in E, ∫ y in F, φ (x, y) ∂ν ∂ν) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 ≤ φ (x, y) := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Y
  obtain ⟨B, hB1, hB2⟩ : ∃ B : ℕ → Set Y, (∀ U ∈ b, ∃ i, B i = U) ∧ ∀ i, IsOpen (B i) := by
    rcases b.eq_empty_or_nonempty with h0 | h0
    · exact ⟨fun _ => ∅, fun U hU => by simp [h0] at hU, fun _ => isOpen_empty⟩
    · obtain ⟨B, hB⟩ := hbc.exists_eq_range h0
      exact ⟨B, fun U hU => by rw [hB] at hU; exact hU, fun i => hb.isOpen (hB ▸ mem_range_self i)⟩
  have hBo : ∀ U : Set Y, IsOpen U → ∃ s : Set ℕ, U = ⋃ i ∈ s, B i := fun U hU => by
    refine ⟨{i | B i ⊆ U}, subset_antisymm (fun y hy => ?_) (iUnion₂_subset fun i hi => hi)⟩
    obtain ⟨V, hV, hyV, hVU⟩ := hb.exists_subset_of_mem_open hy hU
    obtain ⟨i, rfl⟩ := hB1 V hV
    exact mem_biUnion (show i ∈ {i | B i ⊆ U} from hVU) hyV
  have hS : ∀ S : Finset ℕ, ∀ᵐ x ∂ν, 0 ≤ ∫ y in ⋃ i ∈ S, B i, φ (x, y) ∂ν := fun S => by
    have hSm : MeasurableSet (⋃ i ∈ S, B i) := Finset.measurableSet_biUnion _ fun i _ => (hB2 i).measurableSet
    have hi : Integrable (fun x => ∫ y in ⋃ i ∈ S, B i, φ (x, y) ∂ν) ν := by
      have h1 : Integrable φ (ν.prod (ν.restrict (⋃ i ∈ S, B i))) := by
        have : ν.prod (ν.restrict (⋃ i ∈ S, B i)) = (ν.prod ν).restrict (univ ×ˢ ⋃ i ∈ S, B i) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [this]; exact hφ.integrableOn
      exact h1.integral_prod_left
    exact ae_nonneg_of_forall_setIntegral_nonneg hi fun E hE _ => h E _ hE hSm
  filter_upwards [ae_all_iff.2 hS, hφ.prod_right_ae] with x h1 h2
  exact nonneg_of_basis hBo (fun i => (hB2 i).measurableSet) h2 h1

end rect

/-! ## 2. The kernel -/

section kernel

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

theorem memLp_tensor (f g : Lp ℂ 2 ν) : MemLp (fun p : Y × Y => f p.1 * conj (g p.2)) 2 (ν.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : Y × Y => f p.1 * conj (g p.2)) (ν.prod ν) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).comp_snd)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g))
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

/-- `f(x) \overline{g(y)}`. -/
def tensor (f g : Lp ℂ 2 ν) : Lp ℂ 2 (ν.prod ν) := (memLp_tensor f g).toLp _

theorem inner_tensor (f g f' g' : Lp ℂ 2 ν) : ⟪tensor f g, tensor f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g', g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_tensor f g).coeFn_toLp, (memLp_tensor f' g').coeFn_toLp] with p a b
  have a' : tensor f g p = f p.1 * conj (g p.2) := a
  have b' : tensor f' g' p = f' p.1 * conj (g' p.2) := b
  rw [a', b']
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- The state is nonnegative almost everywhere. -/
def NN (F : Lp ℂ 2 ν) : Prop := ∀ᵐ z ∂ν, F z = ((‖F z‖ : ℝ) : ℂ)

/-- The indicator of a set as a vector. -/
abbrev ind {E : Set Y} (hE : MeasurableSet E) : Lp ℂ 2 ν := indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℂ)

theorem nn_ind {E : Set Y} (hE : MeasurableSet E) : NN (ind (ν := ν) hE) := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top ν E) (c := (1 : ℂ))] with z hz
  rw [hz]
  by_cases h : z ∈ E <;> simp [h]

/-- A diagonal operator with square-summable entries has a square-integrable complex kernel. -/
theorem exists_complex_kernel {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) {m : ι → ℝ} (hm : Summable fun i => m i ^ 2)
    {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hA : ∀ i, A (b i) = (m i : ℂ) • b i) :
    ∃ k : Lp ℂ 2 (ν.prod ν), ∀ f g : Lp ℂ 2 ν, ⟪tensor g f, k⟫_ℂ = ⟪g, A f⟫_ℂ := by
  classical
  have hv : Orthonormal ℂ fun i => tensor (b i) (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_tensor, orthonormal_iff_ite.1 b.orthonormal, orthonormal_iff_ite.1 b.orthonormal]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hs : Summable fun i => (m i : ℂ) • tensor (b i) (b i) := by
    have := (hv.orthogonalFamily.summable_iff_norm_sq_summable fun i => (m i : ℂ)).2 (hm.congr fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    simpa using this
  refine ⟨∑' i, (m i : ℂ) • tensor (b i) (b i), fun f g => ?_⟩
  have h1 := (innerSL ℂ (tensor g f)).hasSum hs.hasSum
  have h2 := (innerSL ℂ g).hasSum (A.hasSum (b.hasSum_repr f))
  refine h1.unique (h2.congr_fun fun i => ?_)
  show ⟪tensor g f, (m i : ℂ) • tensor (b i) (b i)⟫_ℂ = ⟪g, A (b.repr f i • b i)⟫_ℂ
  rw [map_smul, hA, inner_smul_right, inner_smul_right, inner_smul_right, inner_tensor, HilbertBasis.repr_apply_apply]
  ring

theorem inner_ind_left {E : Set Y} (hE : MeasurableSet E) (F : Lp ℂ 2 ν) : ⟪ind (ν := ν) hE, F⟫_ℂ = ∫ x in E, F x ∂ν := by
  rw [L2.inner_indicatorConstLp_one]

theorem integrable_tensor (k : Lp ℂ 2 (ν.prod ν)) (f : Lp ℂ 2 ν) : Integrable (fun p : Y × Y => k p * f p.2) (ν.prod ν) := by
  have h1 : MemLp (fun p : Y × Y => f p.2) 2 (ν.prod ν) := (Lp.memLp f).comp_snd ν
  exact (Lp.memLp k).integrable_mul h1

theorem inner_ind_tensor {E : Set Y} (hE : MeasurableSet E) (k : Lp ℂ 2 (ν.prod ν)) (f : Lp ℂ 2 ν) :
    ⟪tensor (ind (ν := ν) hE) f, k⟫_ℂ = ∫ x in E, ∫ y, k (x, y) * f y ∂ν ∂ν := by
  have hi := integrable_tensor k f
  have e1 : ∫ x in E, ∫ y, k (x, y) * f y ∂ν ∂ν = ∫ p in E ×ˢ univ, k p * f p.2 ∂ν.prod ν := by
    rw [setIntegral_prod _ hi.integrableOn]
    simp only [Measure.restrict_univ]
  rw [e1, ← integral_indicator (hE.prod MeasurableSet.univ), L2.inner_def]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ p ∂ν.prod ν, ind (ν := ν) hE p.1 = E.indicator (fun _ => (1 : ℂ)) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae indicatorConstLp_coeFn
  filter_upwards [(memLp_tensor (ind (ν := ν) hE) f).coeFn_toLp, h2] with p a c
  have a' : tensor (ind (ν := ν) hE) f p = ind (ν := ν) hE p.1 * conj (f p.2) := a
  rw [a', c, RCLike.inner_apply]
  by_cases h : p.1 ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (show p ∈ E ×ˢ univ from ⟨h, trivial⟩)]
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hp : p ∈ E ×ˢ univ => h hp.1)]
    simp

variable [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace.PseudoMetrizableSpace Y] [BorelSpace Y]

/-- **A positive Hilbert–Schmidt operator has a nonnegative kernel.** -/
theorem exists_kernel {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) {m : ι → ℝ} (hm : Summable fun i => m i ^ 2)
    {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hA : ∀ i, A (b i) = (m i : ℂ) • b i) (hpos : ∀ f, NN f → NN (A f)) :
    ∃ K : Y → Y → ℝ≥0∞, HasK ν A K := by
  obtain ⟨k, hk⟩ := exists_complex_kernel b hm hA
  have hkm : StronglyMeasurable (k : Y × Y → ℂ) := Lp.stronglyMeasurable k
  have hki : Integrable (k : Y × Y → ℂ) (ν.prod ν) := (Lp.memLp k).integrable (by norm_num)
  -- the integral over a rectangle is a nonnegative real number
  have hrect : ∀ E F : Set Y, MeasurableSet E → MeasurableSet F → ∃ r : ℝ, 0 ≤ r ∧ ∫ x in E, ∫ y in F, k (x, y) ∂ν ∂ν = r := by
    intro E F hE hF
    have h1 := hk (ind hF) (ind hE)
    rw [inner_ind_tensor, inner_ind_left] at h1
    have h2 : ∫ x in E, ∫ y, k (x, y) * ind (ν := ν) hF y ∂ν ∂ν = ∫ x in E, ∫ y in F, k (x, y) ∂ν ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← integral_indicator hF]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := measure_ne_top ν F) (c := (1 : ℂ))] with y hy
      rw [hy]
      by_cases h : y ∈ F <;> simp [h]
    rw [← h2, h1]
    refine ⟨∫ x in E, ‖A (ind hF) x‖ ∂ν, integral_nonneg fun _ => norm_nonneg _, ?_⟩
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_restrict_of_ae (hpos _ (nn_ind hF)))
  have hre : ∀ (L : ℂ →L[ℝ] ℝ) (E F : Set Y), MeasurableSet E → MeasurableSet F →
      ∫ x in E, ∫ y in F, L (k (x, y)) ∂ν ∂ν = L (∫ x in E, ∫ y in F, k (x, y) ∂ν ∂ν) := fun L E F hE hF => by
    rw [← setIntegral_prod _ hki.integrableOn, ← setIntegral_prod (fun p => L (k p)) (L.integrable_comp hki).integrableOn]
    exact L.integral_comp_comm hki.integrableOn
  have h1 : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 ≤ (k (x, y)).re := nonneg_of_rect (Complex.reCLM.integrable_comp hki) fun E F hE hF => by
    obtain ⟨r, hr, e⟩ := hrect E F hE hF
    have := hre Complex.reCLM E F hE hF
    rw [e] at this
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this ⊢
    rw [this]; exact hr
  have him : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 ≤ (k (x, y)).im := nonneg_of_rect (Complex.imCLM.integrable_comp hki) fun E F hE hF => by
    obtain ⟨r, hr, e⟩ := hrect E F hE hF
    have := hre Complex.imCLM E F hE hF
    rw [e] at this
    simp only [Complex.imCLM_apply, Complex.ofReal_im] at this ⊢
    rw [this]
  have him' : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 ≤ -(k (x, y)).im := nonneg_of_rect ((-Complex.imCLM).integrable_comp hki) fun E F hE hF => by
    obtain ⟨r, hr, e⟩ := hrect E F hE hF
    have := hre (-Complex.imCLM) E F hE hF
    rw [e] at this
    simp only [neg_apply, Complex.imCLM_apply, Complex.ofReal_im, neg_zero] at this ⊢
    rw [this]
  let K : Y → Y → ℝ≥0∞ := fun x y => ENNReal.ofReal (k (x, y)).re
  have hK : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ((K x y).toReal : ℂ) = k (x, y) := by
    filter_upwards [h1, him, him'] with x a b c
    filter_upwards [a, b, c] with y a b c
    rw [ENNReal.toReal_ofReal a]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hKm : Measurable (uncurry K) := ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp hkm.measurable)
  refine ⟨K, hKm, ?_, fun f => ?_⟩
  · refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := 2) (enorm_ne_top (x := k))) ?_
    rw [enormsq_Lp, lintegral_prod _ (hkm.measurable.enorm.pow_const 2).aemeasurable]
    refine lintegral_mono fun x => lintegral_mono fun y => pow_le_pow_left' ?_ 2
    show ENNReal.ofReal (k (x, y)).re ≤ ‖k (x, y)‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
  · have hAf : Integrable (A f : Y → ℂ) ν := (Lp.memLp (A f)).integrable (by norm_num)
    have h2 : (A f : Y → ℂ) =ᵐ[ν] fun x => ∫ y, k (x, y) * f y ∂ν := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hAf (integrable_tensor k f).integral_prod_left fun E hE _ => ?_
      rw [← inner_ind_left hE, ← hk, inner_ind_tensor]
    filter_upwards [h2, hK] with x a b
    rw [a]
    exact integral_congr_ae (b.mono fun y hy => by simp only [hy])

end kernel

/-! ## 3. Uniqueness and the transpose -/

section unique

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {K L : Y → Y → ℝ≥0∞} {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

theorem ext_inner_right_basis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : HilbertBasis ι ℂ E) {x y : E}
    (h : ∀ i, ⟪x, e i⟫_ℂ = ⟪y, e i⟫_ℂ) : x = y :=
  e.repr.injective (by
    ext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← inner_conj_symm, h i, inner_conj_symm])

/-- **Two kernels of one operator agree almost everywhere.** -/
theorem HasK.ae_unique (h : HasK ν A K) (h' : HasK ν A L) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, K x y = L x y := by
  filter_upwards [ae_all_iff.2 fun i => h.ae (e i), ae_all_iff.2 fun i => h'.ae (e i), ae_row h.meas h.fin, ae_row h'.meas h'.fin]
    with x a b c d
  have hr : (memLp_row h.meas c).toLp _ = (memLp_row h'.meas d).toLp _ := by
    refine ext_inner_right_basis e fun i => ?_
    have k1 : ⟪(memLp_row h.meas c).toLp _, e i⟫_ℂ = ∫ y, ((K x y).toReal : ℂ) * e i y ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_row h.meas c).coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    have k2 : ⟪(memLp_row h'.meas d).toLp _, e i⟫_ℂ = ∫ y, ((L x y).toReal : ℂ) * e i y ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_row h'.meas d).coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [k1, k2, ← a i, ← b i]
  have hr' := (MemLp.toLp_eq_toLp_iff _ _).1 hr
  filter_upwards [hr', ae_fin h.meas c, ae_fin h'.meas d] with y u v w
  exact (ENNReal.toReal_eq_toReal_iff' v.ne w.ne).1 (by exact_mod_cast u)

theorem HasK.transpose [SigmaFinite ν] (h : HasK ν A K) (hs : ∀ f g, ⟪A f, g⟫_ℂ = ⟪f, A g⟫_ℂ) : HasK ν A fun x y => K y x := by
  have hm : Measurable (uncurry fun x y => K y x) := h.meas.comp measurable_swap
  obtain ⟨B, hB⟩ := exists_hasK (ν := ν) hm (by
    have : hsq ν (fun x y => K y x) = hsq ν K := hsq_swap h.meas
    rw [this]; exact h.fin)
  have : B = A := ContinuousLinearMap.ext fun f => ext_inner_right ℂ fun g => by rw [h.adj hB, hs]
  rwa [this] at hB

end unique

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.nonneg_of_rect
#print axioms RH.GravityLaw.CircleBox.exists_kernel
#print axioms RH.GravityLaw.CircleBox.HasK.ae_unique
