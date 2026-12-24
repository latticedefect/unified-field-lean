import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Transfer

/-!
# The Gauss map is mixing and ergodic for the Gauss measure

* `gauss_duality`: `∫ f · (g ∘ gaussMap) dμ = ∫ gaussP f · g dμ`.
* `gauss_decay`: for `f` `L`-Lipschitz on `[0, 1]` and `g` integrable,
  `|∫ f · (g ∘ gaussMap^[n]) dμ − ∫ f dμ · ∫ g dμ| ≤ (5/6)ⁿ L ∫ |g| dμ`.
* `gauss_mixing`: for `f, g ∈ L²(μ)`, `∫ f · (g ∘ gaussMap^[n]) dμ → ∫ f dμ · ∫ g dμ`.
* `gauss_ergodic`: `Ergodic gaussMap gaussMeasure`.
* `gauss_kuzmin`: under Lebesgue measure on `(0, 1]` the law of `gaussMap^[n]` is within `(5/6)ⁿ log 2` of the Gauss
  measure on every measurable set.

On the path: these are the statistics of the billiard's eras; the flow's ergodicity uses `gauss_mixing`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal

/-! ## 1. The branches -/

theorem gauss_ac : gaussMeasure ≪ volume.restrict (Ioc (0 : ℝ) 1) := withDensity_absolutelyContinuous _ _

theorem gauss_ac_volume : gaussMeasure ≪ volume :=
  gauss_ac.trans Measure.restrict_le_self.absolutelyContinuous

/-- Almost every point of the Gauss measure lies in `(0, 1)`. -/
theorem gauss_ae_mem : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂gaussMeasure, x ∈ Ioc (0 : ℝ) 1 := gauss_ac.ae_le (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ x ∂gaussMeasure, x ≠ 1 := gauss_ac_volume.ae_le (Measure.ae_ne volume 1)
  filter_upwards [h1, h2] with x hx hx1
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

theorem measurable_gaussDensity : Measurable fun x => ENNReal.ofReal (gaussDensity x) := by
  unfold gaussDensity
  fun_prop

theorem measurable_gw (m : ℕ) : Measurable (gw m) := by unfold gw; fun_prop

theorem measurable_gb (m : ℕ) : Measurable (gb m) := by unfold gb; fun_prop

theorem gb_injective (m : ℕ) : Function.Injective (gb m) := by
  intro x y h
  have := inv_injective h
  linarith

theorem gb_embedding (m : ℕ) : MeasurableEmbedding (gb m) := (measurable_gb m).measurableEmbedding (gb_injective m)

theorem gaussMap_gb (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : gaussMap (gb m x) = x := by
  have := gaussMap_inv_add hx.1 hx.2 m
  rwa [← add_assoc] at this

theorem gb_image (m : ℕ) : gb m '' Ico 0 1 = Ioc (((m : ℝ) + 2)⁻¹) (((m : ℝ) + 1)⁻¹) := by
  ext y
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    unfold gb
    exact ⟨inv_strictAnti₀ (by positivity) (by linarith), inv_anti₀ (by positivity) (by linarith)⟩
  · rintro ⟨h0, h1⟩
    have hy : 0 < y := lt_of_le_of_lt (by positivity) h0
    refine ⟨y⁻¹ - m - 1, ⟨?_, ?_⟩, ?_⟩
    · have := (le_inv_comm₀ hy (by positivity)).1 h1
      linarith
    · have := (inv_lt_comm₀ (by positivity) hy).1 h0
      linarith
    · unfold gb
      rw [show y⁻¹ - m - 1 + m + 1 = y⁻¹ by ring, inv_inv]

theorem iUnion_gb : ⋃ m : ℕ, gb m '' Ico 0 1 = Ioc (0 : ℝ) 1 := by
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, x, hx, rfl⟩
    unfold gb
    refine ⟨inv_pos.2 (by have := hx.1; positivity), inv_le_one_of_one_le₀ ?_⟩
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith [hx.1]
  · intro hy
    have h1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy.1).2 hy.2
    have hk : 1 ≤ ⌊y⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have e : ((⌊y⁻¹⌋₊ - 1 : ℕ) : ℝ) = ⌊y⁻¹⌋₊ - 1 := by push_cast [Nat.cast_sub hk]; ring
    refine ⟨⌊y⁻¹⌋₊ - 1, y⁻¹ - ⌊y⁻¹⌋₊, ⟨?_, ?_⟩, ?_⟩
    · linarith [Nat.floor_le (show 0 ≤ y⁻¹ by linarith)]
    · linarith [Nat.lt_floor_add_one y⁻¹]
    · unfold gb
      rw [e, show y⁻¹ - ⌊y⁻¹⌋₊ + (⌊y⁻¹⌋₊ - 1) + 1 = y⁻¹ by ring, inv_inv]

theorem gb_image_disjoint : Pairwise (Function.onFun Disjoint fun m : ℕ => gb m '' Ico 0 1) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  have h1 : y + j + 1 = x + i + 1 := inv_injective h
  apply hij
  have h2 : (i : ℝ) < j + 1 := by linarith [hx.1, hy.2]
  have h3 : (j : ℝ) < i + 1 := by linarith [hy.1, hx.2]
  have h4 : i < j + 1 := by exact_mod_cast h2
  have h5 : j < i + 1 := by exact_mod_cast h3
  omega

/-- **The Gauss measure splits over the branches**, with weights `gw m`. -/
theorem gauss_lintegral_branches {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂gaussMeasure = ∑' m : ℕ, ∫⁻ y, ENNReal.ofReal (gw m y) * F (gb m y) ∂gaussMeasure := by
  have hr : ∀ m : ℕ, ∫⁻ y, ENNReal.ofReal (gw m y) * F (gb m y) ∂gaussMeasure =
      ∫⁻ x in gb m '' Ico 0 1, ENNReal.ofReal (gaussDensity x) * F x := by
    intro m
    have hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (gb m) (-((x + m + 1) ^ 2)⁻¹) (Ico 0 1) x := by
      intro x hx
      have h0 : x + m + 1 ≠ 0 := by have := hx.1; positivity
      have h1 : HasDerivAt (fun x : ℝ => x + m + 1) 1 x := ((hasDerivAt_id x).add_const _).add_const _
      have h2 := h1.inv h0
      have e : -1 / (x + m + 1) ^ 2 = -((x + m + 1) ^ 2)⁻¹ := by rw [neg_div, one_div]
      rw [e] at h2
      exact h2.hasDerivWithinAt
    have hmm : Measurable fun y => ENNReal.ofReal (gw m y) * F (gb m y) :=
      ((measurable_gw m).ennreal_ofReal).mul (hF.comp (measurable_gb m))
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico hd (gb_injective m).injOn,
      gaussMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_gaussDensity hmm,
      ← setLIntegral_congr Ico_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    have h0 : 0 < x + m + 1 := by have := hx.1; positivity
    have h2 : 0 < x + m + 2 := by linarith
    have h3 : 0 < 1 + x := by linarith [hx.1]
    have hl := gauss_log_two_pos
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ gaussDensity x from (one_div_pos.2 (mul_pos h3 hl)).le),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 2
    rw [abs_neg, abs_of_pos (by positivity)]
    unfold gaussDensity gw gb
    have e3 : 1 + (x + m + 1)⁻¹ = (x + m + 2) / (x + m + 1) := by field_simp; ring
    rw [e3]
    field_simp
  simp_rw [hr]
  rw [gaussMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_gaussDensity hF, ← iUnion_gb,
    lintegral_iUnion (fun m => (gb_embedding m).measurableSet_image' measurableSet_Ico) gb_image_disjoint]
  rfl

/-- The same as an equality of measures. -/
theorem gaussMeasure_eq_sum : gaussMeasure =
    Measure.sum fun m : ℕ => (gaussMeasure.withDensity fun y => ENNReal.ofReal (gw m y)).map (gb m) := by
  ext S hS
  rw [Measure.sum_apply _ hS, ← lintegral_indicator_one hS,
    gauss_lintegral_branches (measurable_one.indicator hS)]
  refine tsum_congr fun m => ?_
  rw [Measure.map_apply (measurable_gb m) hS, withDensity_apply _ ((measurable_gb m) hS),
    ← lintegral_indicator ((measurable_gb m) hS)]
  refine lintegral_congr fun y => ?_
  by_cases hy : gb m y ∈ S <;> simp [indicator, hy]

/-! ## 2. The duality and the decay of correlations -/

theorem Lip.aesm {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : AEStronglyMeasurable f gaussMeasure := by
  have := (h.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  exact this.mono_ac gauss_ac

theorem Lip.ae_bound {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : ∀ᵐ x ∂gaussMeasure, ‖f x‖ ≤ |f 0| + L := by
  filter_upwards [gauss_ae_mem] with x hx
  exact h.bound ⟨hx.1.le, hx.2.le⟩

theorem Lip.integrable {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : Integrable f gaussMeasure :=
  Integrable.of_bound h.aesm _ h.ae_bound

/-- **The duality**: `∫ f · (g ∘ gaussMap) dμ = ∫ gaussP f · g dμ`. -/
theorem gauss_duality {L : ℝ} {f g : ℝ → ℝ} (h : Lip L f) (hg : Integrable g gaussMeasure) :
    ∫ x, f x * g (gaussMap x) ∂gaussMeasure = ∫ x, gaussP f x * g x ∂gaussMeasure := by
  have hint : Integrable (fun x => f x * g (gaussMap x)) gaussMeasure :=
    (gaussMap_measurePreserving.integrable_comp_of_integrable hg).bdd_mul h.aesm h.ae_bound
  have hint' := hint
  rw [gaussMeasure_eq_sum] at hint'
  have h1 : ∫ x, f x * g (gaussMap x) ∂gaussMeasure =
      ∑' m : ℕ, ∫ y, gw m y * f (gb m y) * g y ∂gaussMeasure := by
    conv_lhs => rw [gaussMeasure_eq_sum]
    rw [integral_sum_measure hint']
    refine tsum_congr fun m => ?_
    rw [(gb_embedding m).integral_map, integral_withDensity_eq_integral_toReal_smul
      (measurable_gw m).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [gauss_ae_mem] with y hy
    rw [gaussMap_gb m ⟨hy.1.le, hy.2⟩, ENNReal.toReal_ofReal (gw_nonneg m hy.1.le), smul_eq_mul, mul_assoc]
  rw [h1, ← integral_tsum]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [gaussP]
    rw [tsum_mul_right]
  · intro m
    have hc : AEStronglyMeasurable (fun y => f (gb m y)) gaussMeasure := by
      have hco : ContinuousOn (fun y => f (gb m y)) (Icc 0 1) := by
        refine h.continuousOn.comp ?_ (fun y hy => gb_mem m hy.1)
        unfold gb
        refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
        have := hy.1
        positivity
      exact ((hco.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc).mono_ac gauss_ac
    exact ((measurable_gw m).aestronglyMeasurable.mul hc).mul hg.1
  · have hle : ∑' m : ℕ, ∫⁻ y, ‖gw m y * f (gb m y) * g y‖ₑ ∂gaussMeasure ≤
        ∑' m : ℕ, ∫⁻ y, ENNReal.ofReal (gw m y) * (ENNReal.ofReal (|f 0| + L) * ‖g y‖ₑ) ∂gaussMeasure := by
      refine ENNReal.tsum_le_tsum fun m => lintegral_mono_ae ?_
      filter_upwards [gauss_ae_mem] with y hy
      rw [enorm_mul, enorm_mul, mul_assoc]
      refine mul_le_mul' ?_ (mul_le_mul' ?_ le_rfl)
      · rw [Real.enorm_eq_ofReal (gw_nonneg m hy.1.le)]
      · rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (h.bound (gb_mem m hy.1.le))
    refine ne_top_of_le_ne_top ?_ hle
    have hgm : AEMeasurable (fun y => ENNReal.ofReal (|f 0| + L) * ‖g y‖ₑ) gaussMeasure :=
      hg.1.enorm.const_mul _
    have hswap := lintegral_tsum (μ := gaussMeasure)
      (f := fun (m : ℕ) y => ENNReal.ofReal (gw m y) * (ENNReal.ofReal (|f 0| + L) * ‖g y‖ₑ))
      fun m => (measurable_gw m).ennreal_ofReal.aemeasurable.mul hgm
    rw [← hswap]
    have : ∫⁻ y, ∑' m : ℕ, ENNReal.ofReal (gw m y) * (ENNReal.ofReal (|f 0| + L) * ‖g y‖ₑ) ∂gaussMeasure =
        ∫⁻ y, ENNReal.ofReal (|f 0| + L) * ‖g y‖ₑ ∂gaussMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [gauss_ae_mem] with y hy
      have hs := hasSum_gw hy.1.le
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun m => gw_nonneg m hy.1.le) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one, one_mul]
    rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne

theorem gauss_duality_iter {L : ℝ} {f g : ℝ → ℝ} (h : Lip L f) (hg : Integrable g gaussMeasure) (n : ℕ) :
    ∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure = ∫ x, gaussP^[n] f x * g x ∂gaussMeasure := by
  induction n generalizing L f with
  | zero => rfl
  | succ n ih =>
    have hgn : Integrable (fun x => g (gaussMap^[n] x)) gaussMeasure :=
      (gaussMap_measurePreserving.iterate n).integrable_comp_of_integrable hg
    simp_rw [Function.iterate_succ_apply]
    rw [gauss_duality h hgn, ih (gaussP_lip h)]

/-- `gaussPⁿ f` is within `(5/6)ⁿ L` of the mean of `f`. -/
theorem gaussP_iter_near {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |gaussP^[n] f x - ∫ y, f y ∂gaussMeasure| ≤ (5 / 6) ^ n * L := by
  have hn := gaussP_iter_lip h n
  have hm : ∫ y, f y ∂gaussMeasure = ∫ y, gaussP^[n] f y ∂gaussMeasure := by
    simpa using gauss_duality_iter (g := fun _ => 1) h (integrable_const _) n
  have e : gaussP^[n] f x - ∫ y, f y ∂gaussMeasure = ∫ y, (gaussP^[n] f x - gaussP^[n] f y) ∂gaussMeasure := by
    rw [integral_sub (integrable_const _) hn.integrable, hm]
    simp
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := gaussMeasure)
    (f := fun y => gaussP^[n] f x - gaussP^[n] f y) (C := (5 / 6) ^ n * L) (by
      filter_upwards [gauss_ae_mem] with y hy
      refine (hn x hx y ⟨hy.1.le, hy.2.le⟩).trans ?_
      refine mul_le_of_le_one_right hn.nonneg ?_
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  simpa using this

/-- **Exponential decay of correlations**: for `f` `L`-Lipschitz on `[0, 1]` and `g` integrable,
`|∫ f · (g ∘ gaussMap^[n]) dμ − ∫ f dμ · ∫ g dμ| ≤ (5/6)ⁿ L ∫ |g| dμ`. -/
theorem gauss_decay {L : ℝ} {f g : ℝ → ℝ} (h : Lip L f) (hg : Integrable g gaussMeasure) (n : ℕ) :
    |∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure - (∫ x, f x ∂gaussMeasure) * ∫ x, g x ∂gaussMeasure| ≤
      (5 / 6) ^ n * L * ∫ x, |g x| ∂gaussMeasure := by
  have hn := gaussP_iter_lip h n
  have hi : Integrable (fun x => gaussP^[n] f x * g x) gaussMeasure := hg.bdd_mul hn.aesm hn.ae_bound
  rw [gauss_duality_iter h hg, ← integral_const_mul, ← integral_sub hi (hg.const_mul _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_ae (hi.sub (hg.const_mul _)).abs (hg.abs.const_mul _) ?_
  filter_upwards [gauss_ae_mem] with x hx
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (gaussP_iter_near h n ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _)

/-! ## 3. Mixing in `L²` -/

/-- Cauchy–Schwarz for real functions in `L²`. -/
theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) : |∫ x, u x * v x ∂μ| ≤ (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (hv.toLp v) (hu.toLp u)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp, Real.norm_eq_abs] at h
  have e : ∫ a, inner ℝ ((hv.toLp v) a) ((hu.toLp u) a) ∂μ = ∫ x, u x * v x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp
  rw [e] at h
  linarith

/-- A polynomial is Lipschitz on `[0, 1]`. -/
theorem polynomial_lip (p : Polynomial ℝ) : ∃ L, Lip L fun x => p.eval x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (f := fun x => p.derivative.eval x) p.derivative.continuous.continuousOn
  refine ⟨C, fun x hx y hy => ?_⟩
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := fun x => p.eval x) (C := C)
    (fun z _ => p.differentiable z) (fun z hz => by rw [Polynomial.deriv]; exact hC z hz) hy hx
  simpa [Real.norm_eq_abs] using this

/-- Lipschitz functions are dense in `L²` of the Gauss measure. -/
theorem lip_dense {f : ℝ → ℝ} (hf : MemLp f 2 gaussMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℝ → ℝ) (L : ℝ), Lip L p ∧ Continuous p ∧ MemLp p 2 gaussMeasure ∧
      (eLpNorm (f - p) 2 gaussMeasure).toReal ≤ ε := by
  obtain ⟨c, hc, hcm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 c c.continuous.continuousOn (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := polynomial_lip p
  have hpm : MemLp (fun x => p.eval x) 2 gaussMeasure := MemLp.of_bound hL.aesm _ hL.ae_bound
  refine ⟨fun x => p.eval x, L, hL, p.continuous, hpm, ?_⟩
  have h2 : eLpNorm ((c : ℝ → ℝ) - fun x => p.eval x) 2 gaussMeasure ≤ ENNReal.ofReal (ε / 2) := by
    have := eLpNorm_le_of_ae_bound (p := 2) (μ := gaussMeasure) (f := (c : ℝ → ℝ) - fun x => p.eval x)
      (C := ε / 2) (by
        filter_upwards [gauss_ae_mem] with x hx
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        exact (hp x ⟨hx.1.le, hx.2.le⟩).le)
    simpa using this
  have h3 : eLpNorm (f - fun x => p.eval x) 2 gaussMeasure ≤ ENNReal.ofReal ε := by
    have e : (f - fun x => p.eval x) = (f - (c : ℝ → ℝ)) + ((c : ℝ → ℝ) - fun x => p.eval x) := by simp
    rw [e]
    refine (eLpNorm_add_le (hf.1.sub hcm.1) (hcm.1.sub hpm.1) (by norm_num)).trans ?_
    refine (add_le_add hc h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h3

/-- **The Gauss map is mixing**: for `f, g ∈ L²(μ)`, `∫ f · (g ∘ gaussMap^[n]) dμ → ∫ f dμ · ∫ g dμ`. -/
theorem gauss_mixing {f g : ℝ → ℝ} (hf : MemLp f 2 gaussMeasure) (hg : MemLp g 2 gaussMeasure) :
    Tendsto (fun n => ∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure) atTop
      (𝓝 ((∫ x, f x ∂gaussMeasure) * ∫ x, g x ∂gaussMeasure)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set G := (eLpNorm g 2 gaussMeasure).toReal with hG
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  set δ := ε / (4 * (G + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, L, hL, -, hpm, hd⟩ := lip_dense hf hδ0
  have hg1 : Integrable g gaussMeasure := hg.integrable (by norm_num)
  have hf1 : Integrable f gaussMeasure := hf.integrable (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (5 / 6 : ℝ) ^ n * L * ∫ x, |g x| ∂gaussMeasure) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5 / 6 : ℝ)) (by norm_num) (by norm_num)).mul_const
      L).mul_const (∫ x, |g x| ∂gaussMeasure)
    simpa using this
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hgn : MemLp (fun x => g (gaussMap^[n] x)) 2 gaussMeasure :=
    hg.comp_measurePreserving (gaussMap_measurePreserving.iterate n)
  have hgn' : (eLpNorm (fun x => g (gaussMap^[n] x)) 2 gaussMeasure).toReal = G := by
    rw [hG]
    congr 1
    exact eLpNorm_comp_measurePreserving hg.1 (gaussMap_measurePreserving.iterate n)
  have h1 := abs_integral_mul_le (hf.sub hpm) hgn
  rw [hgn'] at h1
  have h1' := h1.trans (mul_le_mul_of_nonneg_right hd hG0)
  have e1 : ∫ x, (f - p) x * g (gaussMap^[n] x) ∂gaussMeasure =
      ∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure - ∫ x, p x * g (gaussMap^[n] x) ∂gaussMeasure := by
    have i1 : Integrable (fun x => f x * g (gaussMap^[n] x)) gaussMeasure := hf.integrable_mul hgn
    have i2 : Integrable (fun x => p x * g (gaussMap^[n] x)) gaussMeasure := hpm.integrable_mul hgn
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [e1] at h1'
  have h2 := abs_integral_mul_le (hf.sub hpm) (memLp_const (1 : ℝ) (μ := gaussMeasure))
  have e2 : (eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 gaussMeasure).toReal = 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
    simp
  rw [e2] at h2
  have h2' := h2.trans (mul_le_mul_of_nonneg_right hd zero_le_one)
  have e3 : ∫ x, (f - p) x * 1 ∂gaussMeasure = ∫ x, f x ∂gaussMeasure - ∫ x, p x ∂gaussMeasure := by
    rw [← integral_sub hf1 (hpm.integrable (by norm_num))]
    simp
  rw [e3, mul_one] at h2'
  have h3 := abs_integral_mul_le hg (memLp_const (1 : ℝ) (μ := gaussMeasure))
  rw [e2, mul_one] at h3
  simp only [mul_one] at h3
  have h4 := gauss_decay hL hg1 n
  have h5 := hN n hn
  rw [Real.dist_eq, sub_zero] at h5
  have h5' := (le_abs_self _).trans_lt h5
  rw [Real.dist_eq]
  set A := ∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure
  set B := ∫ x, p x * g (gaussMap^[n] x) ∂gaussMeasure
  set a := ∫ x, f x ∂gaussMeasure
  set b := ∫ x, p x ∂gaussMeasure
  set c := ∫ x, g x ∂gaussMeasure
  have h6 : |(a - b) * c| ≤ δ * G := by
    rw [abs_mul]; exact mul_le_mul h2' h3 (abs_nonneg _) hδ0.le
  have h7 : 2 * (δ * G) ≤ ε / 2 := by
    rw [hδ]
    have : ε / (4 * (G + 1)) * G ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have e : A - a * c = (A - B) + (B - b * c) - (a - b) * c := by ring
  rw [e]
  calc _ ≤ |A - B| + |B - b * c| + |(a - b) * c| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-! ## 4. Ergodicity -/

theorem memLp_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {S : Set α}
    (hS : MeasurableSet S) : MemLp (S.indicator fun _ => (1 : ℝ)) 2 μ :=
  (memLp_const (1 : ℝ)).indicator hS

/-- **The Gauss map is ergodic for the Gauss measure.** -/
theorem gauss_ergodic : Ergodic gaussMap gaussMeasure := by
  refine ⟨gaussMap_measurePreserving, ⟨fun S hS hinv => ?_⟩⟩
  have hi : MemLp (S.indicator fun _ => (1 : ℝ)) 2 gaussMeasure := memLp_indicator_one hS
  have hm := gauss_mixing hi hi
  have e0 : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure = gaussMeasure.real S := by
    rw [integral_indicator hS]; simp
  have e : ∀ n : ℕ, ∫ x, S.indicator (fun _ => (1 : ℝ)) x * S.indicator (fun _ => (1 : ℝ)) (gaussMap^[n] x)
      ∂gaussMeasure = gaussMeasure.real S := by
    intro n
    rw [← e0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : gaussMap^[n] x ∈ S ↔ x ∈ S := by
      have : gaussMap^[n] ⁻¹' S = S := Function.IsFixedPt.preimage_iterate hinv n
      exact Set.ext_iff.1 this x
    by_cases hx : x ∈ S <;> simp [indicator, hx, h1]
  simp_rw [e, e0] at hm
  have h2 := tendsto_nhds_unique tendsto_const_nhds hm
  have h3 : gaussMeasure.real S = 0 ∨ gaussMeasure.real S = 1 := by
    have : gaussMeasure.real S * (gaussMeasure.real S - 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [eventuallyConst_set']
  rcases h3 with h | h
  · left
    rw [measureReal_eq_zero_iff] at h
    exact ae_eq_empty.2 h
  · right
    refine ae_eq_univ.2 ?_
    rw [prob_compl_eq_zero_iff hS]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h

/-! ## 5. Kuzmin's theorem with a rate -/

/-- **Kuzmin**: for `x` uniform on `(0, 1]`, the law of `gaussMap^[n] x` differs from the Gauss measure by at most
`(5/6)ⁿ log 2` on every measurable set. -/
theorem gauss_kuzmin {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) :
    |(volume.restrict (Ioc (0 : ℝ) 1)).real (gaussMap^[n] ⁻¹' S) - gaussMeasure.real S| ≤
      (5 / 6) ^ n * Real.log 2 := by
  have hl := gauss_log_two_pos
  have hL : Lip (Real.log 2) fun x => (1 + x) * Real.log 2 := by
    intro x _ y _
    rw [← sub_mul, abs_mul, abs_of_pos hl, mul_comm]
    simp
  have hvol : ∀ T : Set ℝ, MeasurableSet T → ∫ x, (1 + x) * Real.log 2 * T.indicator (fun _ => (1 : ℝ)) x
      ∂gaussMeasure = (volume.restrict (Ioc (0 : ℝ) 1)).real T := by
    intro T hT
    rw [gaussMeasure, integral_withDensity_eq_integral_toReal_smul measurable_gaussDensity
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have e : ∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂(volume.restrict (Ioc (0 : ℝ) 1)) =
        (volume.restrict (Ioc (0 : ℝ) 1)).real T := by rw [integral_indicator hT]; simp
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have h1 : 0 < 1 + x := by linarith [hx.1]
    rw [ENNReal.toReal_ofReal (show 0 ≤ gaussDensity x from (one_div_pos.2 (mul_pos h1 hl)).le), smul_eq_mul,
      gaussDensity, ← mul_assoc, one_div_mul_cancel (mul_pos h1 hl).ne', one_mul]
  have hg : Integrable (S.indicator fun _ => (1 : ℝ)) gaussMeasure := (integrable_const _).indicator hS
  have h := gauss_decay hL hg n
  have e0 : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure = gaussMeasure.real S := by
    rw [integral_indicator hS]; simp
  have e1 : ∫ x, |S.indicator (fun _ => (1 : ℝ)) x| ∂gaussMeasure = gaussMeasure.real S := by
    rw [← e0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
  have e2 : ∫ x, (1 + x) * Real.log 2 ∂gaussMeasure = 1 := by
    have := hvol univ MeasurableSet.univ
    simpa using this
  have e3 := hvol _ ((measurable_gaussMap.iterate n) hS)
  rw [e0, e1, e2, one_mul] at h
  have e4 : ∫ x, (1 + x) * Real.log 2 * S.indicator (fun _ => (1 : ℝ)) (gaussMap^[n] x) ∂gaussMeasure =
      (volume.restrict (Ioc (0 : ℝ) 1)).real (gaussMap^[n] ⁻¹' S) := by
    rw [← e3]; rfl
  rw [e4] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)

end RH.GravityLaw.GaussErgodic
