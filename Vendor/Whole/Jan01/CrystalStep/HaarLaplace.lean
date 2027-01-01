import Vendor.Whole.Jan01.CrystalStep.FrameDeriv
import Vendor.Whole.Jan01.CrystalStep.Colours
import Vendor.Whole.Dec29.TwistedTorus.Moving
import Vendor.Whole.Dec29.TwistedTorus.Squares

/-!
# Laplace's method on products of `SU(3)`

* `near_pair`: a pair whose weight is small and whose matrix is near `1` is near the base pair.
* `integral_rt`: an integral over `SU(3)^κ` as one over pairs of vectors.
* **`haar_fixed`**: for a function on `SU(3)^κ` with its only zero at `1`, a sum of squares near it, `∫ e^{−βΦ}` scaled by `(√β)^12 gm β` for each factor tends to the Gaussian integral of its
  first derivatives.
* **`haar_moving`**: the same on one `SU(3)` with a parameter, when the zero moves with the parameter.
* **`gauss_split`**: the Gaussian integral over the pairs is a constant for each factor times the one over the eight colours.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology Metric RH.TwistedTorus
open scoped ComplexConjugate ENNReal Matrix

/-- The entries of an element of `SU(3)`. -/
def en3 (g : SUN 3) : FF := fun i j => (g : Matrix (Fin 3) (Fin 3) ℂ) i j

/-- The entries of `1`. -/
def one3 : FF := fun i j => if i = j then 1 else 0

theorem en3_one : en3 1 = one3 := by funext i j; show (1 : Matrix (Fin 3) (Fin 3) ℂ) i j = _; rw [Matrix.one_apply]; rfl

theorem continuous_en3 : Continuous en3 := continuous_subtype_val

theorem en3_rt {x : Pr} (h : Good x) : en3 (rt x) = ff x := by funext i j; show ((rt x : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) i j = _; rw [coe_rt h]; rfl

theorem ff_x0 : ff x0 = one3 := by funext i j; show fm x0 i j = _; rw [fm_x0, Matrix.one_apply]; rfl

theorem isEmbedding_en3 : Topology.IsEmbedding en3 := Topology.IsEmbedding.subtypeVal

/-- The group element depends continuously on the pair near the base pair. -/
theorem rt_tendsto : Tendsto rt (𝓝 x0) (𝓝 1) := by
  rw [isEmbedding_en3.tendsto_nhds_iff, en3_one, ← ff_x0]
  have h : Tendsto (fun x => en3 (rt x)) (𝓝 x0) (𝓝 (en3 (rt x0))) := (cd_ff.continuousAt).congr (near_good.mono fun x hx => (en3_rt hx).symm)
  rw [rt_x0, en3_one, ← ff_x0] at h
  exact h

/-- The pair from what the weight sees and the matrix. -/
def rb (p : (Fin 4 → ℝ) × FF) : Pr :=
  (fun i => ((p.1 0 : ℝ) + 1) * p.2 i 0, fun i => ((p.1 2 : ℝ) + (p.1 3 : ℝ) * Complex.I) * p.2 i 0 + ((p.1 1 : ℝ) + 1) * p.2 i 1)

theorem continuous_rb : Continuous rb := by unfold rb; fun_prop

theorem rb_zero : rb (0, one3) = x0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [rb, one3, x0]

theorem good_of_wq {x : Pr} (h : wq x < 1 / 2) : Good x := by
  have h1 : ∀ k, wc x k ^ 2 < 1 := fun k => by
    have := Finset.single_le_sum (f := fun k => wc x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    unfold wq at h; linarith
  constructor
  · intro h0
    have := h1 0
    simp only [wc, Matrix.cons_val, h0, sqrt_zero] at this
    norm_num at this
  · intro h0
    have := h1 1
    simp only [wc, Matrix.cons_val, h0, sqrt_zero] at this
    norm_num at this

/-- **A pair with small weight and matrix near `1` is near the base pair.** -/
theorem near_pair {U : Set Pr} (hU : U ∈ 𝓝 x0) : ∃ δ : ℝ, 0 < δ ∧ ∃ O ∈ 𝓝 (1 : SUN 3), ∀ x, wq x < δ → rt x ∈ O → x ∈ U := by
  have h1 : rb ⁻¹' U ∈ 𝓝 ((0 : Fin 4 → ℝ), one3) := continuous_rb.continuousAt.preimage_mem_nhds (by rwa [rb_zero])
  rw [nhds_prod_eq] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨min (1 / 2) (1 / 2 * ε ^ 2), by positivity, en3 ⁻¹' B, continuous_en3.continuousAt.preimage_mem_nhds (by rwa [en3_one]), fun x hx hO => ?_⟩
  have hg := good_of_wq (hx.trans_le (min_le_left _ _))
  have hw : wc x ∈ A := hεA (by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    intro k
    have h2 := Finset.single_le_sum (f := fun k => wc x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h3 := hx.trans_le (min_le_right _ _)
    unfold wq at h3
    rw [Real.norm_eq_abs]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le)
  have hx' : rb (wc x, ff x) = x := Prod.ext (funext fun i => (rebuild hg i).1.symm) (funext fun i => (rebuild hg i).2.symm)
  have : (wc x, ff x) ∈ rb ⁻¹' U := hAB ⟨hw, by rw [← en3_rt hg]; exact hO⟩
  rw [← hx']; exact this

/-! ## Products -/

variable {κ : Type} [Fintype κ]

instance : BorelSpace Pr := Prod.borelSpace
instance : BorelSpace (κ → Pr) := Pi.borelSpace
instance : (volume : Measure (κ → Pr)).IsAddHaarMeasure := by
  have : ProperSpace Pr := FiniteDimensional.proper_real Pr
  have : SecondCountableTopology Pr := secondCountable_of_proper
  have : SigmaFinite (volume : Measure Pr) := inferInstanceAs (SigmaFinite ((volume : Measure V3).prod (volume : Measure V3)))
  rw [volume_pi]; infer_instance

/-- A field from pairs. -/
def rtK (x : κ → Pr) : κ → SUN 3 := fun i => rt (x i)

theorem measurable_rtK : Measurable (rtK (κ := κ)) := measurable_pi_lambda _ fun i => measurable_rt.comp (measurable_pi_apply i)

/-- Haar measure on `SU(3)^κ`. -/
abbrev hK (κ : Type) [Fintype κ] : Measure (κ → SUN 3) := Measure.pi fun _ : κ => sunHaar 3

theorem prod_wt (β : ℝ) (x : κ → Pr) : ∏ i, wt β (x i) = exp (-(β * ∑ i, wq (x i))) := by
  simp only [wt, ← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- **An integral over `SU(3)^κ` as one over pairs of vectors.** -/
theorem integral_rt {β : ℝ} (hβ : 0 < β) {F : (κ → SUN 3) → ℝ} (hF : Measurable F) :
    ∫ x : κ → Pr, (∏ i, wt β (x i)) * F (rtK x) = gm β ^ Fintype.card κ * ∫ g, F g ∂hK κ := by
  have := isFinite_rad hβ
  have hD : Measurable fun x => ENNReal.ofReal (wt β x) := (measurable_wt β).ennreal_ofReal
  have hsf : IsFiniteMeasure ((volume : Measure Pr).withDensity fun x => ENNReal.ofReal (wt β x)) := isFinite_rad hβ
  have h1 : Measure.pi (fun _ : κ => rad β) = (volume : Measure (κ → Pr)).withDensity fun x => ENNReal.ofReal (∏ i, wt β (x i)) := by
    unfold rad
    rw [pi_dens volume hD]
    simp only [ENNReal.ofReal_prod_of_nonneg fun i _ => (wt_pos β _).le]
    rfl
  have h2 := pi_map_smul (κ := κ) measurable_rt (map_rad hβ)
  have h3 : ∫ g, F g ∂((Measure.pi fun _ : κ => rad β).map rtK) = ∫ x, F (rtK x) ∂Measure.pi fun _ : κ => rad β :=
    integral_map measurable_rtK.aemeasurable hF.aestronglyMeasurable
  have hw : Measurable fun x : κ → Pr => ∏ i, wt β (x i) := Finset.measurable_fun_prod _ fun i _ => (measurable_wt β).comp (measurable_pi_apply i)
  rw [show (Measure.pi fun _ : κ => rad β).map rtK = _ from h2, h1, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (gm_pos hβ).le, smul_eq_mul] at h3
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (wt_pos β _).le)]

/-- The function on pairs. -/
def fP (Φ : (κ → SUN 3) → ℝ) (x : κ → Pr) : ℝ := Φ (rtK x) + ∑ i, wq (x i)

theorem integral_fP {Φ : (κ → SUN 3) → ℝ} (hΦ : Measurable Φ) {β : ℝ} (hβ : 0 < β) :
    ∫ x, exp (-(β * fP Φ x)) = gm β ^ Fintype.card κ * ∫ u, exp (-(β * Φ u)) ∂hK κ := by
  rw [← integral_rt hβ (by fun_prop : Measurable fun u => exp (-(β * Φ u)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show exp _ = (∏ i, wt β (x i)) * exp _
  rw [prod_wt, ← exp_add]; congr 1; unfold fP; ring

theorem measurable_fP {Φ : (κ → SUN 3) → ℝ} (hΦ : Measurable Φ) : Measurable (fP Φ) :=
  (hΦ.comp measurable_rtK).add (Finset.measurable_fun_sum _ fun i _ => measurable_wq.comp (measurable_pi_apply i))

theorem integrable_wtK : Integrable fun x : κ → Pr => exp (-∑ i, wq (x i)) := by
  have h : ∀ x : κ → Pr, exp (-∑ i, wq (x i)) = ∏ i, wt 1 (x i) := fun x => by rw [prod_wt, one_mul]
  simp only [h]
  exact Integrable.fintype_prod (f := fun (_ : κ) v => wt 1 v) fun _ => integrable_wt one_pos

theorem integrable_fP {Φ : (κ → SUN 3) → ℝ} (hΦ : Measurable Φ) (h0 : ∀ u, 0 ≤ Φ u) : Integrable fun x : κ → Pr => exp (-fP Φ x) :=
  integrable_wtK.mono' (by have := measurable_fP hΦ; fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]; unfold fP; linarith [h0 (rtK x)])

theorem fP_nonneg {Φ : (κ → SUN 3) → ℝ} (h0 : ∀ u, 0 ≤ Φ u) (x : κ → Pr) : 0 ≤ fP Φ x := add_nonneg (h0 _) (Finset.sum_nonneg fun _ _ => wq_nonneg _)

/-- Away from the base pairs the function on pairs is bounded below, when the one on the group is away from `1`. -/
theorem fP_tail {r : ℝ} (hr : 0 < r) : ∃ δ : ℝ, 0 < δ ∧ ∃ O ∈ 𝓝 (1 : κ → SUN 3), ∀ (Φ : (κ → SUN 3) → ℝ) (c : ℝ), (∀ u, 0 ≤ Φ u) → (∀ u ∉ O, c ≤ Φ u) →
    ∀ x : κ → Pr, r ≤ dist x (fun _ => x0) → min c δ ≤ fP Φ x := by
  obtain ⟨δ, hδ, O, hO, h⟩ := near_pair (ball_mem_nhds x0 hr)
  refine ⟨δ, hδ, Set.pi Set.univ fun _ => O, set_pi_mem_nhds Set.finite_univ fun _ _ => hO, fun Φ c h0 hc x hx => ?_⟩
  have hex : ∃ i, x i ∉ ball x0 r := by
    by_contra hcon
    push Not at hcon
    exact absurd ((dist_pi_lt_iff hr).2 fun i => mem_ball.1 (hcon i)) (not_lt.2 hx)
  obtain ⟨i, hi⟩ := hex
  have hsum : wq (x i) ≤ ∑ i, wq (x i) := Finset.single_le_sum (f := fun i => wq (x i)) (fun _ _ => wq_nonneg _) (Finset.mem_univ i)
  by_cases hw : wq (x i) < δ
  · have h1 : rtK x ∉ Set.pi Set.univ fun _ : κ => O := fun hm => hi (h (x i) hw (hm i trivial))
    have := hc _ h1
    unfold fP
    exact (min_le_left _ _).trans (this.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => wq_nonneg _)))
  · unfold fP
    exact (min_le_right _ _).trans ((not_lt.1 hw).trans (hsum.trans (le_add_of_nonneg_left (h0 _))))

/-! ## One zero -/

/-- The entries of a field. -/
def enK (u : κ → SUN 3) : κ → FF := fun i => en3 (u i)
def ffK (x : κ → Pr) : κ → FF := fun i => ff (x i)
def x0K : κ → Pr := fun _ => x0

/-- The derivative of the entries of a field. -/
def DFK : (κ → Pr) →L[ℝ] (κ → FF) := ContinuousLinearMap.pi fun i => DF.comp (ContinuousLinearMap.proj i)

theorem strict_ffK : HasStrictFDerivAt (ffK (κ := κ)) DFK x0K :=
  hasStrictFDerivAt_pi.2 fun i => strict_ff.comp (x0K : κ → Pr) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => Pr) i).hasStrictFDerivAt

variable {ι : Type} [Fintype ι]

/-- All the squares: those of the function, and the weight's. -/
def F1 (F : (κ → FF) → ι → ℂ) (x : κ → Pr) : ι ⊕ (κ × Fin 4) → ℂ := Sum.elim (F (ffK x)) fun p => ((wc (x p.1) p.2 : ℝ) : ℂ)

def L1 (LF : (κ → FF) →L[ℝ] (ι → ℂ)) : (κ → Pr) →L[ℝ] (ι ⊕ (κ × Fin 4) → ℂ) :=
  ContinuousLinearMap.pi (Sum.rec (fun k => (ContinuousLinearMap.proj k).comp (LF.comp DFK))
    fun p => Complex.ofRealCLM.comp ((ContinuousLinearMap.proj p.2).comp (DW.comp (ContinuousLinearMap.proj p.1))))

theorem L1_inl (LF : (κ → FF) →L[ℝ] (ι → ℂ)) (h : κ → Pr) (k : ι) : L1 LF h (Sum.inl k) = LF (fun i => DF (h i)) k := rfl
theorem L1_inr (LF : (κ → FF) →L[ℝ] (ι → ℂ)) (h : κ → Pr) (p : κ × Fin 4) : L1 LF h (Sum.inr p) = ((DW (h p.1) p.2 : ℝ) : ℂ) := rfl

theorem strict_F1 {F : (κ → FF) → ι → ℂ} {LF : (κ → FF) →L[ℝ] (ι → ℂ)} (hF : HasStrictFDerivAt F LF fun _ => one3) : HasStrictFDerivAt (F1 F) (L1 LF) x0K := by
  have h0 : (ffK (x0K : κ → Pr)) = fun _ => one3 := funext fun _ => ff_x0
  refine hasStrictFDerivAt_pi.2 fun k => ?_
  rcases k with k | p
  · have h1 : HasStrictFDerivAt (fun x : κ → Pr => F (ffK x)) (LF.comp DFK) x0K := by
      have hF' : HasStrictFDerivAt F LF (ffK (x0K : κ → Pr)) := by rw [h0]; exact hF
      exact hF'.comp x0K strict_ffK
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) k).hasStrictFDerivAt.comp x0K h1
  · have h1 : HasStrictFDerivAt (fun x : κ → Pr => wc (x p.1)) (DW.comp (ContinuousLinearMap.proj p.1)) x0K :=
      strict_wc.comp (x0K : κ → Pr) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => Pr) p.1).hasStrictFDerivAt
    exact Complex.ofRealCLM.hasStrictFDerivAt.comp x0K ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) p.2).hasStrictFDerivAt.comp x0K h1)

theorem sum_F1 (F : (κ → FF) → ι → ℂ) (x : κ → Pr) : 1 / 2 * ∑ k, ‖F1 F x k‖ ^ 2 = 1 / 2 * ∑ k, ‖F (ffK x) k‖ ^ 2 + ∑ i, wq (x i) := by
  rw [Fintype.sum_sum_type, mul_add]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wq
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  show ‖((wc (x i) k : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The quadratic form of the first derivatives. -/
def Q1 (LF : (κ → FF) →L[ℝ] (ι → ℂ)) (h : κ → Pr) : ℝ := 1 / 2 * ∑ k, ‖L1 LF h k‖ ^ 2

theorem L1_inj {LF : (κ → FF) →L[ℝ] (ι → ℂ)} (hL : ∀ ξ : κ → Col, (LF fun i => io (ξ i)) = 0 → ξ = 0) : Function.Injective (L1 LF) := by
  refine (injective_iff_map_eq_zero _).2 fun h h0 => ?_
  have h1 : ∀ i, DW (h i) = 0 := fun i => funext fun k => by
    have h1 := congrFun h0 (Sum.inr (i, k)); rw [L1_inr] at h1; exact Complex.ofReal_eq_zero.1 h1
  have h2 : ∀ i, io (pr (DF (h i))) = DF (h i) := fun i => io_pr (DF_skew (h i)) (DF_trace (h i))
  have h3 : (LF fun i => io (pr (DF (h i)))) = 0 := funext fun k => by
    simp only [h2]; have := congrFun h0 (Sum.inl k); rwa [L1_inl] at this
  have h4 := hL _ h3
  funext i
  refine split_inj ?_ (h1 i)
  rw [← h2 i, show pr (DF (h i)) = 0 from congrFun h4 i, map_zero]

theorem card_pairs : Module.finrank ℝ (κ → Pr) = 12 * Fintype.card κ := by
  have h3 : Module.finrank ℝ V3 = 6 := by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Module.finrank_prod, h3, Finset.card_univ, smul_eq_mul]; ring

/-- **Laplace's method on `SU(3)^κ`** at a single zero. -/
theorem haar_fixed {Φ : (κ → SUN 3) → ℝ} (hΦ : Continuous Φ) (h0 : ∀ u, 0 ≤ Φ u) (hz : ∀ u, Φ u = 0 → u = 1)
    {F : (κ → FF) → ι → ℂ} {LF : (κ → FF) →L[ℝ] (ι → ℂ)} (hF : HasStrictFDerivAt F LF fun _ => one3) (hF0 : F (fun _ => one3) = 0)
    (hs : ∀ᶠ u in 𝓝 (1 : κ → SUN 3), Φ u = 1 / 2 * ∑ k, ‖F (enK u) k‖ ^ 2) (hL : ∀ ξ : κ → Col, (LF fun i => io (ξ i)) = 0 → ξ = 0) :
    Tendsto (fun β => ((√β) ^ 12 * gm β) ^ Fintype.card κ * ∫ u, exp (-(β * Φ u)) ∂hK κ) atTop (𝓝 (∫ h, exp (-Q1 LF h))) := by
  classical
  have hq : QForm (Q1 LF) := qform_of_inj (L1 LF) (L1_inj hL)
  have hF10 : F1 F x0K = 0 := by
    funext k
    rcases k with k | p
    · show F (ffK x0K) k = 0
      rw [show ffK (x0K : κ → Pr) = fun _ => one3 from funext fun _ => ff_x0, hF0]; rfl
    · show ((wc x0 p.2 : ℝ) : ℂ) = 0
      rw [wc_x0]; simp
  have h := laplace (volume : Measure (κ → Pr)) (P := Unit) (l := ⊤) (f := fun _ => fP Φ) (q := Q1 LF) hq {x0K} (fun _ => measurable_fP hΦ.measurable) (fun _ => fP_nonneg h0)
    (C := ∫ x, exp (-fP Φ x)) (fun _ => integrable_fP hΦ.measurable h0) (fun _ => le_rfl) ?_ ?_
  · rw [Finset.card_singleton, Nat.cast_one, one_mul, card_pairs] at h
    have h2 := h.comp (tendsto_id.prodMk (tendsto_top : Tendsto (fun _ : ℝ => ()) atTop ⊤))
    refine h2.congr' ((eventually_gt_atTop 0).mono fun β hβ => ?_)
    simp only [Function.comp_apply, id]
    rw [integral_fP hΦ.measurable hβ, mul_pow, ← pow_mul, mul_assoc]
  · intro η hη
    obtain ⟨c, hc, hl⟩ := hq.low
    set C : ℝ := Fintype.card (ι ⊕ (κ × Fin 4)) * (‖L1 LF‖ + 1) / c with hC
    have hC0 : 0 ≤ C := by positivity
    set η₁ := min 1 (η / (C + 1)) with hη₁
    have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
    obtain ⟨r₁, hr₁, h1⟩ := fixed_zero (strict_F1 hF) hF10 hη₁0
    have hgood : ∀ᶠ x : κ → Pr in 𝓝 x0K, ∀ i, Good (x i) := eventually_all.2 fun i => ((continuous_apply i).tendsto (x0K : κ → Pr)).eventually near_good
    have hrt : Tendsto (rtK (κ := κ)) (𝓝 x0K) (𝓝 1) := tendsto_pi_nhds.2 fun i => rt_tendsto.comp ((continuous_apply i).tendsto (x0K : κ → Pr))
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hgood.and (hrt.eventually hs))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr => Eventually.of_forall fun _ c' hc' => ?_⟩
    rw [Finset.mem_singleton] at hc'
    subst hc'
    refine ⟨x0K, by rw [sub_self, norm_zero]; linarith, fun x hx => ?_⟩
    have hw1 := h1 x (ball_subset_ball (hρr.trans (min_le_left _ _)) hx)
    obtain ⟨hw2, hw3⟩ := h2 x (ball_subset_ball (hρr.trans (min_le_right _ _)) hx)
    have hen : enK (rtK x) = ffK x := funext fun i => en3_rt (hw2 i)
    have e : fP Φ x = 1 / 2 * ∑ k, ‖F1 F x k‖ ^ 2 := by rw [sum_F1]; unfold fP; rw [hw3, hen]
    rw [e]
    have h3 := local_of_deriv (F := F1 F) (L := L1 LF) (q := Q1 LF) hc (fun _ => rfl) hl hη₁0.le (min_le_left _ _) hw1
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hq.nonneg _))
    calc η₁ * C ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
      _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · intro r hr
    obtain ⟨δ, hδ, O, hO, ht⟩ := fP_tail (κ := κ) hr
    obtain ⟨O', hO', hO'o, h1O⟩ := mem_nhds_iff.1 hO
    obtain ⟨κ₀, hκ₀, hk⟩ : ∃ c : ℝ, 0 < c ∧ ∀ u ∉ O, c ≤ Φ u := by
      by_cases hne : (O'ᶜ).Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := hO'o.isClosed_compl.isCompact.exists_isMinOn hne hΦ.continuousOn
        exact ⟨Φ u₀, lt_of_le_of_ne (h0 u₀) fun h => hu₀ (by rw [hz u₀ h.symm]; exact h1O), fun u hu => hmin fun h => hu (hO' h)⟩
      · exact ⟨1, one_pos, fun u hu => absurd ⟨u, fun h => hu (hO' h)⟩ hne⟩
    exact ⟨min κ₀ δ, lt_min hκ₀ hδ, Eventually.of_forall fun _ x hx => ht Φ κ₀ h0 hk x (hx x0K (Finset.mem_singleton_self _))⟩

/-- **Near `1` the squares vanish only at `1`.** -/
theorem zero_near {F : (κ → FF) → ι → ℂ} {LF : (κ → FF) →L[ℝ] (ι → ℂ)} (hF : HasStrictFDerivAt F LF fun _ => one3) (hF0 : F (fun _ => one3) = 0)
    (hL : ∀ ξ : κ → Col, (LF fun i => io (ξ i)) = 0 → ξ = 0) : ∃ O ∈ 𝓝 (1 : κ → SUN 3), ∀ u ∈ O, F (enK u) = 0 → u = 1 := by
  have hF10 : F1 F x0K = 0 := by
    funext k
    rcases k with k | p
    · show F (ffK x0K) k = 0
      rw [show ffK (x0K : κ → Pr) = fun _ => one3 from funext fun _ => ff_x0, hF0]; rfl
    · show ((wc x0 p.2 : ℝ) : ℂ) = 0
      rw [wc_x0]; simp
  obtain ⟨K, hK, hA⟩ := (L1 LF : (κ → Pr) →ₗ[ℝ] (ι ⊕ (κ × Fin 4) → ℂ)).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (L1_inj hL))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨r, hr, hu⟩ := zero_unique (strict_F1 hF) hF10 (inv_pos.2 hK') fun h => by
    rw [inv_mul_le_iff₀ hK']; simpa using hA.le_mul_dist h 0
  -- the columns of a matrix of `SU(3)` are a pair with that matrix
  have hsec : ∀ x : Pr, ∀ g : SUN 3, x = mv2 g x0 → rt x = g ∧ wc x = 0 ∧ Good x := fun x g hx => by
    have hg : Good x := by rw [hx]; exact (good_mv2 g x0).2 good_x0
    exact ⟨by rw [hx, rt_mv2 g good_x0, rt_x0, mul_one], by rw [hx, wc_mv2, wc_x0], hg⟩
  have hcol : Continuous fun u : κ → SUN 3 => (fun i => mv2 (u i) x0 : κ → Pr) := by
    unfold mv2
    have h1 : ∀ i, Continuous fun u : κ → SUN 3 => ((u i : SUN 3) : Matrix (Fin 3) (Fin 3) ℂ) := fun i => continuous_subtype_val.comp (continuous_apply i)
    exact continuous_pi fun i => ((h1 i).matrix_mulVec continuous_const).prodMk ((h1 i).matrix_mulVec continuous_const)
  have hone : (fun i => mv2 ((1 : κ → SUN 3) i) x0 : κ → Pr) = x0K := funext fun i => by
    show ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x0.1, (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x0.2) = x0
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
  refine ⟨_, hcol.continuousAt.preimage_mem_nhds (by rw [hone]; exact closedBall_mem_nhds _ hr), fun u hu1 hu0 => ?_⟩
  have hx : ∀ i, rt (mv2 (u i) x0) = u i ∧ wc (mv2 (u i) x0) = 0 ∧ Good (mv2 (u i) x0) := fun i => hsec _ _ rfl
  have hff : ffK (fun i => mv2 (u i) x0) = enK u := funext fun i => by show ff _ = en3 (u i); rw [← en3_rt (hx i).2.2, (hx i).1]
  have h1 := hu (fun i => mv2 (u i) x0) (mem_closedBall_iff_norm.1 hu1) (by
    funext k
    rcases k with k | p
    · show F (ffK _) k = 0; rw [hff, hu0]; rfl
    · show ((wc (mv2 (u p.1) x0) p.2 : ℝ) : ℂ) = 0; rw [(hx p.1).2.1]; simp)
  funext i
  have h2 := congrFun h1 i
  rw [← (hx i).1, show mv2 (u i) x0 = x0 from h2, rt_x0]; rfl

end RH.CrystalStep
