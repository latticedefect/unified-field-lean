import Vendor.Whole.Jan01.CrystalStep.HaarLaplace
import Vendor.Whole.Dec29.TwistedTorus.Gauss
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace's method on one `SU(3)` with a zero that moves, and the Gaussian integral in the eight colours

* **`haar_moving`**: `haar_fixed` on one `SU(3)`, uniformly in a parameter, when the function is half the sum of the squares of eight real functions and its zero moves with the parameter.
* **`gauss_split`**: a Gaussian integral over pairs of vectors, in the first derivatives, is `cS` for each factor times the integral over the eight colours.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology Metric RH.TwistedTorus
open scoped ComplexConjugate ENNReal

/-- The eight real parts of the colours. -/
abbrev I8 := Fin 4 × Fin 2

/-! ## One group element with a parameter -/

theorem integral_rt1 {β : ℝ} (hβ : 0 < β) {F : SUN 3 → ℝ} (hF : Measurable F) : ∫ x : Pr, wt β x * F (rt x) = gm β * ∫ g, F g ∂sunHaar 3 := by
  have hD : Measurable fun x => ENNReal.ofReal (wt β x) := (measurable_wt β).ennreal_ofReal
  have h3 : ∫ g, F g ∂((rad β).map rt) = ∫ x, F (rt x) ∂rad β := integral_map measurable_rt.aemeasurable hF.aestronglyMeasurable
  rw [map_rad hβ, integral_smul_measure, rad, integral_withDensity_eq_integral_toReal_smul hD (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (gm_pos hβ).le, smul_eq_mul] at h3
  rw [h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (wt_pos β x).le]

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The twelve squares of one pair. -/
def F0 (F : FF × Q → I8 → ℝ) (z : Pr × Q) : I8 ⊕ Fin 4 → ℝ := Sum.elim (F (ff z.1, z.2)) (wc z.1)

def L0' (LF : FF × Q →L[ℝ] (I8 → ℝ)) : Pr × Q →L[ℝ] (I8 ⊕ Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (Sum.rec (fun k => (ContinuousLinearMap.proj k).comp (LF.comp ((DF.comp (ContinuousLinearMap.fst ℝ Pr Q)).prod (ContinuousLinearMap.snd ℝ Pr Q))))
    fun k => (ContinuousLinearMap.proj k).comp (DW.comp (ContinuousLinearMap.fst ℝ Pr Q)))

def L0 (LF : FF × Q →L[ℝ] (I8 → ℝ)) : Pr →L[ℝ] (I8 ⊕ Fin 4 → ℝ) := (L0' LF).comp (ContinuousLinearMap.inl ℝ Pr Q)

theorem L0_inl (LF : FF × Q →L[ℝ] (I8 → ℝ)) (h : Pr) (k : I8) : L0 LF h (Sum.inl k) = LF (DF h, 0) k := rfl
theorem L0_inr (LF : FF × Q →L[ℝ] (I8 → ℝ)) (h : Pr) (k : Fin 4) : L0 LF h (Sum.inr k) = DW h k := rfl

theorem strict_F0 {F : FF × Q → I8 → ℝ} {LF : FF × Q →L[ℝ] (I8 → ℝ)} {q₀ : Q} (hF : HasStrictFDerivAt F LF (one3, q₀)) : HasStrictFDerivAt (F0 F) (L0' LF) (x0, q₀) := by
  have hp : HasStrictFDerivAt (fun z : Pr × Q => z.1) (ContinuousLinearMap.fst ℝ Pr Q) (x0, q₀) := hasStrictFDerivAt_fst
  have h1 : HasStrictFDerivAt (fun z : Pr × Q => (ff z.1, z.2)) ((DF.comp (ContinuousLinearMap.fst ℝ Pr Q)).prod (ContinuousLinearMap.snd ℝ Pr Q)) (x0, q₀) :=
    (strict_ff.comp (x0, q₀) hp).prodMk hasStrictFDerivAt_snd
  have hF' : HasStrictFDerivAt F LF (ff x0, q₀) := by rw [ff_x0]; exact hF
  have h2 := hF'.comp (x0, q₀) h1
  have h3 := strict_wc.comp (x0, q₀) hp
  refine hasStrictFDerivAt_pi.2 fun k => ?_
  rcases k with k | k
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I8 => ℝ) k).hasStrictFDerivAt.comp (x0, q₀) h2
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasStrictFDerivAt.comp (x0, q₀) h3

theorem L0_bij {LF : FF × Q →L[ℝ] (I8 → ℝ)} (hL : ∀ ξ : Col, LF (io ξ, 0) = 0 → ξ = 0) : Function.Bijective (L0 LF) := by
  have hinj : Function.Injective (L0 LF) := by
    refine (injective_iff_map_eq_zero _).2 fun h h0 => ?_
    have h1 : DW h = 0 := funext fun k => by have := congrFun h0 (Sum.inr k); rwa [L0_inr] at this
    have h2 : io (pr (DF h)) = DF h := io_pr (DF_skew h) (DF_trace h)
    have h3 : LF (io (pr (DF h)), 0) = 0 := funext fun k => by rw [h2]; have := congrFun h0 (Sum.inl k); rwa [L0_inl] at this
    exact split_inj (by rw [← h2, hL _ h3, map_zero]) h1
  have hd : Module.finrank ℝ Pr = Module.finrank ℝ (I8 ⊕ Fin 4 → ℝ) := by
    have h3 : Module.finrank ℝ V3 = 6 := by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
    rw [Module.finrank_prod, h3, Module.finrank_fintype_fun_eq_card]; rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L0 LF : Pr →ₗ[ℝ] _)) hd).1 hinj⟩

/-- The quadratic form of the first derivatives. -/
def Q0 (LF : FF × Q →L[ℝ] (I8 → ℝ)) (h : Pr) : ℝ := 1 / 2 * ∑ k, ‖L0 LF h k‖ ^ 2

/-- **Laplace's method on one `SU(3)` with a zero that moves with a parameter.** -/
theorem haar_moving {P : Type} [TopologicalSpace P] {p₀ : P} {m : P → Q} (hm : ContinuousAt m p₀) {Φ : P → SUN 3 → ℝ} (hΦ : ∀ p, Measurable (Φ p)) (h0 : ∀ p u, 0 ≤ Φ p u)
    {F : FF × Q → I8 → ℝ} {LF : FF × Q →L[ℝ] (I8 → ℝ)} (hF : HasStrictFDerivAt F LF (one3, m p₀)) (hF0 : F (one3, m p₀) = 0)
    (hs : ∀ᶠ z : P × SUN 3 in 𝓝 p₀ ×ˢ 𝓝 1, Φ z.1 z.2 = 1 / 2 * ∑ k, F (en3 z.2, m z.1) k ^ 2) (hL : ∀ ξ : Col, LF (io ξ, 0) = 0 → ξ = 0)
    (ht : ∀ O ∈ 𝓝 (1 : SUN 3), ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝 p₀, ∀ u ∉ O, c ≤ Φ p u) :
    Tendsto (fun z : ℝ × P => (√z.1) ^ 12 * gm z.1 * ∫ u, exp (-(z.1 * Φ z.2 u)) ∂sunHaar 3) (atTop ×ˢ 𝓝 p₀) (𝓝 (∫ h, exp (-Q0 LF h))) := by
  classical
  have hb := L0_bij hL
  have hq : QForm (Q0 LF) := qform_of_inj (L0 LF) hb.1
  have hF10 : F0 F (x0, m p₀) = 0 := by
    funext k
    rcases k with k | k
    · show F (ff x0, m p₀) k = 0; rw [ff_x0, hF0]; rfl
    · show wc x0 k = 0; rw [wc_x0]; rfl
  set f : P → Pr → ℝ := fun p x => Φ p (rt x) + wq x with hf
  have hfm : ∀ p, Measurable (f p) := fun p => ((hΦ p).comp measurable_rt).add measurable_wq
  have hlow : ∀ p x, wq x ≤ f p x := fun p x => le_add_of_nonneg_left (h0 p _)
  have hw1 : Integrable fun x => exp (-wq x) := by have := integrable_wt one_pos; unfold wt at this; simpa using this
  have hint : ∀ p, Integrable fun x => exp (-f p x) := fun p => hw1.mono' (by have := hfm p; fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]; exact hlow p x)
  have h := laplace (volume : Measure Pr) (P := P) (l := 𝓝 p₀) (f := f) (q := Q0 LF) hq {x0} hfm (fun p x => (wq_nonneg x).trans (hlow p x))
    (C := ∫ x, exp (-wq x)) hint (fun p => integral_mono (hint p) hw1 fun x => exp_le_exp.2 (neg_le_neg (hlow p x))) ?_ ?_
  · have h3 : Module.finrank ℝ V3 = 6 := by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
    rw [Finset.card_singleton, Nat.cast_one, one_mul, Module.finrank_prod, h3] at h
    refine h.congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 p₀)] with z hz
    have hi := integral_rt1 hz (F := fun u => exp (-(z.1 * Φ z.2 u))) (by have := hΦ z.2; fun_prop)
    rw [mul_assoc, ← hi]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show exp _ = exp _ * exp _
    rw [← exp_add]; congr 1; simp only [hf]; ring
  · intro η hη
    obtain ⟨c, hc, hl⟩ := hq.low
    set C : ℝ := Fintype.card (I8 ⊕ Fin 4) * (‖L0 LF‖ + 1) / c with hC
    have hC0 : 0 ≤ C := by positivity
    set η₁ := min 1 (η / (C + 1)) with hη₁
    have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
    obtain ⟨r₁, hr₁, h1⟩ := moving_zero (strict_F0 hF) (L := L0 LF) (fun h => rfl) hF10 hb hη₁0
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hs
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (near_good.and (rt_tendsto.eventually hB))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ hρr => ?_⟩
    filter_upwards [hm.eventually (h1 ρ hρ (hρr.trans (min_le_left _ _))), hA] with p hp1 hp2
    obtain ⟨ξ, hξ1, -, hξ3⟩ := hp1
    intro c' hc'
    rw [Finset.mem_singleton] at hc'
    subst hc'
    refine ⟨ξ, hξ1, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := h2 x (ball_subset_ball (hρr.trans (min_le_right _ _)) hx)
    have e1 : Φ p (rt x) = 1 / 2 * ∑ k, F (en3 (rt x), m p) k ^ 2 := hAB (Set.mk_mem_prod hp2 hx2)
    have e : f p x = 1 / 2 * ∑ k, ‖F0 F (x, m p) k‖ ^ 2 := by
      rw [Fintype.sum_sum_type, mul_add]
      show Φ p (rt x) + wq x = _
      rw [e1, en3_rt hx1]
      unfold wq
      congr 2
      · exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
      · exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [e]
    have h3 := local_of_deriv (F := fun y => F0 F (y, m p)) (L := L0 LF) (q := Q0 LF) hc (fun _ => rfl) hl hη₁0.le (min_le_left _ _) (hξ3 x hx)
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hq.nonneg _))
    calc η₁ * C ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
      _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · intro r hr
    obtain ⟨δ, hδ, O, hO, hn⟩ := near_pair (ball_mem_nhds x0 hr)
    obtain ⟨c, hc, hce⟩ := ht O hO
    refine ⟨min c δ, lt_min hc hδ, hce.mono fun p hp x hx => ?_⟩
    have hx' : x ∉ ball x0 r := fun h => absurd (hx x0 (Finset.mem_singleton_self _)) (not_le.2 (mem_ball.1 h))
    by_cases hw : wq x < δ
    · exact (min_le_left _ _).trans ((hp _ fun h => hx' (hn x hw h)).trans (le_add_of_nonneg_right (wq_nonneg x)))
    · exact (min_le_right _ _).trans ((not_lt.1 hw).trans (hlow p x))

/-! ## The Gaussian integral in the eight colours -/

abbrev R4 := Fin 4 → ℝ

/-- A pair as its eight colours and what the weight sees, to first order. -/
def sp : Pr →L[ℝ] Col × R4 := (pr.comp DF).prod DW

theorem sp_inj : Function.Injective sp := by
  refine (injective_iff_map_eq_zero _).2 fun h h0 => ?_
  have h1 : pr (DF h) = 0 := congrArg Prod.fst h0
  have h2 : DW h = 0 := congrArg Prod.snd h0
  exact split_inj (by rw [← io_pr (DF_skew h) (DF_trace h), h1, map_zero]) h2

def spE : Pr ≃L[ℝ] Col × R4 := (LinearEquiv.ofInjectiveOfFinrankEq (sp : Pr →ₗ[ℝ] Col × R4) sp_inj (by
  have h3 : Module.finrank ℝ V3 = 6 := by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
  have h4 : Module.finrank ℝ Col = 8 := by rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
  rw [Module.finrank_prod, Module.finrank_prod, h3, h4, Module.finrank_fintype_fun_eq_card]; rfl)).toContinuousLinearEquiv

theorem spE_apply (h : Pr) : spE h = (pr (DF h), DW h) := rfl

instance : (volume : Measure (Col × R4)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Col) (volume : Measure R4)

/-- The change of volume, one pair. -/
theorem exists_jac : ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ (volume : Measure Pr).map spE = a • (volume : Measure (Col × R4)) := by
  have hh : ((volume : Measure Pr).map spE).IsAddHaarMeasure := spE.isAddHaarMeasure_map volume
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure Pr).map spE) (volume : Measure (Col × R4)), ?_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
  exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

def jac : ℝ≥0∞ := exists_jac.choose

theorem map_spE : (volume : Measure Pr).map spE = jac • (volume : Measure (Col × R4)) := exists_jac.choose_spec.2.2

theorem jac_pos : 0 < jac.toReal := ENNReal.toReal_pos exists_jac.choose_spec.1 exists_jac.choose_spec.2.1

/-- The constant of one factor. -/
def cS : ℝ := jac.toReal * ∫ t : R4, exp (-(1 / 2 * ∑ k, t k ^ 2))

theorem cS_pos : 0 < cS := by
  refine mul_pos jac_pos ?_
  rw [gauss_one]; positivity

variable {κ : Type} [Fintype κ]

theorem map_spK : (volume : Measure (κ → Pr)).map (fun h i => spE (h i)) = jac ^ Fintype.card κ • (volume : Measure (κ → Col × R4)) := by
  have hsf : SigmaFinite (jac • (volume : Measure (Col × R4))) := by
    rw [← map_spE]; exact spE.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have h1 : (Measure.pi fun _ : κ => (volume : Measure Pr)).map (fun h i => spE (h i)) = Measure.pi fun _ : κ => (volume : Measure Pr).map spE :=
    have : SigmaFinite ((volume : Measure Pr).map spE) := by rw [map_spE]; exact hsf
    Measure.pi_map_pi fun _ => spE.continuous.measurable.aemeasurable
  show (Measure.pi fun _ : κ => (volume : Measure Pr)).map _ = jac ^ Fintype.card κ • Measure.pi fun _ : κ => (volume : Measure (Col × R4))
  rw [h1, map_spE]
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **The Gaussian integral over pairs, in the eight colours.** -/
theorem gauss_split {q : (κ → Col) → ℝ} (hq : Continuous q) :
    ∫ h : κ → Pr, exp (-(q (fun i => pr (DF (h i))) + 1 / 2 * ∑ i, ∑ k, DW (h i) k ^ 2)) = cS ^ Fintype.card κ * ∫ ξ, exp (-q ξ) := by
  set G : (κ → Col × R4) → ℝ := fun y => exp (-(q (fun i => (y i).1) + 1 / 2 * ∑ i, ∑ k, (y i).2 k ^ 2)) with hG
  have hGc : Continuous G := by
    have h1 : Continuous fun y : κ → Col × R4 => q fun i => (y i).1 := hq.comp (by fun_prop)
    simp only [hG]; fun_prop
  have hm : Measurable fun (h : κ → Pr) i => spE (h i) := measurable_pi_lambda _ fun i => spE.continuous.measurable.comp (measurable_pi_apply i)
  have h1 : ∫ h : κ → Pr, exp (-(q (fun i => pr (DF (h i))) + 1 / 2 * ∑ i, ∑ k, DW (h i) k ^ 2)) = ∫ h : κ → Pr, G fun i => spE (h i) := rfl
  have h2 := integral_map (μ := (volume : Measure (κ → Pr))) hm.aemeasurable (f := G) hGc.aestronglyMeasurable
  rw [h1, ← h2, map_spK, integral_smul_measure, ENNReal.toReal_pow, smul_eq_mul]
  have h3 := (volume_measurePreserving_arrowProdEquivProdArrow Col R4 κ).symm
  rw [← h3.integral_comp' G]
  have h4 : ∀ p : (κ → Col) × (κ → R4), G ((MeasurableEquiv.arrowProdEquivProdArrow Col R4 κ).symm p) = exp (-q p.1) * ∏ i, exp (-(1 / 2 * ∑ k, p.2 i k ^ 2)) := fun p => by
    rw [← exp_sum, ← exp_add]
    show exp (-(q p.1 + 1 / 2 * ∑ i, ∑ k, p.2 i k ^ 2)) = _
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  simp only [h4]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : κ → Col => exp (-q x)) fun y : κ → R4 => ∏ i, exp (-(1 / 2 * ∑ k, y i k ^ 2)),
    show (volume : Measure (κ → R4)) = Measure.pi fun _ => volume from rfl, integral_fintype_prod_eq_prod (𝕜 := ℝ) fun (_ : κ) (t : R4) => exp (-(1 / 2 * ∑ k, t k ^ 2)),
    Finset.prod_const, Finset.card_univ, cS, mul_pow]
  ring

end RH.CrystalStep
