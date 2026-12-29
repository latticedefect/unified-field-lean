import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Laplace's method with a parameter, at finitely many minima that may move

Tom, 2026-12-29: "Prove the weak-coupling SU(2) gap on a fixed twisted torus".

`E` is a real vector space of dimension `n`, `q` a positive quadratic function on it, and `f p ≥ 0` a family of functions. Near each point `c` of a finite set `s` the function `f p` is `q (x − ξ)` up
to a small factor, for a centre `ξ` close to `c` that may depend on `p`; away from `s` it is bounded below. Then

  **`laplace`**: `(√β)ⁿ ∫ e^{−β f p} → |s| ∫ e^{−q}` as `β → ∞`, uniformly along the filter of `p`.

* `local_of_deriv`: the local hypothesis for `f = ½ ∑ᵢ ‖Fᵢ‖²`, from a first-order expansion of the `Fᵢ` alone: no second derivative is needed.

Why it is here: at weak coupling the Wilson action on a twisted box is such a sum of squares, and the average over the gauge group that fixes the gauge is an integral of this kind with the field as its parameter,
so its minimum moves with the field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Filter Topology Metric Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous positive quadratic function. -/
structure QForm (q : E → ℝ) : Prop where
  cont : Continuous q
  hom : ∀ (t : ℝ) (h : E), q (t • h) = t ^ 2 * q h
  low : ∃ c : ℝ, 0 < c ∧ ∀ h, c * ‖h‖ ^ 2 ≤ q h

theorem QForm.nonneg {q : E → ℝ} (hq : QForm q) (h : E) : 0 ≤ q h := by
  obtain ⟨c, hc, hl⟩ := hq.low
  exact (by positivity : 0 ≤ c * ‖h‖ ^ 2).trans (hl h)

/-! ## The local form from first derivatives -/

/-- **A sum of squares of functions with a first-order expansion at a common zero `ξ` is its quadratic part up to a small factor.** -/
theorem local_of_deriv {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → ι → W} {L : E →L[ℝ] (ι → W)} {q : E → ℝ} {c η : ℝ} (hc : 0 < c)
    (hq : ∀ h, q h = 1 / 2 * ∑ i, ‖L h i‖ ^ 2) (hl : ∀ h, c * ‖h‖ ^ 2 ≤ q h) (hη : 0 ≤ η) (hη1 : η ≤ 1) {x ξ : E}
    (hF : ‖F x - L (x - ξ)‖ ≤ η * ‖x - ξ‖) :
    |1 / 2 * ∑ i, ‖F x i‖ ^ 2 - q (x - ξ)| ≤ η * (Fintype.card ι * (‖L‖ + 1) / c) * q (x - ξ) := by
  set h := x - ξ
  have h1 : ∀ i, |‖F x i‖ ^ 2 - ‖L h i‖ ^ 2| ≤ η * (2 * (‖L‖ + 1)) * ‖h‖ ^ 2 := fun i => by
    have a1 : ‖F x i - L h i‖ ≤ η * ‖h‖ := (norm_le_pi_norm (F x - L h) i).trans hF
    have a2 : ‖L h i‖ ≤ ‖L‖ * ‖h‖ := (norm_le_pi_norm (L h) i).trans (L.le_opNorm h)
    have a3 : |‖F x i‖ - ‖L h i‖| ≤ η * ‖h‖ := (abs_norm_sub_norm_le _ _).trans a1
    have a4 : ‖F x i‖ + ‖L h i‖ ≤ (2 * (‖L‖ + 1)) * ‖h‖ := by
      have := (abs_le.1 a3).2
      nlinarith [norm_nonneg h, mul_le_mul_of_nonneg_right hη1 (norm_nonneg h)]
    have a5 : ‖F x i‖ ^ 2 - ‖L h i‖ ^ 2 = (‖F x i‖ - ‖L h i‖) * (‖F x i‖ + ‖L h i‖) := by ring
    rw [a5, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ (η * ‖h‖) * ((2 * (‖L‖ + 1)) * ‖h‖) := mul_le_mul a3 a4 (by positivity) (by positivity)
      _ = _ := by ring
  rw [hq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : |∑ i, (‖F x i‖ ^ 2 - ‖L h i‖ ^ 2)| ≤ Fintype.card ι * (η * (2 * (‖L‖ + 1)) * ‖h‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hq h]
  have h3 : ‖h‖ ^ 2 ≤ q h / c := by rw [le_div_iff₀ hc]; linarith [hl h]
  calc _ ≤ 1 / 2 * (Fintype.card ι * (η * (2 * (‖L‖ + 1)) * ‖h‖ ^ 2)) := by gcongr
    _ = η * (Fintype.card ι * (‖L‖ + 1)) * ‖h‖ ^ 2 := by ring
    _ ≤ η * (Fintype.card ι * (‖L‖ + 1)) * (q h / c) := by gcongr
    _ = _ := by ring

/-! ## Gaussian integrals -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable_exp_norm_sq {c : ℝ} (hc : 0 < c) : Integrable (fun h : E => exp (-(c * ‖h‖ ^ 2))) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsFiniteMeasure μ := ⟨by
      rw [show (univ : Set E) = {0} from Set.eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => Subsingleton.elim _ _⟩]
      exact isCompact_singleton.measure_lt_top⟩
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · refine (integrable_fun_norm_addHaar μ (f := fun y => exp (-(c * y ^ 2)))).2 ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := (Module.finrank ℝ E - 1 : ℕ)) (by
      have : (0 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ) := Nat.cast_nonneg _
      linarith)
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp [rpow_natCast]

variable {q : E → ℝ}

theorem QForm.integrable (hq : QForm q) {a : ℝ} (ha : 0 < a) : Integrable (fun h : E => exp (-(a * q h))) μ := by
  obtain ⟨c, hc, hl⟩ := hq.low
  refine (integrable_exp_norm_sq μ (mul_pos ha hc)).mono' (by have := hq.cont; fun_prop) (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl h) ha.le

theorem QForm.integrable_one (hq : QForm q) : Integrable (fun h : E => exp (-q h)) μ := by
  simpa using hq.integrable μ one_pos

theorem QForm.integral_pos (hq : QForm q) : 0 < ∫ h, exp (-q h) ∂μ := integral_exp_pos (hq.integrable_one μ)

/-- The Gaussian integral at the scale `a`, over a ball round its centre. -/
theorem QForm.integral_ball (hq : QForm q) {a : ℝ} (ha : 0 < a) (ξ : E) (R : ℝ) :
    (√a) ^ Module.finrank ℝ E * ∫ x in ball ξ R, exp (-(a * q (x - ξ))) ∂μ = ∫ h in ball (0 : E) (√a * R), exp (-q h) ∂μ := by
  have hs : 0 < √a := sqrt_pos.2 ha
  have h1 : ∫ x in ball ξ R, exp (-(a * q (x - ξ))) ∂μ = ∫ x in ball (0 : E) R, exp (-(a * q x)) ∂μ := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_sub_right_eq_self ((ball (0 : E) R).indicator fun x => exp (-(a * q x))) ξ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
  have h2 : ∫ x in ball (0 : E) R, exp (-(a * q x)) ∂μ = ∫ x, (ball (0 : E) (√a * R)).indicator (fun h => exp (-q h)) (√a • x) ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : √a • x ∈ ball (0 : E) (√a * R) ↔ x ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_lt_mul_iff_right₀ hs]
    show (ball (0 : E) R).indicator _ x = (ball (0 : E) (√a * R)).indicator _ (√a • x)
    by_cases hx : x ∈ ball (0 : E) R
    · rw [indicator_of_mem hx, indicator_of_mem (e.2 hx), hq.hom, sq_sqrt ha.le]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (e.1 h)]
  rw [h1, h2, Measure.integral_comp_smul, integral_indicator measurableSet_ball, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem QForm.integral_univ (hq : QForm q) {a : ℝ} (ha : 0 < a) (ξ : E) :
    (√a) ^ Module.finrank ℝ E * ∫ x, exp (-(a * q (x - ξ))) ∂μ = ∫ h, exp (-q h) ∂μ := by
  have hs : 0 < √a := sqrt_pos.2 ha
  have h1 : ∫ x, exp (-(a * q (x - ξ))) ∂μ = ∫ x, exp (-(a * q x)) ∂μ := integral_sub_right_eq_self (fun x => exp (-(a * q x))) ξ
  have h2 : ∫ x, exp (-(a * q x)) ∂μ = ∫ x, (fun h => exp (-q h)) (√a • x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [hq.hom, sq_sqrt ha.le])
  rw [h1, h2, Measure.integral_comp_smul μ (fun h => exp (-q h)) (√a), smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem QForm.tendsto_ball (hq : QForm q) : Tendsto (fun R : ℝ => ∫ h in ball (0 : E) R, exp (-q h) ∂μ) atTop (𝓝 (∫ h, exp (-q h) ∂μ)) := by
  have h : AECover μ atTop fun R : ℝ => ball (0 : E) R :=
    ⟨Eventually.of_forall fun h => (eventually_gt_atTop ‖h‖).mono fun R hR => mem_ball_zero_iff.2 hR, fun _ => measurableSet_ball⟩
  exact h.integral_tendsto_of_countably_generated (hq.integrable_one μ)

/-! ## Laplace's method -/

theorem exists_sep (s : Finset E) : ∃ r : ℝ, 0 < r ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 2 * r ≤ dist c d := by
  classical
  by_cases h : (s.offDiag).Nonempty
  · obtain ⟨p, hp, hmin⟩ := s.offDiag.exists_min_image (fun p => dist p.1 p.2) h
    have hp' := Finset.mem_offDiag.1 hp
    refine ⟨dist p.1 p.2 / 2, half_pos (dist_pos.2 hp'.2.2), fun c hc d hd hcd => ?_⟩
    have := hmin (c, d) (Finset.mem_offDiag.2 ⟨hc, hd, hcd⟩)
    linarith
  · exact ⟨1, one_pos, fun c hc d hd hcd => absurd ⟨(c, d), Finset.mem_offDiag.2 ⟨hc, hd, hcd⟩⟩ h⟩

variable {P : Type*} {l : Filter P} {f : P → E → ℝ}

/-- **Laplace's method**, at the points of a finite set, uniformly in a parameter. -/
theorem laplace (hq : QForm q) (s : Finset E) (hm : ∀ p, Measurable (f p)) (h0 : ∀ p x, 0 ≤ f p x) {C : ℝ}
    (hi : ∀ p, Integrable (fun x => exp (-f p x)) μ) (hC : ∀ p, ∫ x, exp (-f p x) ∂μ ≤ C)
    (hloc : ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∀ᶠ p in l, ∀ c ∈ s, ∃ ξ, ‖ξ - c‖ ≤ r / 2 ∧
      ∀ x ∈ ball c r, |f p x - q (x - ξ)| ≤ η * q (x - ξ))
    (htail : ∀ r : ℝ, 0 < r → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in l, ∀ x, (∀ c ∈ s, r ≤ dist x c) → κ ≤ f p x) :
    Tendsto (fun z : ℝ × P => (√z.1) ^ Module.finrank ℝ E * ∫ x, exp (-(z.1 * f z.2 x)) ∂μ) (atTop ×ˢ l) (𝓝 (s.card * ∫ h, exp (-q h) ∂μ)) := by
  classical
  set n := Module.finrank ℝ E with hn
  set I := ∫ h, exp (-q h) ∂μ with hI
  have hIpos : 0 < I := hq.integral_pos μ
  have hint : ∀ (β : ℝ) (p : P), 1 ≤ β → Integrable (fun x => exp (-(β * f p x))) μ := fun β p hβ => by
    refine (hi p).mono' (by have := hm p; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]
    exact le_mul_of_one_le_left (h0 p x) hβ
  -- the main step: two-sided bounds at a small factor `η`
  have key : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ z : ℝ × P in atTop ×ˢ l,
      s.card * (((√(1 + η)) ^ n)⁻¹ * (I - η)) ≤ (√z.1) ^ n * ∫ x, exp (-(z.1 * f z.2 x)) ∂μ ∧
      (√z.1) ^ n * ∫ x, exp (-(z.1 * f z.2 x)) ∂μ ≤ s.card * (((√(1 - η)) ^ n)⁻¹ * I) + η := by
    intro η hη hη1
    obtain ⟨r₀, hr₀, hl⟩ := hloc η hη
    obtain ⟨r₁, hr₁, hsep⟩ := exists_sep s
    set r := min r₀ r₁ with hr
    have hr0 : 0 < r := lt_min hr₀ hr₁
    obtain ⟨κ, hκ, ht⟩ := htail r hr0
    -- the tail
    have htl : Tendsto (fun β : ℝ => (√β) ^ n * (exp (-((β - 1) * κ)) * C)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => β ^ ((n : ℝ) / 2) * exp (-(κ * β))) atTop (𝓝 0) := by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2) κ hκ
      have h2 := h1.mul_const (exp κ * C)
      rw [zero_mul] at h2
      refine h2.congr' ((eventually_ge_atTop 0).mono fun β hβ => ?_)
      have e1 : (√β) ^ n = β ^ ((n : ℝ) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hβ]; congr 1; ring
      have e2 : exp (-((β - 1) * κ)) = exp (-(κ * β)) * exp κ := by rw [← exp_add]; congr 1; ring
      show _ = (√β) ^ n * (exp (-((β - 1) * κ)) * C)
      rw [e1, e2]; ring
    have hball : Tendsto (fun β : ℝ => ∫ h in ball (0 : E) (√(β * (1 + η)) * (r / 2)), exp (-q h) ∂μ) atTop (𝓝 I) := by
      refine (hq.tendsto_ball μ).comp ?_
      refine Tendsto.atTop_mul_const (half_pos hr0) (tendsto_sqrt_atTop.comp ?_)
      exact tendsto_id.atTop_mul_const (by linarith)
    have e1 := ((eventually_ge_atTop (1 : ℝ)).and ((htl.eventually (gt_mem_nhds hη)).and (hball.eventually (lt_mem_nhds (show I - η < I by linarith)))))
    refine (e1.prod_mk ((hl r hr0 (min_le_left _ _)).and ht)).mono ?_
    rintro ⟨β, p⟩ ⟨⟨hβ, hβt, hβb⟩, hloc', htail'⟩
    have hβ0 : 0 < β := by linarith
    simp only at hβ hβt hβb hloc' htail' ⊢
    set g : E → ℝ := fun x => exp (-(β * f p x)) with hg
    have hgi : Integrable g μ := hint β p hβ
    have hg0 : ∀ x, 0 ≤ g x := fun x => (exp_pos _).le
    set B : Set E := ⋃ c ∈ s, ball c r with hB
    have hBm : MeasurableSet B := s.measurableSet_biUnion fun c _ => measurableSet_ball
    have hdisj : (s : Set E).PairwiseDisjoint fun c => ball c r := fun c hc d hd hcd =>
      ball_disjoint_ball (by have := hsep c hc d hd hcd; have := min_le_right r₀ r₁; linarith)
    have hsplit : ∫ x, g x ∂μ = ∑ c ∈ s, ∫ x in ball c r, g x ∂μ + ∫ x in Bᶜ, g x ∂μ := by
      rw [← integral_add_compl hBm hgi, hB, integral_biUnion_finset s (fun c _ => measurableSet_ball) hdisj fun c _ => hgi.integrableOn]
    have hsn : 0 < (√β) ^ n := pow_pos (sqrt_pos.2 hβ0) n
    -- off the balls
    have hoff0 : 0 ≤ ∫ x in Bᶜ, g x ∂μ := setIntegral_nonneg hBm.compl fun x _ => hg0 x
    have hoff : (√β) ^ n * ∫ x in Bᶜ, g x ∂μ ≤ η := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hsn.le) hβt.le
      have h1 : ∫ x in Bᶜ, g x ∂μ ≤ ∫ x in Bᶜ, exp (-((β - 1) * κ)) * exp (-f p x) ∂μ := by
        refine setIntegral_mono_on hgi.integrableOn ((hi p).const_mul _).integrableOn hBm.compl fun x hx => ?_
        have hx' : κ ≤ f p x := htail' x fun c hc => by
          by_contra hcon
          exact hx (mem_biUnion hc (mem_ball.2 (not_le.1 hcon)))
        show exp _ ≤ _
        rw [← exp_add, exp_le_exp]
        nlinarith
      refine h1.trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hC p)) (exp_pos _).le
      exact setIntegral_le_integral (hi p) (Eventually.of_forall fun x => (exp_pos _).le)
    -- on one ball
    have hon : ∀ c ∈ s, ((√(1 + η)) ^ n)⁻¹ * (I - η) ≤ (√β) ^ n * ∫ x in ball c r, g x ∂μ ∧
        (√β) ^ n * ∫ x in ball c r, g x ∂μ ≤ ((√(1 - η)) ^ n)⁻¹ * I := by
      intro c hc
      obtain ⟨ξ, hξ, hx⟩ := hloc' c hc
      have ha1 : 0 < β * (1 + η) := by positivity
      have ha2 : 0 < β * (1 - η) := mul_pos hβ0 (by linarith)
      constructor
      · have h1 : ball ξ (r / 2) ⊆ ball c r := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
        have h2 : ∫ x in ball ξ (r / 2), exp (-(β * (1 + η) * q (x - ξ))) ∂μ ≤ ∫ x in ball c r, g x ∂μ := by
          refine le_trans (setIntegral_mono_on ?_ hgi.integrableOn measurableSet_ball fun x hxB => ?_)
            (setIntegral_mono_set hgi.integrableOn (Eventually.of_forall hg0) h1.eventuallyLE)
          · exact ((hq.integrable μ ha1).comp_sub_right ξ).integrableOn
          · have := (abs_le.1 (hx x (h1 hxB))).2
            show exp _ ≤ exp _
            rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
        have h3 := hq.integral_ball μ ha1 ξ (r / 2)
        rw [← h3, ← hn, sqrt_mul hβ0.le, mul_pow] at hβb
        have hp : 0 < (√(1 + η)) ^ n := pow_pos (sqrt_pos.2 (by linarith)) n
        rw [inv_mul_le_iff₀ hp]
        calc I - η ≤ (√β) ^ n * (√(1 + η)) ^ n * ∫ x in ball ξ (r / 2), exp (-(β * (1 + η) * q (x - ξ))) ∂μ := hβb.le
          _ = (√(1 + η)) ^ n * ((√β) ^ n * ∫ x in ball ξ (r / 2), exp (-(β * (1 + η) * q (x - ξ))) ∂μ) := by ring
          _ ≤ _ := by gcongr
      · have h2 : ∫ x in ball c r, g x ∂μ ≤ ∫ x, exp (-(β * (1 - η) * q (x - ξ))) ∂μ := by
          have hi2 := (hq.integrable μ ha2).comp_sub_right ξ
          refine le_trans (setIntegral_mono_on hgi.integrableOn hi2.integrableOn measurableSet_ball fun x hxB => ?_)
            (setIntegral_le_integral hi2 (Eventually.of_forall fun x => (exp_pos _).le))
          have := (abs_le.1 (hx x hxB)).1
          show exp _ ≤ exp _
          rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
        have h3 := hq.integral_univ μ ha2 ξ
        rw [sqrt_mul hβ0.le, mul_pow] at h3
        have hp : 0 < (√(1 - η)) ^ n := pow_pos (sqrt_pos.2 (by linarith)) n
        rw [le_inv_mul_iff₀ hp]
        calc (√(1 - η)) ^ n * ((√β) ^ n * ∫ x in ball c r, g x ∂μ)
            ≤ (√(1 - η)) ^ n * ((√β) ^ n * ∫ x, exp (-(β * (1 - η) * q (x - ξ))) ∂μ) := by gcongr
          _ = (√β) ^ n * (√(1 - η)) ^ n * ∫ x, exp (-(β * (1 - η) * q (x - ξ))) ∂μ := by ring
          _ = I := h3
    show s.card * (((√(1 + η)) ^ n)⁻¹ * (I - η)) ≤ (√β) ^ n * ∫ x, g x ∂μ ∧ (√β) ^ n * ∫ x, g x ∂μ ≤ s.card * (((√(1 - η)) ^ n)⁻¹ * I) + η
    rw [hsplit, mul_add, Finset.mul_sum, ← nsmul_eq_mul, ← nsmul_eq_mul]
    constructor
    · refine le_trans (Finset.card_nsmul_le_sum s _ _ fun c hc => (hon c hc).1) ?_
      linarith [mul_nonneg hsn.le hoff0]
    · exact add_le_add (Finset.sum_le_card_nsmul s _ _ fun c hc => (hon c hc).2) hoff
  -- let the factor go to one
  have lim1 : Tendsto (fun η : ℝ => s.card * (((√(1 + η)) ^ n)⁻¹ * (I - η))) (𝓝[>] 0) (𝓝 (s.card * I)) := by
    have h : ContinuousAt (fun η : ℝ => s.card * (((√(1 + η)) ^ n)⁻¹ * (I - η))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by simp)) (by fun_prop))
    have := h.tendsto
    simp only [add_zero, sqrt_one, one_pow, inv_one, sub_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun η : ℝ => s.card * (((√(1 - η)) ^ n)⁻¹ * I) + η) (𝓝[>] 0) (𝓝 (s.card * I)) := by
    have h : ContinuousAt (fun η : ℝ => s.card * (((√(1 - η)) ^ n)⁻¹ * I) + η) 0 := by
      refine ContinuousAt.add (continuousAt_const.mul (ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by simp)) continuousAt_const)) continuousAt_id
    have := h.tendsto
    simp only [add_zero, sqrt_one, one_pow, inv_one, sub_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨η, h1, h2, h3⟩ := ((lim1.eventually (lt_mem_nhds ha)).and small).exists
    exact (key η h2 h3).mono fun z hz => h1.trans_le hz.1
  · obtain ⟨η, h1, h2, h3⟩ := ((lim2.eventually (gt_mem_nhds ha)).and small).exists
    exact (key η h2 h3).mono fun z hz => hz.2.trans_lt h1

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.laplace
#print axioms RH.TwistedTorus.local_of_deriv
