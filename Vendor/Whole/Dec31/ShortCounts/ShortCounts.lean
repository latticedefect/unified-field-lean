import Vendor.Whole.Dec31.ShortCounts.Powers
import Vendor.Whole.Dec31.MeetIntegers.Notes
import Vendor.Whole.Dec31.MeetIntegers.OneSpace

/-!
# Counting with a short step: the counts of a step as short as you like give every zero of `ζ`

Mined from OpenAI's release of 31 December 2026, *Spectral determinants and the zeros of completed L-functions* (tensor curve IV), (1.5) and Theorem 1.3. On `n` copies of their curve the cyclic count of a short average is `μⁿ + νⁿ − Tr Aⁿ`, and for a good average of any short time the counts from `n = 2` on give the whole spectrum. Here it is for `ζ`, on the line of the tree, with no curve and no hypothesis.

A *step* is a smooth `A ≥ 0` on the times `0 < ξ < a`. Its `n`-th count is what the line returns after exactly `n` of them: the integral of `A ⋆ ⋯ ⋆ A` against the prime measure, the closed orbits `log pᵏ` weighed by `log p` together with the infinite place.

* **`count_law`**: the `n`-th count is `μⁿ + νⁿ − Σ_ρ m_ρ Â(ρ)ⁿ`, `μ = ∫ A`, `ν = ∫ e^ξ A`. The same shape as `#E(𝔽_{qⁿ}) = 1 + qⁿ − (αⁿ + βⁿ)` (`RH.FrobeniusCount`): `n` steps are the extension of degree `n`.
* `before_the_first_prime`: as long as `n a ≤ log 2` no prime has been counted; the count is the infinite place alone.
* **`short_counts`**: for every `a > 0` there is such a step for which `Â(ρ)` is never `0` and is different at different zeros, and for which the counts from `n = 2` on determine every `Â(ρ)` with the multiplicity of `ρ`.

**How the step is found.** Any step at a speed `t`: `Â` becomes `Â(tρ)`, entire in `t`. Two zeros `ρ ≠ ρ'` have the same value for countably many speeds only, since at `t = 0` the values part at the rate `(ρ − ρ') ∫ ξ A`. There are countably many pairs, and uncountably many speeds.

**What it teaches.** The step sees no prime, and neither do its first `log 2 / a` counts. All of `ζ` is in how the short steps add up.

**Not here.** Where the zeros are, from the values: that needs `Â` to be one to one on the whole critical line, and theirs is. Other `L`-functions. That a count is an intersection number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShortCounts

open MeasureTheory Filter Topology Set ArithmeticFunction
open RH.MeetIntegers RH.P2M RH.P2M.ConnesRZ ConnesRZ
open scoped ContDiff Convolution Pointwise

variable {A B : ℝ → ℝ} {a b : ℝ}

/-! ## 1. Steps one after another -/

/-- `∫ A e^{sξ}`. -/
def hat (A : ℝ → ℝ) (s : ℂ) : ℂ := ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (s * ξ)

/-- One step after another. -/
def conv (A B : ℝ → ℝ) : ℝ → ℝ := A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B

theorem conv_apply (A B : ℝ → ℝ) (x : ℝ) : conv A B x = ∫ t, A t * B (x - t) := rfl

theorem tsupport_conv (hA : HasCompactSupport A) (hB : HasCompactSupport B) : tsupport (conv A B) ⊆ tsupport A + tsupport B :=
  closure_minimal ((support_convolution_subset _).trans (add_subset_add (subset_tsupport _) (subset_tsupport _))) (hA.isCompact.add hB.isCompact).isClosed

theorem isPos_conv (hA : IsPos A) (hB : IsPos B) : IsPos (conv A B) where
  smooth := hA.compact.contDiff_convolution_left _ (n := ⊤) hA.smooth hB.continuous.locallyIntegrable
  compact := hA.compact.convolution _ hB.compact
  pos := (tsupport_conv hA.compact hB.compact).trans (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : 0 < x := hA.pos hx
    have h2 : 0 < y := hB.pos hy
    exact add_pos h1 h2)

theorem int_hat (hA : IsPos A) (s : ℂ) : Integrable fun ξ : ℝ => (A ξ : ℂ) * Complex.exp (s * ξ) :=
  Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp hA.continuous).mul (by fun_prop)) ((hA.compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_right)

/-- **The transform of one step after another is the product.** -/
theorem hat_conv (hA : IsPos A) (hB : IsPos B) (s : ℂ) : hat (conv A B) s = hat A s * hat B s := by
  have h := integral_convolution (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℂ ℂ) (int_hat hA s) (int_hat hB s)
  rw [hat, hat, hat]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  show ((∫ t, A t * B (x - t) : ℝ) : ℂ) * Complex.exp (s * x) = ∫ t, ((A t : ℂ) * Complex.exp (s * t)) * ((B (x - t) : ℂ) * Complex.exp (s * ((x - t : ℝ) : ℂ)))
  rw [← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : Complex.exp (s * x) = Complex.exp (s * t) * Complex.exp (s * ((x - t : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only
  rw [e]; push_cast; ring

/-- `n + 1` steps. -/
def steps (A : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => A
  | n + 1 => conv A (steps A n)

theorem isPos_steps (hA : IsPos A) : ∀ n, IsPos (steps A n)
  | 0 => hA
  | n + 1 => isPos_conv hA (isPos_steps hA n)

theorem hat_steps (hA : IsPos A) (s : ℂ) : ∀ n, hat (steps A n) s = hat A s ^ (n + 1)
  | 0 => by rw [zero_add, pow_one]; rfl
  | n + 1 => by rw [steps, hat_conv hA (isPos_steps hA n), hat_steps hA s n, pow_succ' _ (n + 1)]

theorem steps_support (hA : IsPos A) (ha : tsupport A ⊆ Ioo 0 a) : ∀ n : ℕ, tsupport (steps A n) ⊆ Ioo 0 ((n + 1 : ℕ) * a)
  | 0 => by
    have e : ((0 + 1 : ℕ) : ℝ) * a = a := by simp
    rw [e]; exact ha
  | n + 1 => (tsupport_conv hA.compact (isPos_steps hA n).compact).trans (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := ha hx
    have h2 := steps_support hA ha n hy
    refine ⟨add_pos h1.1 h2.1, ?_⟩
    have h3 := add_lt_add h1.2 h2.2
    push_cast at h3 ⊢
    linarith)

/-! ## 2. The counts -/

/-- **The count of `n + 1` steps**: what the line returns after exactly that many, the infinite place included. -/
def count (A : ℝ → ℝ) (n : ℕ) : ℝ := ∫ ξ, steps A n ξ ∂primeMeasure

/-- **The law of the counts**: `μⁿ + νⁿ − Σ_ρ m_ρ Â(ρ)ⁿ`. -/
theorem count_law (hA : IsPos A) (n : ℕ) : HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * hat A ρ.1 ^ (n + 1)) (hat A 0 ^ (n + 1) + hat A 1 ^ (n + 1) - count A n) := by
  have h := explicit_primeMeasure (isPos_steps hA n)
  have e0 : hat (steps A n) 0 = ((∫ ξ, steps A n ξ : ℝ) : ℂ) := by rw [hat, ← integral_complex_ofReal]; simp
  have e1 : hat (steps A n) 1 = ((∫ ξ, Real.exp ξ * steps A n ξ : ℝ) : ℂ) := by
    rw [hat, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only; push_cast; rw [one_mul, mul_comm]
  have e : ((((∫ ξ, steps A n ξ) + (∫ ξ, Real.exp ξ * steps A n ξ) - ∫ ξ, steps A n ξ ∂primeMeasure : ℝ)) : ℂ) = hat A 0 ^ (n + 1) + hat A 1 ^ (n + 1) - count A n := by
    rw [← hat_steps hA, ← hat_steps hA, e0, e1, count]; push_cast; ring
  rw [← e]
  have e2 : (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * hat A ρ.1 ^ (n + 1)) = fun ρ => (zeroMult ρ.1 : ℂ) * ∫ ξ : ℝ, (steps A n ξ : ℂ) * Complex.exp (ρ.1 * ξ) := funext fun ρ => by rw [← hat_steps hA]; rfl
  rw [e2]; exact h

/-- **Before the first prime**: while `n` steps are shorter than `log 2` the count is the infinite place alone. -/
theorem before_the_first_prime (hA : IsPos A) (ha : tsupport A ⊆ Ioo 0 a) {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * a ≤ Real.log 2) :
    count A n = ∫ ξ in Ioi (0 : ℝ), (1 - Real.exp (-2 * ξ))⁻¹ * steps A n ξ := by
  rw [count, integral_primeMeasure (isPos_steps hA n)]
  have e : ∀ m : ℕ, vonMangoldt m * steps A n (Real.log m) = 0 := fun m => by
    rcases lt_or_ge m 2 with h | h
    · interval_cases m <;> simp
    · have h0 : steps A n (Real.log m) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have h1 := (steps_support hA ha n hm).2
        have h2 : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos (by exact_mod_cast h)
        linarith
      rw [h0, mul_zero]
  simp only [e, tsum_zero, add_zero]

/-! ## 3. The transform is entire -/

theorem hat_deriv (hA : IsPos A) (s : ℂ) : HasDerivAt (hat A) (∫ ξ : ℝ, (A ξ : ℂ) * (Complex.exp (s * ξ) * ξ)) s := by
  have hc : Continuous fun ξ : ℝ => |A ξ| * (Real.exp ((‖s‖ + 1) * |ξ|) * |ξ|) := by have := hA.continuous; fun_prop
  have hb : Integrable fun ξ : ℝ => |A ξ| * (Real.exp ((‖s‖ + 1) * |ξ|) * |ξ|) := hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_right (hA.compact.comp_left (g := abs) abs_zero))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun ξ : ℝ => |A ξ| * (Real.exp ((‖s‖ + 1) * |ξ|) * |ξ|)) (F := fun (w : ℂ) (ξ : ℝ) => (A ξ : ℂ) * Complex.exp (w * ξ)) (F' := fun (w : ℂ) (ξ : ℝ) => (A ξ : ℂ) * (Complex.exp (w * ξ) * ξ))
    (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun w => (int_hat hA w).aestronglyMeasurable) (int_hat hA s) ?_ (Eventually.of_forall fun ξ w hw => ?_) hb (Eventually.of_forall fun ξ w _ => ?_)).2
  · have := hA.continuous
    exact (show Continuous fun ξ : ℝ => (A ξ : ℂ) * (Complex.exp (s * ξ) * ξ) by fun_prop).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (abs_nonneg _)) (abs_nonneg _)
    have h1 : ‖w‖ ≤ ‖s‖ + 1 := by
      have := norm_sub_norm_le w s
      have h2 : ‖w - s‖ < 1 := by simpa [dist_eq_norm] using hw
      linarith
    calc (w * ξ).re ≤ ‖w * ξ‖ := Complex.re_le_norm _
      _ = ‖w‖ * |ξ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · have h1 : HasDerivAt (fun w : ℂ => w * (ξ : ℂ)) (ξ : ℂ) w := by simpa using (hasDerivAt_id w).mul_const (ξ : ℂ)
    exact h1.cexp.const_mul _

theorem hat_zero (A : ℝ → ℝ) : hat A 0 = ((∫ ξ, A ξ : ℝ) : ℂ) := by rw [hat, ← integral_complex_ofReal]; simp

/-- The zeros of an entire function that is not `0` are countable. -/
theorem countable_zeros {g : ℂ → ℂ} (hg : Differentiable ℂ g) {x : ℂ} (hx : g x ≠ 0) : {w | g w = 0}.Countable := by
  have h : g ⁻¹' {0}ᶜ ∈ codiscrete ℂ := AnalyticOnNhd.preimage_zero_mem_codiscrete (fun w _ => hg.analyticAt w) hx
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete ?_
  have h2 := isDiscrete_of_codiscreteWithin (U := univ) (s := {w | g w = 0}) (by
    have e : {w | g w = 0}ᶜ = g ⁻¹' {0}ᶜ := by ext w; simp
    rw [e]; exact h)
  simpa using h2

theorem real_countable {g : ℂ → ℂ} (h : {w | g w = 0}.Countable) : {t : ℝ | g t = 0}.Countable := h.preimage Complex.ofReal_injective

/-! ## 4. The speed -/

theorem along (hA : IsPos A) (ρ : ℂ) (w : ℂ) : HasDerivAt (fun w => hat A (w * ρ)) ((∫ ξ : ℝ, (A ξ : ℂ) * (Complex.exp (w * ρ * ξ) * ξ)) * ρ) w := by
  have h1 : HasDerivAt (fun w : ℂ => w * ρ) ρ w := by simpa using (hasDerivAt_id w).mul_const ρ
  exact (hat_deriv hA (w * ρ)).comp w h1

/-- Few speeds give a zero the value `0`. -/
theorem few_zero (hA : IsPos A) (h0 : ∫ ξ, A ξ ≠ 0) (ρ : ℂ) : {t : ℝ | hat A (t * ρ) = 0}.Countable :=
  real_countable (g := fun w => hat A (w * ρ)) (countable_zeros (fun w => (along hA ρ w).differentiableAt) (x := 0) (by rw [zero_mul, hat_zero]; exact_mod_cast h0))

/-- **Few speeds give two numbers the same value.** -/
theorem few_equal (hA : IsPos A) (h1 : ∫ ξ, A ξ * ξ ≠ 0) {ρ ρ' : ℂ} (hne : ρ ≠ ρ') : {t : ℝ | hat A (t * ρ) = hat A (t * ρ')}.Countable := by
  have hd : ∀ w, HasDerivAt (fun w => hat A (w * ρ) - hat A (w * ρ')) _ w := fun w => (along hA ρ w).sub (along hA ρ' w)
  have hx : ∃ x, hat A (x * ρ) - hat A (x * ρ') ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 := (hd 0).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall hc))
    have e : ∀ r : ℂ, (∫ ξ : ℝ, (A ξ : ℂ) * (Complex.exp (0 * r * ξ) * ξ)) = ((∫ ξ, A ξ * ξ : ℝ) : ℂ) := fun r => by
      rw [← integral_complex_ofReal]; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_); simp
    rw [e, e, ← mul_sub] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h1 (by exact_mod_cast h3)
    · exact hne (sub_eq_zero.1 h3)
  obtain ⟨x, hx⟩ := hx
  refine (real_countable (g := fun w => hat A (w * ρ) - hat A (w * ρ')) (countable_zeros (fun w => (hd w).differentiableAt) hx)).mono fun t ht => ?_
  show hat A (t * ρ) - hat A (t * ρ') = 0
  rw [show hat A (t * ρ) = hat A (t * ρ') from ht, sub_self]

/-- `A` run `1/t` times as fast. -/
theorem hat_speed (A : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (s : ℂ) : hat (fun ξ => A (t⁻¹ * ξ)) s = t * hat A (t * s) := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => (A x : ℂ) * Complex.exp (t * s * x)) t⁻¹
  rw [inv_inv, abs_of_pos ht, Complex.real_smul] at h
  rw [hat, hat, ← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (t : ℂ) * s * ((t⁻¹ * ξ : ℝ) : ℂ) = s * ξ := by push_cast; field_simp
  simp only [e]

theorem mult_ne_zero {s : ℂ} (h : IsCriticalZero s) : zeroMult s ≠ 0 := by
  rw [zeroMult, analyticOrderNatAt, ← (Zeta23.WeilEF.completedZeta_zeros_strip h.2.1 h.2.2).2]
  exact (RH.GLnRoots.order_ne_zero_iff h.2.1 h.2.2).2 h.1

/-- The zeros in the strip are countable: each is seen at one of the speeds `1, 2, 3, …`. -/
theorem zeros_countable (hA : IsPos A) (h0 : ∫ ξ, A ξ ≠ 0) : Countable {s : ℂ // IsCriticalZero s} := by
  rw [← Set.countable_univ_iff]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine (Set.countable_iUnion fun n : ℕ => ((count_law (hA.comp_mul (inv_pos.2 (hpos n))) 0).summable.countable_support)).mono fun ρ _ => ?_
  have hc : Tendsto (fun n : ℕ => hat A (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ρ.1)) atTop (𝓝 (hat A 0)) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ρ.1) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const ρ.1
    exact (hat_deriv hA 0).continuousAt.tendsto.comp h1
  have h2 : hat A 0 ≠ 0 := by rw [hat_zero]; exact_mod_cast h0
  obtain ⟨n, hn⟩ := (hc.eventually_ne h2).exists
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  rw [Function.mem_support, zero_add, pow_one, hat_speed A (hpos n)]
  exact mul_ne_zero (by exact_mod_cast mult_ne_zero ρ.2) (mul_ne_zero (by exact_mod_cast (hpos n).ne') hn)

/-- **A good speed**, between `0` and `1`. -/
theorem good_speed (hA : IsPos A) (h0 : ∫ ξ, A ξ ≠ 0) (h1 : ∫ ξ, A ξ * ξ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∀ ρ, IsCriticalZero ρ → hat A (t * ρ) ≠ 0) ∧ ∀ ρ ρ', IsCriticalZero ρ → IsCriticalZero ρ' → hat A (t * ρ) = hat A (t * ρ') → ρ = ρ' := by
  have := zeros_countable hA h0
  let Z := {s : ℂ // IsCriticalZero s}
  let N : Set ℝ := (⋃ ρ : Z, {t : ℝ | hat A (t * ρ.1) = 0}) ∪ ⋃ q : {q : Z × Z // q.1 ≠ q.2}, {t : ℝ | hat A (t * q.1.1.1) = hat A (t * q.1.2.1)}
  have hN : N.Countable := (Set.countable_iUnion fun ρ => few_zero hA h0 _).union (Set.countable_iUnion fun q => few_equal hA h1 fun e => q.2 (Subtype.ext e))
  obtain ⟨t, ht, htN⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ N := by
    by_contra hc
    push Not at hc
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 (hN.mono hc)) (by norm_num)
  refine ⟨t, ht.1, ht.2, fun ρ hρ h => htN (.inl (Set.mem_iUnion.2 ⟨⟨ρ, hρ⟩, h⟩)), fun ρ ρ' hρ hρ' h => ?_⟩
  by_contra hne
  exact htN (.inr (Set.mem_iUnion.2 ⟨⟨(⟨ρ, hρ⟩, ⟨ρ', hρ'⟩), fun e => hne (congrArg Subtype.val e)⟩, h⟩))

/-- There are steps of every length. -/
theorem exists_step (ha : 0 < a) : ∃ A, IsPos A ∧ (∀ ξ, 0 ≤ A ξ) ∧ tsupport A ⊆ Ioo 0 a ∧ 0 < ∫ ξ, A ξ ∧ 0 < ∫ ξ, A ξ * ξ := by
  let φ : ContDiffBump (a / 2) := ⟨a / 8, a / 4, by positivity, by linarith⟩
  have hs : tsupport φ ⊆ Ioo 0 a := by
    rw [φ.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have h1 : φ.rOut = a / 4 := rfl
    rw [h1] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA : IsPos φ := ⟨φ.contDiff, φ.hasCompactSupport, hs.trans fun x hx => hx.1⟩
  have hn : ∀ ξ, 0 ≤ φ ξ := fun ξ => φ.nonneg
  have hn' : ∀ ξ, 0 ≤ φ ξ * ξ := fun ξ => by
    by_cases h : 0 < ξ
    · exact mul_nonneg (hn ξ) h.le
    · rw [hA.zero_of_nonpos (not_lt.1 h), zero_mul]
  have hm : φ (a / 2) = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
  have c1 : Continuous fun ξ => φ ξ := hA.continuous
  have c2 : Continuous fun ξ => φ ξ * ξ := c1.mul continuous_id
  refine ⟨φ, hA, hn, hs, ?_, ?_⟩
  · exact c1.integral_pos_of_hasCompactSupport_nonneg_nonzero hA.compact hn (x := a / 2) (by rw [hm]; norm_num)
  · exact c2.integral_pos_of_hasCompactSupport_nonneg_nonzero hA.compact.mul_right hn' (x := a / 2) (by rw [hm, one_mul]; positivity)

/-! ## 5. The counts give the zeros -/

/-- **The counts of a step as short as you like give every zero of `ζ` with its multiplicity.** For every `a > 0` there is a step `A ≥ 0` on `0 < ξ < a`, whose values `Â(ρ)` at the zeros are not `0` and all different, such that in every list of values `z`, with multiplicities `m`, whose sums of powers are `μⁿ + νⁿ − count` for `n ≥ 2`: each `Â(ρ)` is there exactly as often as `ρ` is a zero, and nothing else is there but `0`. -/
theorem short_counts (ha : 0 < a) : ∃ A, IsPos A ∧ (∀ ξ, 0 ≤ A ξ) ∧ tsupport A ⊆ Ioo 0 a ∧ (∀ ρ, IsCriticalZero ρ → hat A ρ ≠ 0) ∧
    (∀ ρ ρ', IsCriticalZero ρ → IsCriticalZero ρ' → hat A ρ = hat A ρ' → ρ = ρ') ∧
    ∀ {ι : Type} (m : ι → ℕ) (z : ι → ℂ), (∀ n, HasSum (fun i => (m i : ℂ) * z i ^ (n + 2)) (hat A 0 ^ (n + 2) + hat A 1 ^ (n + 2) - count A (n + 1))) →
      (∀ ρ, IsCriticalZero ρ → ∑' i, (if z i = hat A ρ then (m i : ℂ) else 0) = zeroMult ρ) ∧ ∀ i, m i ≠ 0 → z i ≠ 0 → ∃ ρ, IsCriticalZero ρ ∧ z i = hat A ρ := by
  obtain ⟨A₀, h1, h2, h3, h4, h5⟩ := exists_step ha
  obtain ⟨t, t0, t1, g1, g2⟩ := good_speed h1 h4.ne' h5.ne'
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have hA : IsPos fun ξ => A₀ (t⁻¹ * ξ) := h1.comp_mul (inv_pos.2 t0)
  have n0 : ∀ ρ, IsCriticalZero ρ → hat (fun ξ => A₀ (t⁻¹ * ξ)) ρ ≠ 0 := fun ρ hρ => by rw [hat_speed A₀ t0]; exact mul_ne_zero ht (g1 ρ hρ)
  have inj : ∀ ρ ρ', IsCriticalZero ρ → IsCriticalZero ρ' → hat (fun ξ => A₀ (t⁻¹ * ξ)) ρ = hat (fun ξ => A₀ (t⁻¹ * ξ)) ρ' → ρ = ρ' := fun ρ ρ' hρ hρ' h => by
    rw [hat_speed A₀ t0, hat_speed A₀ t0] at h
    exact g2 ρ ρ' hρ hρ' (mul_left_cancel₀ ht h)
  refine ⟨_, hA, fun ξ => h2 _, ?_, n0, inj, fun {ι} m z hz => ?_⟩
  · intro ξ hξ
    have e : (fun ξ => A₀ (t⁻¹ * ξ)) = A₀ ∘ (Homeomorph.mulLeft₀ t⁻¹ (inv_pos.2 t0).ne') := rfl
    rw [e, tsupport_comp_eq_preimage] at hξ
    have h := h3 hξ
    have h6 : 0 < t⁻¹ * ξ := h.1
    have h7 : t⁻¹ * ξ < a := h.2
    have h8 : 0 < ξ := (mul_pos_iff_of_pos_left (inv_pos.2 t0)).1 h6
    rw [inv_mul_lt_iff₀ t0] at h7
    exact ⟨h8, by nlinarith⟩
  · have law : ∀ n, HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * hat (fun ξ => A₀ (t⁻¹ * ξ)) ρ.1 ^ (n + 2)) _ := fun n => count_law hA (n + 1)
    refine ⟨fun ρ hρ => ?_, fun i hi hi0 => ?_⟩
    · rw [same_values hz law (n0 ρ hρ), tsum_eq_single ⟨ρ, hρ⟩ fun ρ' hne => if_neg fun e => hne (Subtype.ext (inj _ _ ρ'.2 hρ e)), if_pos rfl]
    · obtain ⟨ρ, hρ⟩ := value_mem law hz hi hi0
      exact ⟨ρ.1, ρ.2, hρ.symm⟩

end RH.ShortCounts

#print axioms RH.ShortCounts.count_law
#print axioms RH.ShortCounts.before_the_first_prime
#print axioms RH.ShortCounts.good_speed
#print axioms RH.ShortCounts.short_counts
