import Vendor.Whole.Dec30.LightTravel.LightTravel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean light of the universes that start away from Taub's

Tom, 2026-12-30: "Try Question 7.2. Search the tree in every form first, then ask if the average light is infinite".

**The question.** B. Brehm (arXiv:1606.08058, Question 7.2): is the angle light covers toward the singularity integrable over a compact set of
vacuum Bianchi VIII or IX data that keeps away from Taub's universes? He proves it for every power `p < 1` of the angle. At a pass near a Taub point let `δ = e^(−σ/2)` be
the size of the two sides together, `Δ` the distance of their logarithms, `w` the difference of their velocities, `r² = w² + (δ sinh(|Δ|/2))²`
the squared distance from Taub's universes. The light of the pass is at most a constant times `δ/r²` (his Proposition 5.3), and `δ/r ≤ c_n` at
the `n`-th pass with `c_n → 0` exponentially (his Theorem 2). His estimate at `p = 1` uses `r² ≥ w²` and diverges.

* **`cut_integral_le`**: keeping the other half of `r²`, the integral over `w` of `δ/r²` where `δ ≤ c r` is at most `min (2πc) (π / sinh (|Δ|/2))`,
  stated as the geometric mean of the two. The second bound is the law of `EraAverage.lean`; the first is what the cut gives.
* `gapConst_lt_top`, **`section_mean_le`**: so against a spread `M/σ²` over the depths `σ ≥ σ₀` the mean of a pass is at most a constant times `√c`.
* **`mean_light_finite`**: if the light, the cut and the spread hold at every pass and `Σ √c_n < ∞`, the mean of the whole light is finite.
* **`uncut_mean_infinite`**: without the cut the mean of one pass is infinite, at equal sides. So what decides is that a universe that starts away
  from Taub's is kept away.
* The spread. Volumes in the logarithms of the sides grow by the square of the fall of the expansion `P`, and `P` is controlled by the pairing
  `S P − ∑ bᵢ bᵢ'` of the sides with their velocities, a constant of the free motion: **`hasDerivAt_pairing`**; **`two_wall_sign`**: with one or two
  walls its change has one sign.

In plain words:  each time round, a universe that began away from the special ones is pushed further from them, so its chances of a very long stay add up
                 to something finite.
Shape:           a step that leaves one state alone (Taub's universes), and how much the rest is kept from it.
Searched:        `@billiard`, `@gap`, `@horizon`, `k / (w ^ 2 + a ^ 2)`, poisson kernel, `density lam`, `lintegral_tsum`, Borel–Cantelli, `dewitt b`,
                 `sumB b t * expan v t`, `∑ i, b i t * v i t`, dilation, `1 / Real.sinh`.
Same as:         the peak `δ/r²` is Poisson's kernel of the half-plane, as the density of a prime is Poisson's kernel of the disc
                 (`RH.DensityFunctional.density`, `poissonK`; area `2π` at every width, `RH.DensityFabric.integral_poissonK_sym`; here `π` over the width).
                 The pairing is `−½` the rate of `RH.GravityLaw.DeWittWave.dewitt` on the sides (`hasDerivAt_size`), whose sign `Rescaled.inside` uses.
                 The averaged light is the kernel `KA` of the trace formula (`WaveJoin.lean`). For the sum over the passes: opened `DensityFabric`,
                 `KissingSlope`, `TraceOrbits`; none sums square roots of a cut.

**Triviality check.** `mean_light_finite` has three hypotheses about the universes; the content is that they are enough, at the exponent where the
estimate with `w` alone fails. `uncut_mean_infinite` shows that the second one cannot be dropped.

What is not here, and is used only on paper: Brehm's Proposition 5.3 and Theorem 2, the growth of volumes, and the third wall in the pairing. So
the answer to his question, that the mean is finite, is not a theorem of this file: `mean_light_finite` is the step from those facts to it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open Real (exp sinh cosh)
open Filter Set MeasureTheory
open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open scoped Topology ENNReal NNReal

/-! ## 1. One pass near a Taub point -/

/-- `sinh (|Δ|/2)`. -/
def gapS (Δ : ℝ) : ℝ := sinh (|Δ| / 2)

/-- The squared distance `r²` from Taub's universes at a pass `(σ, Δ, w)`. -/
def passR2 (p : ℝ × ℝ × ℝ) : ℝ := p.2.2 ^ 2 + (exp (-p.1 / 2) * gapS p.2.1) ^ 2

/-- `δ/r²`. -/
def passLight (p : ℝ × ℝ × ℝ) : ℝ := exp (-p.1 / 2) / passR2 p

/-- `δ/r²` where `δ ≤ c r`, and `0` elsewhere. -/
def cutLight (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := if exp (-p.1 / 2) ^ 2 ≤ c ^ 2 * passR2 p then passLight p else 0

theorem cutLight_of_le {c : ℝ} {p : ℝ × ℝ × ℝ} (h : exp (-p.1 / 2) ^ 2 ≤ c ^ 2 * passR2 p) : cutLight c p = passLight p := if_pos h

theorem cutLight_of_not {c : ℝ} {p : ℝ × ℝ × ℝ} (h : ¬exp (-p.1 / 2) ^ 2 ≤ c ^ 2 * passR2 p) : cutLight c p = 0 := if_neg h

theorem gapS_pos {Δ : ℝ} (h : Δ ≠ 0) : 0 < gapS Δ := Real.sinh_pos_iff.2 (by have := abs_pos.2 h; linarith)

theorem continuous_gapS : Continuous gapS := by unfold gapS; fun_prop

theorem measurable_passR2 : Measurable passR2 := by
  have := continuous_gapS.measurable
  unfold passR2
  fun_prop

theorem measurable_passLight : Measurable passLight := by
  unfold passLight
  exact Measurable.div (by fun_prop) measurable_passR2

theorem measurable_cutLight (c : ℝ) : Measurable (cutLight c) := by
  unfold cutLight
  exact Measurable.ite (measurableSet_le (by fun_prop) (measurable_passR2.const_mul _)) measurable_passLight measurable_const

theorem lintegral_lorentz {k a : ℝ} (hk : 0 ≤ k) (ha : 0 < a) :
    ∫⁻ w : ℝ, ENNReal.ofReal (k / (w ^ 2 + a ^ 2)) = ENNReal.ofReal (k * Real.pi / a) := by
  have e : (fun w : ℝ => k / (w ^ 2 + a ^ 2)) = fun w => k / a ^ 2 * (1 + (w / a) ^ 2)⁻¹ := by
    funext w
    have h1 : w ^ 2 + a ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (w / a) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hi : Integrable fun w : ℝ => k / (w ^ 2 + a ^ 2) := by
    rw [e]; exact (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => by positivity), e, integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) a, integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  congr 1
  field_simp

/-- The whole integral of `δ/r²` over the velocity difference: `π / sinh (|Δ|/2)`. -/
theorem uncut_integral {Δ : ℝ} (hΔ : Δ ≠ 0) (σ : ℝ) :
    ∫⁻ w, ENNReal.ofReal (passLight (σ, Δ, w)) = ENNReal.ofReal (Real.pi / gapS Δ) := by
  have hδ := Real.exp_pos (-σ / 2)
  have hS := gapS_pos hΔ
  have h1 := lintegral_lorentz hδ.le (mul_pos hδ hS)
  rw [show exp (-σ / 2) * Real.pi / (exp (-σ / 2) * gapS Δ) = Real.pi / gapS Δ by field_simp] at h1
  exact h1

/-- **The integral of one pass over the velocity difference, with the cut `δ ≤ c r`**: at most the geometric mean of `2πc` and `π / sinh (|Δ|/2)`. -/
theorem cut_integral_le {c Δ : ℝ} (hc : 0 < c) (hΔ : Δ ≠ 0) (σ : ℝ) :
    ∫⁻ w, ENNReal.ofReal (cutLight c (σ, Δ, w)) ≤ ENNReal.ofReal (√c * (Real.pi * √(2 / gapS Δ))) := by
  have hδ := Real.exp_pos (-σ / 2)
  have hS := gapS_pos hΔ
  set δ := exp (-σ / 2) with hδdef
  have hr : ∀ w : ℝ, 0 < w ^ 2 + (δ * gapS Δ) ^ 2 := fun w => by positivity
  have h1 : ∫⁻ w, ENNReal.ofReal (cutLight c (σ, Δ, w)) ≤ ENNReal.ofReal (Real.pi / gapS Δ) := by
    rw [← uncut_integral hΔ σ]
    refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
    by_cases g : exp (-(σ, Δ, w).1 / 2) ^ 2 ≤ c ^ 2 * passR2 (σ, Δ, w)
    · exact (cutLight_of_le g).le
    · rw [cutLight_of_not g]
      exact (div_pos hδ (hr w)).le
  have h2 : ∫⁻ w, ENNReal.ofReal (cutLight c (σ, Δ, w)) ≤ ENNReal.ofReal (2 * Real.pi * c) := by
    have h3 := lintegral_lorentz (k := 2 * δ) (by positivity) (div_pos hδ hc)
    rw [show 2 * δ * Real.pi / (δ / c) = 2 * Real.pi * c by field_simp] at h3
    rw [← h3]
    refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
    by_cases g : exp (-(σ, Δ, w).1 / 2) ^ 2 ≤ c ^ 2 * passR2 (σ, Δ, w)
    · rw [cutLight_of_le g]
      show δ / (w ^ 2 + (δ * gapS Δ) ^ 2) ≤ 2 * δ / (w ^ 2 + (δ / c) ^ 2)
      have h : δ ^ 2 ≤ c ^ 2 * (w ^ 2 + (δ * gapS Δ) ^ 2) := g
      rw [div_le_div_iff₀ (hr w) (by positivity)]
      have h4 : (δ / c) ^ 2 ≤ w ^ 2 + (δ * gapS Δ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg (δ * gapS Δ)]
    · rw [cutLight_of_not g]
      positivity
  have h5 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x ≤ √(x * y) := fun {x y} hx hxy => Real.le_sqrt_of_sq_le (by nlinarith)
  have e : √c * (Real.pi * √(2 / gapS Δ)) = √(2 * Real.pi * c * (Real.pi / gapS Δ)) := by
    rw [show 2 * Real.pi * c * (Real.pi / gapS Δ) = c * (Real.pi ^ 2 * (2 / gapS Δ)) by ring, Real.sqrt_mul hc.le,
      Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
  rw [e]
  have hp1 : 0 ≤ 2 * Real.pi * c := by positivity
  have hp2 : 0 ≤ Real.pi / gapS Δ := by positivity
  rcases le_total (2 * Real.pi * c) (Real.pi / gapS Δ) with h | h
  · exact h2.trans (ENNReal.ofReal_le_ofReal (h5 hp1 h))
  · exact h1.trans (ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact h5 hp2 h))

/-! ## 2. The distance of the two sides -/

/-- `∫ π √(2 / sinh (|Δ|/2)) dΔ`. -/
def gapConst : ℝ≥0∞ := ∫⁻ Δ : ℝ, ENNReal.ofReal (Real.pi * √(2 / gapS Δ))

theorem sqrt_gap_le {x : ℝ} (hx : 0 < x) : √(2 / sinh (x / 2)) ≤ √8 * (x ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * x ^ (1 : ℝ))) := by
  have h1 : x / 4 * exp (x / 4) ≤ sinh (x / 2) := by
    have e : sinh (x / 2) = 2 * sinh (x / 4) * cosh (x / 4) := by rw [← Real.sinh_two_mul]; congr 1; ring
    have h2 : x / 4 ≤ sinh (x / 4) := Real.self_le_sinh_iff.2 (by positivity)
    have h3 : exp (x / 4) / 2 ≤ cosh (x / 4) := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(x / 4))]
    rw [e]
    have := mul_le_mul h2 h3 (by positivity) (by linarith)
    linarith
  have hpos : 0 < x / 4 * exp (x / 4) := by positivity
  have e1 : x ^ (-(1 / 2) : ℝ) = (√x)⁻¹ := by rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  rw [e1, Real.rpow_one]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e2 : (√8 * ((√x)⁻¹ * exp (-(1 / 8) * x))) ^ 2 = 2 / (x / 4 * exp (x / 4)) := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(1 / 8) * x) = -(x / 4) by push_cast; ring, Real.exp_neg]
    field_simp
    norm_num
  rw [e2]
  exact div_le_div_of_nonneg_left (by norm_num) hpos h1

theorem gapConst_lt_top : gapConst < ∞ := by
  set h : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * exp (-(1 / 8) * x ^ (1 : ℝ)) with hh
  have h0 : IntegrableOn h (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos (by norm_num)
  have hp : IntegrableOn (fun x => h |x|) (Ioi 0) := h0.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hm : IntegrableOn (fun x => h |x|) (Iio 0) := by
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x => h |x|) (s := Ioi 0)).2 hp
    have e1 : (fun x => h |x|) ∘ Neg.neg = fun x => h |x| := by funext x; simp
    have e2 : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    rwa [e1, e2] at h1
  have hall : Integrable fun x => h |x| := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact hm.union ((integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 hp)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hall.const_mul (Real.pi * √8)).lintegral_lt_top
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hx
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (sqrt_gap_le (abs_pos.2 hx)) Real.pi_pos.le
  rw [mul_assoc]
  exact this

/-! ## 3. The depth, and the mean of one pass -/

/-- The density `M/σ²` over the depths `σ ≥ σ₀`. -/
def depth (M σ₀ σ : ℝ) : ℝ≥0∞ := (Ici σ₀).indicator (fun σ => ENNReal.ofReal (M * σ ^ (-2 : ℝ))) σ

theorem measurable_depth (M σ₀ : ℝ) : Measurable (depth M σ₀) := by
  unfold depth
  exact Measurable.indicator (by fun_prop) measurableSet_Ici

/-- The measure `M/σ² dσ dΔ dw` over the depths `σ ≥ σ₀`. -/
def spread (M σ₀ : ℝ) : Measure (ℝ × ℝ × ℝ) := volume.withDensity fun p => depth M σ₀ p.1

/-- `∫ depth`. -/
def depthConst (M σ₀ : ℝ) : ℝ≥0∞ := ∫⁻ σ, depth M σ₀ σ

theorem depthConst_lt_top (M : ℝ) {σ₀ : ℝ} (h : 0 < σ₀) : depthConst M σ₀ < ∞ := by
  have h1 : IntegrableOn (fun σ : ℝ => M * σ ^ (-2 : ℝ)) (Ici σ₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 ((integrableOn_Ioi_rpow_of_lt (by norm_num) h).const_mul M)
  unfold depthConst depth
  rw [lintegral_indicator measurableSet_Ici]
  exact h1.lintegral_lt_top

/-- **The mean of one pass, with the cut `δ ≤ c r`, is at most a constant times `√c`.** -/
theorem section_mean_le {c : ℝ} (hc : 0 < c) (M σ₀ : ℝ) :
    ∫⁻ p, ENNReal.ofReal (cutLight c p) ∂spread M σ₀ ≤ ENNReal.ofReal √c * (gapConst * depthConst M σ₀) := by
  have hm : Measurable fun p => ENNReal.ofReal (cutLight c p) := (measurable_cutLight c).ennreal_ofReal
  have hd : Measurable fun p : ℝ × ℝ × ℝ => depth M σ₀ p.1 := (measurable_depth M σ₀).comp measurable_fst
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have inner : ∀ σ : ℝ, ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (cutLight c (σ, q)) ≤ ENNReal.ofReal √c * gapConst := fun σ => by
    have hq : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (cutLight c (σ, q)) := hm.comp (measurable_const.prodMk measurable_id)
    rw [Measure.volume_eq_prod, lintegral_prod _ hq.aemeasurable, gapConst, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hne] with Δ hΔ
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact cut_integral_le hc hΔ σ
  rw [spread, lintegral_withDensity_eq_lintegral_mul _ hd hm, Measure.volume_eq_prod, lintegral_prod _ (hd.mul hm).aemeasurable]
  calc ∫⁻ σ : ℝ, ∫⁻ q : ℝ × ℝ, depth M σ₀ σ * ENNReal.ofReal (cutLight c (σ, q))
      = ∫⁻ σ : ℝ, depth M σ₀ σ * ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (cutLight c (σ, q)) :=
        lintegral_congr fun σ => lintegral_const_mul _ (hm.comp (measurable_const.prodMk measurable_id))
    _ ≤ ∫⁻ σ : ℝ, depth M σ₀ σ * (ENNReal.ofReal √c * gapConst) := lintegral_mono fun σ => mul_le_mul_right (inner σ) _
    _ = ENNReal.ofReal √c * (gapConst * depthConst M σ₀) := by
        rw [lintegral_mul_const _ (measurable_depth M σ₀), depthConst]; ring

/-! ## 4. All the passes -/

/-- **The mean of the whole light is finite** if at every pass: the light is at most a constant times `δ/r²`; `δ ≤ c_n r`; the universes are spread
over the passes with a density at most `M/σ²`; and `Σ √c_n` converges. -/
theorem mean_light_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} {Φ : ℕ → X → ℝ × ℝ × ℝ} (hΦ : ∀ n, Measurable (Φ n))
    {light : ℕ → X → ℝ≥0∞} (hl : ∀ n, AEMeasurable (light n) μ) {A : ℝ≥0}
    (h1 : ∀ n, ∀ᵐ x ∂μ, light n x ≤ A * ENNReal.ofReal (passLight (Φ n x))) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (h2 : ∀ n, ∀ᵐ x ∂μ, exp (-(Φ n x).1 / 2) ^ 2 ≤ c n ^ 2 * passR2 (Φ n x)) {M σ₀ : ℝ} (hσ : 0 < σ₀)
    (h3 : ∀ n, μ.map (Φ n) ≤ spread M σ₀) (h4 : Summable fun n => √(c n)) :
    ∫⁻ x, ∑' n, light n x ∂μ < ∞ := by
  set K := (A : ℝ≥0∞) * (gapConst * depthConst M σ₀) with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top gapConst_lt_top.ne (depthConst_lt_top M hσ).ne)
  have hn : ∀ n, ∫⁻ x, light n x ∂μ ≤ ENNReal.ofReal √(c n) * K := fun n => by
    have hm : Measurable fun p => ENNReal.ofReal (cutLight (c n) p) := (measurable_cutLight (c n)).ennreal_ofReal
    calc ∫⁻ x, light n x ∂μ ≤ ∫⁻ x, A * ENNReal.ofReal (cutLight (c n) (Φ n x)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h1 n, h2 n] with x g1 g2
          rwa [cutLight_of_le g2]
      _ = A * ∫⁻ x, ENNReal.ofReal (cutLight (c n) (Φ n x)) ∂μ := lintegral_const_mul _ (hm.comp (hΦ n))
      _ = A * ∫⁻ p, ENNReal.ofReal (cutLight (c n) p) ∂μ.map (Φ n) := by rw [lintegral_map hm (hΦ n)]
      _ ≤ A * ∫⁻ p, ENNReal.ofReal (cutLight (c n) p) ∂spread M σ₀ := mul_le_mul_right (lintegral_mono' (h3 n) le_rfl) _
      _ ≤ A * (ENNReal.ofReal √(c n) * (gapConst * depthConst M σ₀)) := mul_le_mul_right (section_mean_le (hc n) M σ₀) _
      _ = ENNReal.ofReal √(c n) * K := by rw [hK]; ring
  rw [lintegral_tsum hl]
  refine (ENNReal.tsum_le_tsum hn).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.sqrt_nonneg _) h4]; exact ENNReal.ofReal_lt_top) hKt.lt_top

/-- **Without the cut the mean of one pass is infinite**, already over the sides at a distance `0 < Δ < 1`. -/
theorem uncut_mean_infinite (σ : ℝ) : ∫⁻ Δ in Ioo (0 : ℝ) 1, ∫⁻ w, ENNReal.ofReal (passLight (σ, Δ, w)) = ∞ := by
  by_contra hne
  have hlt := lt_top_iff_ne_top.2 hne
  have h1 : ∫⁻ Δ in Ioo (0 : ℝ) 1, ENNReal.ofReal Δ⁻¹ < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun Δ hΔ => ?_) hlt
    rw [uncut_integral hΔ.1.ne' σ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS := gapS_pos hΔ.1.ne'
    have h2 : gapS Δ ≤ Δ := by
      have hx : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by linarith [hΔ.1])]; linarith [hΔ.2]
      have a1 := (abs_le.1 (Real.abs_exp_sub_one_le hx)).2
      have a2 := (abs_le.1 (Real.abs_exp_sub_one_le (by rwa [abs_neg] : |-(Δ / 2)| ≤ 1))).1
      rw [abs_of_pos (by linarith [hΔ.1])] at a1
      rw [abs_neg, abs_of_pos (by linarith [hΔ.1])] at a2
      rw [gapS, abs_of_pos hΔ.1, Real.sinh_eq]
      linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hΔ.1 hS]
    nlinarith [Real.pi_gt_three, hΔ.1]
  have h3 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact h1
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => inv_nonneg.2 hx.1.le)
  have h4 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h3
  rcases intervalIntegrable_inv_iff.1 h4 with h | h
  · exact zero_ne_one h
  · exact h (left_mem_uIcc)

/-! ## 5. The pairing of the sides with their velocities -/

/-- `S P − ∑ bᵢ bᵢ'`, the DeWitt pairing of the logarithms of the sides with their velocities. -/
def pairing (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := sumB b t * expan v t - (b 0 t * v 0 t + b 1 t * v 1 t + b 2 t * v 2 t)

/-- The pairing is `−½` times the rate at which the DeWitt form of the logarithms of the sides changes: size times speed. -/
theorem hasDerivAt_size {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) {t : ℝ} (ht : t < t₀) :
    HasDerivAt (fun t => dewitt fun i => b i t) (-2 * pairing b v t) t := by
  have d := h.d1 t ht
  have e : (fun t => dewitt fun i => b i t) = fun t => -2 * (b 0 t * b 1 t + b 1 t * b 2 t + b 2 t * b 0 t) := by
    funext s; rw [dewitt_eq]
  rw [e]
  refine ((((d 0).fun_mul (d 1)).fun_add ((d 1).fun_mul (d 2))).fun_add ((d 2).fun_mul (d 0))).const_mul (-2) |>.congr_deriv ?_
  unfold pairing sumB expan
  ring

/-- **The pairing changes only at the walls.** -/
theorem hasDerivAt_pairing {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) {t : ℝ} (ht : t < t₀) :
    HasDerivAt (pairing b v) (pot b t +
      (b 0 t * exp (2 * b 0 t) * (exp (2 * b 0 t) - exp (2 * b 1 t) - exp (2 * b 2 t)) +
        b 1 t * exp (2 * b 1 t) * (exp (2 * b 1 t) - exp (2 * b 0 t) - exp (2 * b 2 t)) +
        b 2 t * exp (2 * b 2 t) * (exp (2 * b 2 t) - exp (2 * b 0 t) - exp (2 * b 1 t)))) t := by
  have d := fun i => (h.d1 t ht i).fun_mul (h.d2 t ht i)
  have h1 := ((h.hasDerivAt_sumB ht).fun_mul (h.hasDerivAt_expan ht)).fun_sub (((d 0).fun_add (d 1)).fun_add (d 2))
  refine h1.congr_deriv ?_
  have h2 := h.sum_sq ht
  have hV : pot b t = _ := wallPot_eq fun k => b k t
  rw [wallForce_zero, wallForce_one, wallForce_two]
  rw [hV] at h2 ⊢
  unfold expan sumB at *
  linear_combination -h2

/-- **With one or two walls the change of the pairing has one sign**, once the logarithms of the sides are below `−1`: here `x, y` are the two
logarithms, and the third wall is absent. -/
theorem two_wall_sign {x y : ℝ} (hx : x ≤ -1) (hy : y ≤ -1) :
    1 / 2 * exp (2 * x) ^ 2 + 1 / 2 * exp (2 * y) ^ 2 - exp (2 * x) * exp (2 * y) +
      (x * exp (2 * x) * (exp (2 * x) - exp (2 * y)) + y * exp (2 * y) * (exp (2 * y) - exp (2 * x))) ≤ 0 := by
  have key : ∀ {p q : ℝ}, p ≤ q → q ≤ -1 → (1 / 2 + q) * exp (2 * q) ≤ (1 / 2 + p) * exp (2 * p) := fun {p q} hpq hq => by
    have h1 : exp (2 * q) = exp (2 * p) * exp (2 * (q - p)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (2 * (q - p))
    have h3 := Real.exp_pos (2 * p)
    have h4 : (1 / 2 + q) * exp (2 * (q - p)) ≤ 1 / 2 + p := by nlinarith
    rw [h1]
    nlinarith
  have e : 1 / 2 * exp (2 * x) ^ 2 + 1 / 2 * exp (2 * y) ^ 2 - exp (2 * x) * exp (2 * y) +
      (x * exp (2 * x) * (exp (2 * x) - exp (2 * y)) + y * exp (2 * y) * (exp (2 * y) - exp (2 * x))) =
      (exp (2 * x) - exp (2 * y)) * ((1 / 2 + x) * exp (2 * x) - (1 / 2 + y) * exp (2 * y)) := by ring
  rw [e]
  rcases le_total x y with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith))) (sub_nonneg.2 (key h hy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (sub_nonpos.2 (key h hx))

end RH.LightTravel

end
