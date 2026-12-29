import Vendor.Whole.Dec28.DensityFabric.CriticalLine
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The joint law of all the primes' densities converges weakly to the Satake point

Tom, 2026-12-28: "do the weak convergence on the full torus", after `AllPrimes.lean` proved the limit at `σ → 0` only against
products of one-prime test functions.

**The laws.** Put the angle of the prime `p` on the unit circle, `z_p = e^{iθ}`. `primeLaw lam σ p`: for `σ > 0`, the law of
`e^{iθ}` when `θ ∈ (0, 2π]` has the density `ρ_p(θ)/2π` (`RH.DensityFunctional.density`), a probability measure on `ℂ`
(`primeLaw_isProb`). `jointLaw lam σ = Measure.infinitePi (primeLaw lam σ)`: the product over all the primes, a probability measure
on `ℂ^ℙ` (Mathlib's `Measure.infinitePi`), carried by the torus `∏_p S¹` (`jointLaw_torus`). `satakePoint lam`: the point
`(e^{iθ_p})_p` of the torus.

**The limit.**
* `norm_exp_sub_sq`: `‖e^{iθ} − e^{iφ}‖² = 2 − 2 cos(θ − φ)`.
* **`primeLaw_far_le`**: the law of `p` gives the set at distance `≥ δ` from `e^{iθ_p}` at most `2 sinh(σ log p)/δ²`, since there
  `cos(θ − θ_p) ≤ 1 − δ²/2` and the density is `sinh ε/(cosh ε − cos(θ − θ_p))` (`poissonK_exp`).
* **`jointLaw_integral_tendsto`**: for every bounded continuous `F` on `ℂ^ℙ`, `∫ F d(jointLaw σ) → F(satakePoint)` as `σ → 0⁺`.
  Only the continuity of `F` at the one point is used: a neighbourhood of it in the product topology constrains finitely many
  primes, and the law of the rest is irrelevant.
* **`jointLaw_tendsto_dirac`**: as probability measures on `ℂ^ℙ` with the topology of weak convergence, `jointLaw σ → δ_{satakePoint}`.

**What it teaches.** At `σ → 0`, Hartnoll and Yang's line `Re s = ½`, the joint law of the angles of all the primes is a point:
the wave's Satake point on the torus of all the primes. Hohenberg–Kohn (`RH.DensityFunctional.hohenberg_kohn`) says that point
fixes the wave, so at that line the joint density of every prime together is the wave, exactly.

**Triviality check.** The product measure is Mathlib's; the content is `primeLaw_far_le` (each law concentrates at the rate
`sinh(σ log p)`) and the reduction of a neighbourhood of a point in `ℂ^ℙ` to finitely many coordinates (`nhds_pi`, `Filter.mem_pi'`).
No rate is uniform over the primes, and none is needed: the test function sees finitely many. Not here: a rate for the convergence,
or the law at `σ > 0` against the Sato–Tate law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology Set MeasureTheory ENNReal
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle)

/-! ## 1. The law of one prime on the circle -/

/-- The point `e^{iθ}` of the unit circle. -/
def circ (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

theorem measurable_circ : Measurable circ := continuous_circ.measurable

theorem norm_circ (θ : ℝ) : ‖circ θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- `‖e^{iθ} − e^{iφ}‖² = 2 − 2 cos(θ − φ)`. -/
theorem norm_exp_sub_sq (θ φ : ℝ) : ‖circ θ - circ φ‖ ^ 2 = 2 - 2 * Real.cos (θ - φ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circ, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ

/-- The measure of the angle: `ρ_p(θ)/2π dθ` on `(0, 2π]`. -/
def angleLaw (lam : ℕ → ℂ) (σ : ℝ) (p : Nat.Primes) : Measure ℝ :=
  (volume.restrict (Ioc 0 (2 * π))).withDensity fun θ => ENNReal.ofReal (density lam σ (p : ℕ) θ / (2 * π))

/-- **The law of the prime `p`** on the unit circle in `ℂ`: the image of `angleLaw` under `θ ↦ e^{iθ}` for `σ > 0`, and the point mass
at `e^{iθ_p}` otherwise. -/
def primeLaw (lam : ℕ → ℂ) (σ : ℝ) (p : Nat.Primes) : Measure ℂ :=
  if 0 < σ then (angleLaw lam σ p).map circ else Measure.dirac (circ (angle lam (p : ℕ)))

/-- **The Satake point**: `(e^{iθ_p})_p`, a point of the torus of all the primes. -/
def satakePoint (lam : ℕ → ℂ) : Nat.Primes → ℂ := fun p => circ (angle lam (p : ℕ))

/-- **The joint law of all the primes**: the product of the laws of the primes, on `ℂ^ℙ`. -/
def jointLaw (lam : ℕ → ℂ) (σ : ℝ) : Measure (Nat.Primes → ℂ) := Measure.infinitePi (primeLaw lam σ)

theorem density_eq_exp {lam : ℕ → ℂ} {σ : ℝ} (p : Nat.Primes) (θ : ℝ) :
    density lam σ (p : ℕ) θ = poissonK (Real.exp (-(σ * Real.log (p : ℕ)))) (θ - angle lam (p : ℕ)) := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  show poissonK (((p : ℕ) : ℝ) ^ (-σ)) _ = _
  rw [Real.rpow_def_of_pos hp0]
  congr 2
  ring

theorem angleLaw_univ {lam : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) : angleLaw lam σ p univ = 1 := by
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem p.2 hσ
  have hπ := Real.pi_pos
  have hc : Continuous fun θ => density lam σ (p : ℕ) θ / (2 * π) :=
    ((RH.PrimeLayer.continuous_poissonK r0.le r1).comp (continuous_id.sub continuous_const)).div_const _
  have hint : IntegrableOn (fun θ => density lam σ (p : ℕ) θ / (2 * π)) (Ioc 0 (2 * π)) :=
    (hc.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * π))] fun θ => density lam σ (p : ℕ) θ / (2 * π) :=
    Eventually.of_forall fun θ => div_nonneg (RH.DensityFunctional.density_pos lam p.2 hσ θ).le (by positivity)
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_div, ← intervalIntegral.integral_of_le (by positivity)]
  have h := RH.DensityFunctional.integral_poissonK_shift r0.le r1 (angle lam (p : ℕ))
  show ENNReal.ofReal ((∫ θ in (0 : ℝ)..2 * π, poissonK (((p : ℕ) : ℝ) ^ (-σ)) (θ - angle lam (p : ℕ))) / (2 * π)) = 1
  rw [h, div_self (by positivity), ENNReal.ofReal_one]

instance primeLaw_isProb (lam : ℕ → ℂ) (σ : ℝ) (p : Nat.Primes) : IsProbabilityMeasure (primeLaw lam σ p) := by
  unfold primeLaw
  split_ifs with hσ
  · have : IsProbabilityMeasure (angleLaw lam σ p) := ⟨angleLaw_univ hσ p⟩
    exact Measure.isProbabilityMeasure_map measurable_circ.aemeasurable
  · infer_instance

instance jointLaw_isProb (lam : ℕ → ℂ) (σ : ℝ) : IsProbabilityMeasure (jointLaw lam σ) := by
  unfold jointLaw
  infer_instance

/-- **The law of a prime concentrates at its Satake angle**: for `σ > 0` and `δ > 0` it gives the set at distance at least `δ` from
`e^{iθ_p}` at most `2 sinh(σ log p)/δ²`. -/
theorem primeLaw_far_le {lam : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ) :
    primeLaw lam σ p {z | δ ≤ dist z (circ (angle lam (p : ℕ)))} ≤
      ENNReal.ofReal (2 * Real.sinh (σ * Real.log (p : ℕ)) / δ ^ 2) := by
  have hπ := Real.pi_pos
  have hl : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  set ε := σ * Real.log (p : ℕ) with hεdef
  have hε : 0 < ε := mul_pos hσ hl
  have hsh : 0 ≤ Real.sinh ε := (Real.sinh_pos_iff.2 hε).le
  have hA : MeasurableSet {z : ℂ | δ ≤ dist z (circ (angle lam (p : ℕ)))} :=
    measurableSet_le measurable_const (measurable_id.dist measurable_const)
  set S : Set ℝ := circ ⁻¹' {z : ℂ | δ ≤ dist z (circ (angle lam (p : ℕ)))} with hSdef
  have hS : MeasurableSet S := measurable_circ hA
  -- the bound on the density away from the angle
  have hbound : ∀ θ ∈ S, density lam σ (p : ℕ) θ / (2 * π) ≤ 2 * Real.sinh ε / δ ^ 2 / (2 * π) := by
    intro θ hθ
    have hd : δ ≤ ‖circ θ - circ (angle lam (p : ℕ))‖ := by
      have := hθ; simp only [hSdef, mem_preimage, mem_ofPred_eq, dist_eq_norm] at this; exact this
    have h2 : δ ^ 2 ≤ 2 - 2 * Real.cos (θ - angle lam (p : ℕ)) := by
      rw [← norm_exp_sub_sq]
      exact pow_le_pow_left₀ hδ.le hd 2
    have hD : δ ^ 2 / 2 ≤ Real.cosh ε - Real.cos (θ - angle lam (p : ℕ)) := by linarith [Real.one_le_cosh ε]
    have hδ2 : 0 < δ ^ 2 / 2 := by positivity
    rw [density_eq_exp, ← hεdef, poissonK_exp hε]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (lt_of_lt_of_le hδ2 hD) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD hsh]
  unfold primeLaw
  rw [if_pos hσ, Measure.map_apply measurable_circ hA, angleLaw, withDensity_apply _ hS, Measure.restrict_restrict hS]
  calc ∫⁻ θ in S ∩ Ioc 0 (2 * π), ENNReal.ofReal (density lam σ (p : ℕ) θ / (2 * π))
      ≤ ∫⁻ θ in S ∩ Ioc 0 (2 * π), ENNReal.ofReal (2 * Real.sinh ε / δ ^ 2 / (2 * π)) :=
        setLIntegral_mono measurable_const fun θ hθ => ENNReal.ofReal_le_ofReal (hbound θ hθ.1)
    _ = ENNReal.ofReal (2 * Real.sinh ε / δ ^ 2 / (2 * π)) * volume (S ∩ Ioc 0 (2 * π)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (2 * Real.sinh ε / δ ^ 2 / (2 * π)) * volume (Ioc (0 : ℝ) (2 * π)) :=
        by gcongr; exact inter_subset_right
    _ = ENNReal.ofReal (2 * Real.sinh ε / δ ^ 2) := by
        rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The bound tends to `0` as `σ → 0⁺`. -/
theorem primeLaw_far_tendsto (lam : ℕ → ℂ) (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun σ => (primeLaw lam σ p {z | δ ≤ dist z (circ (angle lam (p : ℕ)))}).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun σ : ℝ => 2 * Real.sinh (σ * Real.log (p : ℕ)) / δ ^ 2 := by fun_prop
  have h0 : Tendsto (fun σ : ℝ => 2 * Real.sinh (σ * Real.log (p : ℕ)) / δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun σ => ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 0 < σ := hσ
  have hl : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hnn : 0 ≤ 2 * Real.sinh (σ * Real.log (p : ℕ)) / δ ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (Real.sinh_pos_iff.2 (mul_pos hσ' hl)).le) (by positivity)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (primeLaw_far_le (lam := lam) hσ' p hδ)
  rwa [ENNReal.toReal_ofReal hnn] at this

/-! ## 2. The joint law -/

/-- **The joint law is carried by the torus**: almost every point of `ℂ^ℙ` has every coordinate on the unit circle. -/
theorem jointLaw_torus (lam : ℕ → ℂ) (σ : ℝ) : jointLaw lam σ {z : Nat.Primes → ℂ | ∀ p, ‖z p‖ = 1}ᶜ = 0 := by
  have e : {z : Nat.Primes → ℂ | ∀ p, ‖z p‖ = 1}ᶜ = ⋃ p : Nat.Primes, Function.eval p ⁻¹' {w : ℂ | ‖w‖ ≠ 1} := by
    ext z; simp
  rw [e]
  refine measure_iUnion_null fun p => ?_
  have hB : MeasurableSet {w : ℂ | ‖w‖ ≠ 1} := (measurableSet_singleton (1 : ℝ)).preimage measurable_norm |>.compl
  rw [jointLaw, (measurePreserving_eval_infinitePi (primeLaw lam σ) p).measure_preimage hB.nullMeasurableSet]
  unfold primeLaw
  split_ifs with hσ
  · rw [Measure.map_apply measurable_circ hB]
    have : circ ⁻¹' {w : ℂ | ‖w‖ ≠ 1} = ∅ := by ext θ; simp [norm_circ]
    rw [this, measure_empty]
  · rw [Measure.dirac_apply' _ hB, indicator_of_notMem (by simp [norm_circ])]

/-- **The joint law of all the primes converges weakly to the Satake point**: for every bounded continuous `F` on `ℂ^ℙ`,
`∫ F d(jointLaw σ) → F(satakePoint)` as `σ → 0⁺`. -/
theorem jointLaw_integral_tendsto (lam : ℕ → ℂ) (F : BoundedContinuousFunction (Nat.Primes → ℂ) ℝ) :
    Tendsto (fun σ => ∫ z, F z ∂(jointLaw lam σ)) (𝓝[>] 0) (𝓝 (F (satakePoint lam))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- a cylinder neighbourhood of the Satake point on which `F` is within `η/2`
  have hU : {z | dist (F z) (F (satakePoint lam)) < η / 2} ∈ 𝓝 (satakePoint lam) :=
    F.continuous.continuousAt (Metric.ball_mem_nhds _ (by positivity))
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  have hball : ∀ p, ∃ δ > 0, Metric.ball (satakePoint lam p) δ ⊆ t p := fun p => Metric.mem_nhds_iff.1 (ht p)
  choose δ hδ hδt using hball
  set W : Set (Nat.Primes → ℂ) := ⋃ p ∈ I, Function.eval p ⁻¹' {w : ℂ | δ p ≤ dist w (satakePoint lam p)} with hWdef
  have hWm : MeasurableSet W := Finset.measurableSet_biUnion I fun p _ =>
    measurableSet_le measurable_const ((measurable_id.dist measurable_const).comp (measurable_pi_apply p))
  -- outside `W` the point is in the cylinder
  have hout : ∀ z, z ∉ W → dist (F z) (F (satakePoint lam)) < η / 2 := fun z hz => by
    refine hIt fun p hp => hδt p ?_
    simp only [hWdef, mem_iUnion, mem_preimage, mem_ofPred_eq, not_exists, not_le] at hz
    exact hz p hp
  set M := ‖F‖
  have hM : ∀ z, dist (F z) (F (satakePoint lam)) ≤ 2 * M := fun z => F.dist_le_two_norm z _
  -- the bound on the integral
  have hbd : ∀ σ, dist (∫ z, F z ∂(jointLaw lam σ)) (F (satakePoint lam)) ≤
      η / 2 + 2 * M * ∑ p ∈ I, (primeLaw lam σ p {w | δ p ≤ dist w (satakePoint lam p)}).toReal := by
    intro σ
    have hFi : Integrable F (jointLaw lam σ) := F.integrable _
    have hsub : (∫ z, F z ∂(jointLaw lam σ)) - F (satakePoint lam) = ∫ z, (F z - F (satakePoint lam)) ∂(jointLaw lam σ) := by
      rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul]
    have hpt : ∀ z, |F z - F (satakePoint lam)| ≤ η / 2 + 2 * M * W.indicator 1 z := fun z => by
      rw [← Real.dist_eq]
      by_cases hz : z ∈ W
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
        linarith [hM z]
      · rw [indicator_of_notMem hz, mul_zero, add_zero]
        exact (hout z hz).le
    have hind : Integrable (W.indicator (1 : (Nat.Primes → ℂ) → ℝ)) (jointLaw lam σ) := (integrable_const (1 : ℝ)).indicator hWm
    have hind2 : Integrable (fun z => 2 * M * W.indicator 1 z) (jointLaw lam σ) := hind.const_mul (2 * M)
    have hint2 : Integrable (fun z => η / 2 + 2 * M * W.indicator 1 z) (jointLaw lam σ) := (integrable_const _).add hind2
    have h1 : |∫ z, (F z - F (satakePoint lam)) ∂(jointLaw lam σ)| ≤ ∫ z, (η / 2 + 2 * M * W.indicator 1 z) ∂(jointLaw lam σ) :=
      (abs_integral_le_integral_abs).trans (integral_mono (hFi.sub (integrable_const _)).abs hint2 hpt)
    have h2 : ∫ z, (η / 2 + 2 * M * W.indicator 1 z) ∂(jointLaw lam σ) = η / 2 + 2 * M * (jointLaw lam σ).real W := by
      rw [integral_add (integrable_const _) hind2, integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_indicator_one hWm]
    have h3 : (jointLaw lam σ).real W ≤ ∑ p ∈ I, (primeLaw lam σ p {w | δ p ≤ dist w (satakePoint lam p)}).toReal := by
      rw [Measure.real]
      have hle : jointLaw lam σ W ≤ ∑ p ∈ I, primeLaw lam σ p {w | δ p ≤ dist w (satakePoint lam p)} := by
        refine (measure_biUnion_finset_le I _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        have hB : MeasurableSet {w : ℂ | δ p ≤ dist w (satakePoint lam p)} :=
          measurableSet_le measurable_const (measurable_id.dist measurable_const)
        exact (measurePreserving_eval_infinitePi (primeLaw lam σ) p).measure_preimage hB.nullMeasurableSet
      rw [← ENNReal.toReal_sum fun p _ => measure_ne_top _ _]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun p _ => measure_ne_top _ _) hle
    rw [Real.dist_eq, hsub]
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := by have : 0 ≤ 2 * M := by positivity
                  nlinarith [mul_le_mul_of_nonneg_left h3 this]
  -- the sum tends to `0`
  have hsum : Tendsto (fun σ => ∑ p ∈ I, (primeLaw lam σ p {w | δ p ≤ dist w (satakePoint lam p)}).toReal) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum I fun p _ => primeLaw_far_tendsto lam p (hδ p)
    simpa [satakePoint] using this
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      2 * M * ∑ p ∈ I, (primeLaw lam σ p {w | δ p ≤ dist w (satakePoint lam p)}).toReal < η / 2 := by
    have h := (hsum.const_mul (2 * M))
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (by positivity)
  filter_upwards [hev] with σ hσ
  linarith [hbd σ]

/-- The joint law as a point of the space of probability measures on `ℂ^ℙ`. -/
def jointProb (lam : ℕ → ℂ) (σ : ℝ) : ProbabilityMeasure (Nat.Primes → ℂ) := ⟨jointLaw lam σ, inferInstance⟩

/-- The point mass at the Satake point, as a probability measure. -/
def satakeProb (lam : ℕ → ℂ) : ProbabilityMeasure (Nat.Primes → ℂ) := ⟨Measure.dirac (satakePoint lam), inferInstance⟩

/-- **As probability measures, the joint law converges to the point mass at the Satake point**, in the topology of weak
convergence on `ℂ^ℙ`. -/
theorem jointLaw_tendsto_dirac (lam : ℕ → ℂ) : Tendsto (jointProb lam) (𝓝[>] 0) (𝓝 (satakeProb lam)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  have e : (∫ z, F z ∂((satakeProb lam : ProbabilityMeasure (Nat.Primes → ℂ)) : Measure (Nat.Primes → ℂ))) = F (satakePoint lam) :=
    integral_dirac' _ _ F.continuous.stronglyMeasurable
  rw [e]
  exact jointLaw_integral_tendsto lam F

end RH.DensityFabric
