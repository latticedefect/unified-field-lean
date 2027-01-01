import Mathlib

/-!
# How sharp an energy can be: spread times time is at least half a quantum

Mined from OpenAI's release of 31 December 2026, *Newtonian explosions and superlinear escape in quantum mechanics*, Theorem 9.4: if the lifetimes lie in an interval of length `L`, the spread of the energy is at least `πħ/L` in the limit, and the constant is attained. Here is the inequality under it, with no hypothesis.

A state that lives for the time `L` is an amplitude `f(t)` on `[0, L]`, `0` at both ends, and the energy is `iħ d/dt`. Its spread about `E = −ħc` is `ħ ‖f' − icf‖`.

* **`lowest_tone`**: `(π/L)² ∫‖f‖² ≤ ∫‖f'‖²` for `f` with `f(0) = f(L) = 0`, in every inner product space. The proof is one square: `‖f'‖² − k²‖f‖² = ‖f' − wf‖² + (w‖f‖²)'` with `w = −k tan k(t − L/2)`.
* **`half_quantum`**: `ħ · spread · L ≥ πħ = h/2`, about every energy.
* `half_quantum_sharp`: the lowest tone of the interval, `sin(πt/L)`, attains it.

The tree's flip between the two hands of light is `h/π = 2ħ` (`RH.ShannonGravity`, `StiffLattice`), and Heisenberg's bound for two spreads is `ħ/2`. This one is `h/2`: a length of time in place of a spread of time. They are three constants for three questions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EnergyTime

open Real MeasureTheory intervalIntegral Filter Topology
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f f' : ℝ → E} {L : ℝ}

/-- Below the lowest tone. -/
theorem below_tone (hL : 0 < L) (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) {k : ℝ} (hk0 : 0 < k) (hk : k < π / L) :
    k ^ 2 * ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..L, ‖f' t‖ ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hkL : k * L < π := (lt_div_iff₀ hL).1 hk
  let w : ℝ → ℝ := fun t => -(k * tan (k * (t - L / 2)))
  have cosne : ∀ t ∈ Set.uIcc 0 L, cos (k * (t - L / 2)) ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hL.le] at ht
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 hk0.le]
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 hk0.le]
  have dw : ∀ t ∈ Set.uIcc 0 L, HasDerivAt w (-(k ^ 2) - w t ^ 2) t := fun t ht => by
    have hct := cosne t ht
    have d1 : HasDerivAt (fun t => k * (t - L / 2)) k t := (((hasDerivAt_id t).sub_const (L / 2)).const_mul k).congr_deriv (by simp)
    have d2 := (((hasDerivAt_tan hct).comp t d1).const_mul k).neg
    refine d2.congr_deriv ?_
    have g : ∀ x : ℝ, cos x ≠ 0 → 1 / cos x ^ 2 = 1 + tan x ^ 2 := fun x hx => by
      rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq x]
    have e := g _ hct
    rw [e]; simp only [w]; ring
  have dF : ∀ t ∈ Set.uIcc 0 L, HasDerivAt (fun t => w t * ‖f t‖ ^ 2) ((-(k ^ 2) - w t ^ 2) * ‖f t‖ ^ 2 + w t * (2 * inner ℝ (f t) (f' t))) t := fun t ht => (dw t ht).mul (hf t).norm_sq
  have cw : ContinuousOn w (Set.uIcc 0 L) := fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have cn : ContinuousOn (fun t => ‖f t‖ ^ 2) (Set.uIcc 0 L) := (cf.norm.pow 2).continuousOn
  have ci : ContinuousOn (fun t => inner ℝ (f t) (f' t)) (Set.uIcc 0 L) := (cf.inner hc).continuousOn
  have cF : ContinuousOn (fun t => (-(k ^ 2) - w t ^ 2) * ‖f t‖ ^ 2 + w t * (2 * inner ℝ (f t) (f' t))) (Set.uIcc 0 L) :=
    ((continuousOn_const.sub (cw.pow 2)).mul cn).add (cw.mul (continuousOn_const.mul ci))
  have hI := integral_eq_sub_of_hasDerivAt dF cF.intervalIntegrable
  rw [h0, h1] at hI
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self] at hI
  have i1 : IntervalIntegrable (fun t => ‖f' t‖ ^ 2) volume 0 L := (hc.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => k ^ 2 * ‖f t‖ ^ 2) volume 0 L := ((cf.norm.pow 2).const_mul _).intervalIntegrable _ _
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..L, (‖f' t‖ ^ 2 - k ^ 2 * ‖f t‖ ^ 2 - ((-(k ^ 2) - w t ^ 2) * ‖f t‖ ^ 2 + w t * (2 * inner ℝ (f t) (f' t)))) := by
    refine integral_nonneg hL.le fun t _ => ?_
    have e : ‖f' t - w t • f t‖ ^ 2 = ‖f' t‖ ^ 2 - 2 * (w t * inner ℝ (f t) (f' t)) + w t ^ 2 * ‖f t‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖f' t - w t • f t‖]
  rw [integral_sub (i1.sub i2) cF.intervalIntegrable, hI, sub_zero, integral_sub i1 i2, intervalIntegral.integral_const_mul] at hpos
  linarith

/-- **The lowest tone of an interval**: `(π/L)² ∫‖f‖² ≤ ∫‖f'‖²`. -/
theorem lowest_tone (hL : 0 < L) (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) :
    (π / L) ^ 2 * ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..L, ‖f' t‖ ^ 2 := by
  have hp : 0 < π / L := div_pos pi_pos hL
  have h2 : Tendsto (fun k : ℝ => k ^ 2 * ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2) (𝓝[<] (π / L)) (𝓝 ((π / L) ^ 2 * ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2)) :=
    ((continuous_pow 2).mul_const _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with k hk using below_tone hL hf hc h0 h1 hk.1 hk.2

/-- The spread of `iħ d/dt` about `−ħc`, for a state `f` of norm `1` on `[0, L]`. -/
def spread (ħ L c : ℝ) (f f' : ℝ → ℂ) : ℝ := ħ * √(∫ t in (0 : ℝ)..L, ‖f' t - Complex.I * c * f t‖ ^ 2)

/-- **Spread times time is at least `πħ`, half a quantum**, whatever energy the spread is taken about. -/
theorem half_quantum {ħ : ℝ} (hħ : 0 ≤ ħ) (hL : 0 < L) {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) (hn : ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2 = 1) (c : ℝ) : π * ħ ≤ spread ħ L c f f' * L := by
  let u : ℝ → ℂ := fun t => Complex.exp (-(Complex.I * c * t))
  have nu : ∀ t, ‖u t‖ = 1 := fun t => by
    have : -(Complex.I * c * t) = ((-(c * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [u]; rw [this, Complex.norm_exp_ofReal_mul_I]
  have du : ∀ t : ℝ, HasDerivAt u (u t * -(Complex.I * c)) t := fun t => by
    have d0 : HasDerivAt (fun t : ℝ => -(Complex.I * c * (t : ℂ))) (-(Complex.I * c)) t := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * c)).neg.congr_deriv (by simp)
    exact d0.cexp
  have dg : ∀ t, HasDerivAt (fun t => u t * f t) (u t * (f' t - Complex.I * c * f t)) t := fun t => ((du t).mul (hf t)).congr_deriv (by ring)
  have cu : Continuous u := by simp only [u]; fun_prop
  have cf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have h2 := lowest_tone hL dg (cu.mul (hc.sub (continuous_const.mul cf))) (by rw [h0, mul_zero]) (by rw [h1, mul_zero])
  simp only [norm_mul, nu, one_mul] at h2
  rw [hn, mul_one] at h2
  have h3 : π / L ≤ √(∫ t in (0 : ℝ)..L, ‖f' t - Complex.I * c * f t‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [norm_mul] using h2
  rw [div_le_iff₀ hL] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hħ
  rw [spread]; linarith

/-- **It is attained** by the lowest tone. -/
theorem half_quantum_sharp (ħ : ℝ) (hL : 0 < L) : ∃ f f' : ℝ → ℂ, (∀ t, HasDerivAt f (f' t) t) ∧ Continuous f' ∧ f 0 = 0 ∧ f L = 0 ∧ ∫ t in (0 : ℝ)..L, ‖f t‖ ^ 2 = 1 ∧ spread ħ L 0 f f' * L = π * ħ := by
  have hp : 0 < π / L := div_pos pi_pos hL
  have e1 : ∫ t in (0 : ℝ)..L, sin (π / L * t) ^ 2 = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hp.ne', mul_zero, div_mul_cancel₀ _ hL.ne', integral_sin_sq]
    simp; field_simp
  have e2 : ∫ t in (0 : ℝ)..L, cos (π / L * t) ^ 2 = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hp.ne', mul_zero, div_mul_cancel₀ _ hL.ne', integral_cos_sq]
    simp; field_simp
  have hs : √(2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  refine ⟨fun t => ((√(2 / L) * sin (π / L * t) : ℝ) : ℂ), fun t => ((√(2 / L) * (cos (π / L * t) * (π / L)) : ℝ) : ℂ), fun t => ?_, by fun_prop, by simp, by simp [div_mul_cancel₀ _ hL.ne'], ?_, ?_⟩
  · have d1 : HasDerivAt (fun t => π / L * t) (π / L) t := ((hasDerivAt_id t).const_mul (π / L)).congr_deriv (by simp)
    exact (d1.sin.const_mul (√(2 / L))).ofReal_comp
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hs]
    rw [intervalIntegral.integral_const_mul, e1]; field_simp
  · have e3 : ∫ t in (0 : ℝ)..L, ‖((√(2 / L) * (cos (π / L * t) * (π / L)) : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ) * ((√(2 / L) * sin (π / L * t) : ℝ) : ℂ)‖ ^ 2 = (π / L) ^ 2 := by
      have e4 : ∀ t : ℝ, ‖((√(2 / L) * (cos (π / L * t) * (π / L)) : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ) * ((√(2 / L) * sin (π / L * t) : ℝ) : ℂ)‖ ^ 2 = 2 / L * (π / L) ^ 2 * cos (π / L * t) ^ 2 := fun t => by
        rw [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, hs]; ring
      simp only [e4]
      rw [intervalIntegral.integral_const_mul, e2]; field_simp
    rw [spread, e3, Real.sqrt_sq hp.le]; field_simp

end RH.EnergyTime

#print axioms RH.EnergyTime.lowest_tone
#print axioms RH.EnergyTime.half_quantum
#print axioms RH.EnergyTime.half_quantum_sharp
