import Vendor.Whole.Jan01.GasCharge.Neutral
import Vendor.Whole.Dec31.PrimonGas.Charged
import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Nov08.GoldenResidue

/-!
# The mean of the charge in the warm gas of the primes

`RH.FrontPage.primes` is the world whose levels are the whole numbers, with the energy `log n`; it has a warm state only below
the temperature `1` (`primes_warm`). A Dirichlet character reads a charge on each level, `χ(n)`. Here is its mean.

* `meter c`: the observable that reads `c i` on the level `i`, for bounded readings; `meter_mean`: its mean in the warm state.
* **`charge_mean`**: for `β > 1` the mean of `χ` in the warm state is `L(β, χ)/ζ(β)`: the charged gas over the neutral gas.
  `charge_mean_ne_zero`: it is never zero.
* **`charge_dies`**: as the gas is heated to its last temperature, `β → 1⁺`, the mean goes to zero, and it goes like
  `(β − 1) L(1, χ)`.
* **`golden_charge`**: for the character of `ℚ(√5)` the rate is `2 log φ/√5`.
* **`charge_past_the_pole`**: with the primes cut off at `x`, the ratio of the charged gas to the neutral one, times the
  counterterm, tends to `s L(s, χ)/((s − 1) ζ(s))` at every `Re s > ½`.
* **`counterterm_at_one`**: at `s = 1` the counterterm is `log log x + γ` (Mertens). **`charge_washed_out`**: so at the last
  temperature, and at every hotter one down to `β > ½`, the cut-off mean goes to zero as primes are added.

**What it teaches.** The charge has a mean in the cold gas and none in the hot one. What takes it to zero is the counterterm of
the neutral gas, the density of the species.

**Triviality.** `charge_mean` is the quotient of two Dirichlet series; this is the phase change of Bost and Connes, read on
one character. What needs GRH and RH is that the two gases have limits for `½ < β ≤ 1`.

**Not here.** That for `β ≤ 1` there is a state of heat balance on a larger algebra (Bost and Connes): on all the observables
of this world there is none (`primes_kms`). Below `1` the mean here is a quotient at a cut-off, not a mean in a state.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set RH.ThermalFlow RH.FrontPage RH.BostConnes
open scoped InnerProductSpace ENNReal

namespace RH.GasCharge

/-! ## 1. Reading a number on each level -/

section meter

variable {ι : Type*}

/-- Multiplication of a square-summable list by a bounded one. -/
def mulList (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => c i * f i, (lp.memℓp f).mono' fun i => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc i)⟩
      map_add' := fun f g => by ext i; simp [mul_add]; rfl
      map_smul' := fun a f => by ext i; simp [mul_left_comm] } 1 fun f => by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le h2 (norm_nonneg f) fun s => ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (lp.sum_rpow_le_norm_rpow h2 f s)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
    show ‖c i * f i‖ ≤ ‖f i‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc i)

theorem mulList_apply (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (f : lp (fun _ : ι => ℂ) 2) (i : ι) : mulList c hc f i = c i * f i := rfl

end meter

/-- **The observable that reads `c i` on the level `i`.** -/
def meter (W : World) (c : W.Level → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) : W.Observable :=
  (W.level.repr.symm : _ →L[ℂ] W.Space) ∘L mulList c hc ∘L (W.level.repr : W.Space →L[ℂ] _)

theorem meter_level (W : World) (c : W.Level → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (i : W.Level) : meter W c hc (W.level i) = c i • W.level i := by
  classical
  show W.level.repr.symm (mulList c hc (W.level.repr (W.level i))) = _
  rw [LinearIsometryEquiv.symm_apply_eq, map_smul, W.level.repr_self]
  ext j
  rw [mulList_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  rcases eq_or_ne j i with rfl | h
  · rfl
  · simp [h]

/-- **Its mean in the warm state** is the mean of its readings. -/
theorem meter_mean (W : World) (c : W.Level → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) {β : ℝ} (h : W.Bounded β) :
    (W.warm β h).mean (meter W c hc) = (∑' i, (wt W.energy β i : ℂ) * c i) / part W.energy β := by
  show therm W.level W.energy β h (meter W c hc) = _
  rw [therm_apply]
  congr 1
  refine tsum_congr fun i => ?_
  have h1 : ⟪W.level i, W.level i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, W.level.orthonormal.1 i]; simp
  rw [meter_level, inner_smul_right, h1, mul_one]

/-! ## 2. The charge of a whole number -/

variable {N : ℕ}

/-- The level `n` of the gas of primes is the whole number `n + 1`; its charge is `χ(n + 1)`. -/
def chargeOf (χ : DirichletCharacter ℂ N) : primes.Observable :=
  meter primes (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod N)) fun _ => χ.norm_le_one _

/-- **The mean of the charge in the warm gas of the primes is the charged gas over the neutral one**, `L(β, χ)/ζ(β)`. -/
theorem charge_mean [NeZero N] (χ : DirichletCharacter ℂ N) {β : ℝ} (hβ : 1 < β) :
    (primes.warm β ((primes_warm β).1.2 hβ)).mean (chargeOf χ) = DirichletCharacter.LFunction χ β / riemannZeta β := by
  have hre : 1 < (β : ℂ).re := by rwa [Complex.ofReal_re]
  unfold chargeOf
  refine (meter_mean primes _ _ _).trans ?_
  rw [(primes_warm β).2 hβ]
  congr 1
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre, LSeries,
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre).tsum_eq_zero_add, LSeries.term_zero, zero_add]
  refine tsum_congr fun (n : ℕ) => ?_
  have e : wt primes.energy β n = bcWeight β n := congrFun (wt_logE β) n
  rw [e, bcWeight_eq, LSeries.term_of_ne_zero n.succ_ne_zero, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

/-- In the cold gas the charge has a mean. -/
theorem charge_mean_ne_zero [NeZero N] (χ : DirichletCharacter ℂ N) {β : ℝ} (hβ : 1 < β) :
    (primes.warm β ((primes_warm β).1.2 hβ)).mean (chargeOf χ) ≠ 0 := by
  have hre : 1 < (β : ℂ).re := by rwa [Complex.ofReal_re]
  have h1 : (β : ℂ) ≠ 1 := fun k => by rw [k, Complex.one_re] at hre; exact lt_irrefl _ hre
  rw [charge_mean χ hβ]
  exact div_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h1) hre.le)
    (riemannZeta_ne_zero_of_one_lt_re hre)

/-- **Heated to its last temperature the gas loses its charge**, at the rate `L(1, χ)`: the mean over `β − 1` tends to
`L(1, χ)` as `β → 1⁺`. -/
theorem charge_dies [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (fun β : ℝ => DirichletCharacter.LFunction χ β / riemannZeta β / ((β : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  have hc : Tendsto (fun β : ℝ => (β : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    rwa [Complex.ofReal_one] at this
  have hL := ((DirichletCharacter.differentiable_LFunction hχ).continuous.tendsto 1).comp hc
  have hb := (bare_differentiable.continuous.tendsto 1).comp hc
  have h := hL.div hb (by rw [bare_one]; exact one_ne_zero)
  rw [bare_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have h1 : (β : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hβ)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [bare_of_ne h1, div_div, mul_comm (riemannZeta (β : ℂ))]

/-- **The golden charge**: for the character of `ℚ(√5)` the rate is `2 log φ/√5`. -/
theorem golden_charge :
    Tendsto (fun β : ℝ => DirichletCharacter.LFunction RH.Golden.chi5 β / riemannZeta β / ((β : ℂ) - 1)) (𝓝[>] 1)
      (𝓝 ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) := by
  rw [← RH.GoldenResidue.LFunction_chi5_one]
  exact charge_dies _ RH.GoldenResidue.chi5_ne_one

/-! ## 3. Past the last temperature -/

/-- The charged gas over the neutral one, on the primes up to `x`. -/
def cutMean (χ : DirichletCharacter ℂ N) (x : ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹) /
    ∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-s))⁻¹

/-- In the cold gas the cut can be taken away. -/
theorem cutMean_cold [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun x : ℕ => cutMean χ x β) atTop (𝓝 ((primes.warm β ((primes_warm β).1.2 hβ)).mean (chargeOf χ))) := by
  have hre : 1 < (β : ℂ).re := by rwa [Complex.ofReal_re]
  rw [charge_mean χ hβ]
  exact (RH.PrimonGas.charged_gas N χ hχ (by linarith)).div ((riemannZeta_eulerProduct hre).comp (tendsto_add_atTop_nat 1))
    (riemannZeta_ne_zero_of_one_lt_re hre)

/-- **Past the pole**: the cut-off mean times the counterterm tends to `L(s, χ) s/((s − 1) ζ(s))` at every `Re s > ½`. -/
theorem charge_past_the_pole [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun x : ℕ => cutMean χ x s * Complex.exp (RH.DeepRH.EN (x + 1) s)) atTop
      (𝓝 (DirichletCharacter.LFunction χ s / (bare s / s))) := by
  have hs0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; linarith
  have h := (RH.PrimonGas.charged_gas N χ hχ hs).div ((neutral_gas hs).comp (tendsto_add_atTop_nat 1))
    (div_ne_zero (bare_ne_zero hs) hs0)
  refine h.congr fun x => ?_
  simp only [Pi.div_apply, Function.comp_apply, cutMean]
  rw [Complex.exp_neg, ← div_div, div_inv_eq_mul]

/-- **At the last temperature the counterterm is `log log x + γ`**, by Mertens' third theorem. -/
theorem counterterm_at_one :
    Tendsto (fun x : ℕ => Complex.exp (-RH.DeepRH.EN (x + 1) 1) * (Real.log x : ℂ)) atTop
      (𝓝 ((Real.exp (-Real.eulerMascheroniConstant) : ℝ) : ℂ)) := by
  have h1 := neutral_at_one.comp (tendsto_add_atTop_nat 1)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp RH.MertensProd.mertens_product_nat
  have h := h1.mul h2
  rw [one_mul] at h
  refine h.congr fun x => ?_
  have hs : (Finset.Icc 0 x).filter Nat.Prime = Nat.primesBelow (x + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, by omega⟩, h2⟩
  have hP : (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-(1 : ℂ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp =>
      RH.PrimonGas.one_sub_cpow_ne_zero (Nat.prime_of_mem_primesBelow hp) (by norm_num)
  simp only [Function.comp_apply, hs]
  have e : (((∏ k ∈ Nat.primesBelow (x + 1), (1 - 1 / (k : ℝ))) * Real.log x : ℝ) : ℂ) =
      (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-(1 : ℂ)))) * (Real.log x : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Complex.cpow_neg_one]
    push_cast
    rw [one_div]
  rw [e, Finset.prod_inv_distrib]
  field_simp

/-- The counterterm grows without bound at `s = 1`. -/
theorem counterterm_grows : Tendsto (fun x : ℕ => Complex.exp (-RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℕ => ((Real.log x : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [Complex.ofReal_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, Complex.ofReal_inv]
  have h := counterterm_at_one.mul hl
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have h0 : ((Real.log x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < x))).ne'
  rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]

/-- It is larger the hotter the gas. -/
theorem counterterm_mono {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (x : ℕ) :
    ‖Complex.exp (-RH.DeepRH.EN (x + 1) σ)‖ ≤ ‖Complex.exp (-RH.DeepRH.EN (x + 1) 1)‖ := by
  have hb : (1 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le x)
  have hi : ∀ s : ℂ, 0 ≤ s.re → MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (-s) * ((RH.DeepRH.kern t : ℝ) : ℂ)) (Ioc 1 ((x + 1 : ℕ) : ℝ)) := fun s hs =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 (RH.PrimonGas.integrand_intervalIntegrable hs hb)
  have hre : ∀ τ : ℝ, 0 ≤ τ → (RH.DeepRH.EN (x + 1) (τ : ℂ)).re =
      ∫ t in Ioc (1 : ℝ) ((x + 1 : ℕ) : ℝ), t ^ (-τ) * RH.DeepRH.kern t := fun τ hτ => by
    unfold RH.DeepRH.EN
    rw [← RCLike.re_eq_complex_re, ← integral_re (hi τ (by rwa [Complex.ofReal_re]))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    show ((t : ℂ) ^ (-(τ : ℂ)) * ((RH.DeepRH.kern t : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hr : ∀ τ : ℝ, 0 ≤ τ → MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-τ) * RH.DeepRH.kern t)
      (Ioc 1 ((x + 1 : ℕ) : ℝ)) := fun τ hτ => by
    refine MeasureTheory.IntegrableOn.congr_fun (hi τ (by rwa [Complex.ofReal_re])).re (fun t ht => ?_) measurableSet_Ioc
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    show ((t : ℂ) ^ (-(τ : ℂ)) * ((RH.DeepRH.kern t : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1' := hre 1 zero_le_one
  rw [Complex.ofReal_one] at h1'
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.neg_re, neg_le_neg_iff, hre σ h0, h1']
  refine MeasureTheory.setIntegral_mono_on (hr 1 zero_le_one) (hr σ h0) measurableSet_Ioc fun t ht => ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)) (ZetaPoleDoor.kern_nonneg ht.1)

/-- **At the last temperature and past it the charge is washed out**: for `½ < β ≤ 1` the cut-off mean goes to zero as primes
are added. -/
theorem charge_washed_out [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β : ℝ} (h0 : 1 / 2 < β) (h1 : β ≤ 1) :
    Tendsto (fun x : ℕ => cutMean χ x β) atTop (𝓝 0) := by
  have hg : Tendsto (fun x : ℕ => Complex.exp (-RH.DeepRH.EN (x + 1) β)) atTop (𝓝 0) :=
    squeeze_zero_norm (counterterm_mono (by linarith) h1) (by simpa using counterterm_grows.norm)
  have h := (charge_past_the_pole χ hχ (s := β) (by rwa [Complex.ofReal_re])).mul hg
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

end RH.GasCharge
