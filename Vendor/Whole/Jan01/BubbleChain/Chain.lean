import Vendor.Whole.Dec26.ScratchAlpha.RunningElectron

/-!
# The bubble chain on the tree's loop, step 1: the definition, Schwinger's ½, integrability, and `u = e^{−η}`

Tom, 2027-01-01: "Derive them", "Do step 1, then stop: chain n on the tree's loop; chain 0 = 1/2; integrability; the
u = e^(−η) substitution". The plan and the closed forms found numerically are `dag/plans/2027-01-01_bubble_chain_lean.md`.

The graph of the electron's `g − 2` whose photon carries `n` vacuum-polarisation bubbles is, in the tree's variable the kick `η`
(the Feynman parameter of the vertex written `1 − e^{−η}`, chapter 9's page), `chain n = ∫₀^∞ e^{−2η} (2·loop(η/2))ⁿ dη`, with
the tree's one-loop function `RH.RunningElectron.loop` (`Vendor/Whole/Dec26/ScratchAlpha/RunningElectron.lean`).

* **`chain_zero`**: with no bubble it is Schwinger's `½`.
* **`loop_nonneg`**, **`loop_le`**: `0 ≤ loop φ ≤ φ/3` for `φ ≥ 0`, from the definition: the loop grows at most linearly.
* **`chainF_continuousOn`**, **`chainF_integrable`**: the integrand is continuous on `η > 0` (by `loop_eq`) and bounded by
  `(1/3)ⁿ ηⁿ e^{−2η}`, so every `chain n` is a convergent integral.
* **`two_loop_eq`**: with `u = e^{−η}`, `2·loop(η/2) = A(u) + B(u) log u`, `A = c²/3 − 8/9`, `B = c(c² − 3)/6`,
  `c = (1 + u)/(1 − u)` (`coth(η/2) = c`, `coth_half`).
* **`chain_eq_u`**, **`u_integrable`**: `chain n = ∫₀¹ u (A(u) + B(u) log u)ⁿ du`, and that integrand is integrable on `(0, 1)`.

**What it teaches.** In `u` every bubble adds one power of `A + B log u`, a rational function of `u` and one logarithm. So the graph
with `n` bubbles is an integral of rational functions against powers of `log u`, which is where `ζ(2), …, ζ(n + 1)` come from
(steps 2–6 of the plan).

**Triviality check.** `chain_zero` is `∫ e^{−2η} = ½`. The rest is the bookkeeping the closed forms need: the bound on the loop,
its continuity through the closed form, and the change of variables (`integral_image_eq_integral_abs_deriv_smul`). The weight
`e^{−2η}` is the textbook one-loop vertex and is put in, as on the page; it is not derived from the tree's Dirac operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory intervalIntegral
open RH.RunningElectron (loop loop_eq loop_cont coth)

/-- The integrand of the graph with `n` bubbles. -/
def chainF (n : ℕ) (η : ℝ) : ℝ := exp (-2 * η) * (2 * loop (η / 2)) ^ n

/-- **The graph with `n` bubbles** on the photon of the one-loop vertex: `∫₀^∞ e^{−2η} (2·loop(η/2))ⁿ dη`. -/
def chain (n : ℕ) : ℝ := ∫ η in Ioi (0 : ℝ), chainF n η

/-- **No bubble: Schwinger's `½`.** -/
theorem chain_zero : chain 0 = 1 / 2 := by
  unfold chain chainF
  simp only [pow_zero, mul_one]
  rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
  norm_num

/-! ## The loop grows at most linearly -/

theorem loop_nonneg (φ : ℝ) : 0 ≤ loop φ := by
  unfold loop
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  exact mul_nonneg h1 (log_nonneg (by nlinarith [mul_nonneg h1 (sq_nonneg (sinh φ))]))

/-- **`loop φ ≤ φ/3`** for `φ ≥ 0`. -/
theorem loop_le {φ : ℝ} (hφ : 0 ≤ φ) : loop φ ≤ φ / 3 := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hint : ∫ x in (0 : ℝ)..1, x * (1 - x) * (2 * φ) = φ / 3 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (x ^ 2 / 2 - x ^ 3 / 3) * (2 * φ)) (x * (1 - x) * (2 * φ)) x := fun x _ => by
      have := (((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).mul_const (2 * φ)
      refine this.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
      push_cast
      ring
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ => x * (1 - x) * (2 * φ)).intervalIntegrable 0 1)]
    ring
  have hc : cosh φ ≤ exp φ := by
    rw [cosh_eq]
    have := exp_le_exp.2 (by linarith : -φ ≤ φ)
    linarith
  rw [← hint]
  unfold loop
  refine intervalIntegral.integral_mono_on zero_le_one ((h01 ▸ loop_cont φ).intervalIntegrable)
    ((by fun_prop : Continuous fun x : ℝ => x * (1 - x) * (2 * φ)).intervalIntegrable 0 1) fun x hx => ?_
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  refine mul_le_mul_of_nonneg_left ?_ h1
  have hs : 0 ≤ sinh φ ^ 2 := sq_nonneg _
  have hpos : 0 < 1 + 4 * (x * (1 - x)) * sinh φ ^ 2 := by nlinarith [mul_nonneg h1 hs]
  rw [log_le_iff_le_exp hpos]
  have h4 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
  have hcs := cosh_sq φ
  have hc2 : cosh φ ^ 2 ≤ exp φ ^ 2 := pow_le_pow_left₀ (cosh_pos φ).le hc 2
  have he : exp (2 * φ) = exp φ ^ 2 := by rw [show 2 * φ = φ + φ by ring, exp_add, sq]
  rw [he]
  nlinarith

/-! ## Continuity and integrability -/

theorem sinh_half_pos {η : ℝ} (hη : 0 < η) : 0 < sinh (η / 2) := sinh_pos_iff.2 (by linarith)

/-- On `η > 0` the integrand is the closed form of `loop_eq`. -/
theorem chainF_eq {n : ℕ} {η : ℝ} (hη : 0 < η) :
    chainF n η = exp (-2 * η) * ((η / 2 * coth (η / 2) - 1) * (1 - coth (η / 2) ^ 2 / 3) + 1 / 9) ^ n := by
  unfold chainF
  rw [loop_eq (by linarith : 0 < η / 2)]
  ring

theorem chainF_continuousOn (n : ℕ) : ContinuousOn (chainF n) (Ioi 0) := by
  have hcoth : ContinuousOn (fun η : ℝ => coth (η / 2)) (Ioi 0) := by
    unfold coth
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun η hη => (sinh_half_pos hη).ne'
  refine ContinuousOn.congr (f := fun η : ℝ =>
      exp (-2 * η) * ((η / 2 * coth (η / 2) - 1) * (1 - coth (η / 2) ^ 2 / 3) + 1 / 9) ^ n) ?_ fun η hη => chainF_eq hη
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.pow ?_ n)
  refine ContinuousOn.add (ContinuousOn.mul (ContinuousOn.sub (ContinuousOn.mul (by fun_prop) hcoth) continuousOn_const)
    (ContinuousOn.sub continuousOn_const (ContinuousOn.div_const (ContinuousOn.pow hcoth 2) 3))) continuousOn_const

/-- **Every graph of the chain converges**: the integrand is bounded by `(1/3)ⁿ ηⁿ e^{−2η}`. -/
theorem chainF_integrable (n : ℕ) : IntegrableOn (chainF n) (Ioi 0) := by
  have hg : IntegrableOn (fun η : ℝ => (1 / 3 : ℝ) ^ n * (η ^ (n : ℝ) * exp (-2 * η ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) one_pos two_pos).const_mul _
  refine hg.mono' ((chainF_continuousOn n).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun η hη => ?_)
  have hη : (0 : ℝ) < η := hη
  have h0 : 0 ≤ 2 * loop (η / 2) := by have := loop_nonneg (η / 2); linarith
  have h1 : 2 * loop (η / 2) ≤ η / 3 := by have := loop_le (by linarith : (0 : ℝ) ≤ η / 2); linarith
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, chainF, abs_of_nonneg (by positivity)]
  have hp : (2 * loop (η / 2)) ^ n ≤ (η / 3) ^ n := pow_le_pow_left₀ h0 h1 n
  have he : 0 < exp (-2 * η) := exp_pos _
  calc exp (-2 * η) * (2 * loop (η / 2)) ^ n ≤ exp (-2 * η) * (η / 3) ^ n := mul_le_mul_of_nonneg_left hp he.le
    _ = (1 / 3) ^ n * (η ^ n * exp (-2 * η)) := by rw [div_pow, one_div_pow]; ring

/-! ## The substitution `u = e^{−η}` -/

/-- `coth(η/2)` in `u = e^{−η}`. -/
def cU (u : ℝ) : ℝ := (1 + u) / (1 - u)

/-- The part of `2·loop` without the logarithm. -/
def A (u : ℝ) : ℝ := cU u ^ 2 / 3 - 8 / 9

/-- The coefficient of `log u`. -/
def B (u : ℝ) : ℝ := cU u * (cU u ^ 2 - 3) / 6

theorem coth_half {η : ℝ} (hη : 0 < η) : coth (η / 2) = cU (exp (-η)) := by
  have ha : 0 < exp (η / 2) := exp_pos _
  have h1 : exp (-(η / 2)) = (exp (η / 2))⁻¹ := exp_neg _
  have h2 : exp (-η) = ((exp (η / 2))⁻¹) ^ 2 := by rw [← h1, ← exp_nat_mul]; ring_nf
  have hgt : 1 < exp (η / 2) := one_lt_exp_iff.2 (by linarith)
  have hd1 : exp (η / 2) - (exp (η / 2))⁻¹ ≠ 0 := by
    have : (exp (η / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have hd2 : 1 - ((exp (η / 2))⁻¹) ^ 2 ≠ 0 := by
    have : (exp (η / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have : 0 < (exp (η / 2))⁻¹ := inv_pos.2 ha
    nlinarith
  unfold coth cU
  rw [cosh_eq, sinh_eq, h1, h2]
  rw [div_div_div_cancel_right₀ (two_ne_zero)]
  field_simp

/-- **`2·loop(η/2) = A(u) + B(u) log u`** at `u = e^{−η}`. -/
theorem two_loop_eq {η : ℝ} (hη : 0 < η) : 2 * loop (η / 2) = A (exp (-η)) + B (exp (-η)) * log (exp (-η)) := by
  rw [loop_eq (by linarith : 0 < η / 2), coth_half hη, log_exp]
  unfold A B
  ring

theorem image_exp_neg : (fun η : ℝ => exp (-η)) '' Ioi 0 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact ⟨exp_pos _, exp_lt_one_iff.2 (by simpa using hη)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-log u, by simpa using log_neg h0 h1, ?_⟩
    simp [exp_log h0]

theorem exp_neg_deriv (η : ℝ) : HasDerivWithinAt (fun η : ℝ => exp (-η)) (-exp (-η)) (Ioi 0) η := by
  have := (hasDerivAt_neg η).exp
  simpa using this.hasDerivWithinAt

theorem exp_neg_injOn : InjOn (fun η : ℝ => exp (-η)) (Ioi 0) := fun a _ b _ h => by
  simpa using h

/-- The integrand in `u`. -/
def chainU (n : ℕ) (u : ℝ) : ℝ := u * (A u + B u * log u) ^ n

theorem chainU_comp {n : ℕ} {η : ℝ} (hη : 0 < η) : |-exp (-η)| • chainU n (exp (-η)) = chainF n η := by
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), chainU, chainF, ← two_loop_eq hη, ← mul_assoc, ← exp_add]
  ring_nf

/-- **The graph with `n` bubbles in `u = e^{−η}`**: `chain n = ∫₀¹ u (A(u) + B(u) log u)ⁿ du`. -/
theorem chain_eq_u (n : ℕ) : chain n = ∫ u in Ioo 0 1, chainU n u := by
  rw [← image_exp_neg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun η _ => exp_neg_deriv η)
    exp_neg_injOn]
  unfold chain
  exact setIntegral_congr_fun measurableSet_Ioi fun η hη => (chainU_comp hη).symm

/-- **And that integrand is integrable on `(0, 1)`.** -/
theorem u_integrable (n : ℕ) : IntegrableOn (chainU n) (Ioo 0 1) := by
  rw [← image_exp_neg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (fun η _ => exp_neg_deriv η)
    exp_neg_injOn]
  exact (chainF_integrable n).congr_fun (fun η hη => (chainU_comp hη).symm) measurableSet_Ioi

/-- **Step 1 in one statement.** -/
theorem chain_step_one :
    chain 0 = 1 / 2 ∧ (∀ φ : ℝ, 0 ≤ φ → 0 ≤ loop φ ∧ loop φ ≤ φ / 3) ∧
      (∀ n : ℕ, IntegrableOn (chainF n) (Ioi 0)) ∧
      (∀ η : ℝ, 0 < η → 2 * loop (η / 2) = A (exp (-η)) + B (exp (-η)) * log (exp (-η))) ∧
      (∀ n : ℕ, chain n = ∫ u in Ioo 0 1, chainU n u ∧ IntegrableOn (chainU n) (Ioo 0 1)) :=
  ⟨chain_zero, fun φ hφ => ⟨loop_nonneg φ, loop_le hφ⟩, chainF_integrable, fun _ hη => two_loop_eq hη,
    fun n => ⟨chain_eq_u n, u_integrable n⟩⟩

end RH.BubbleChain

end
