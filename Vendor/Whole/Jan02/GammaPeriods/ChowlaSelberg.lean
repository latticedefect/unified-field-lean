import Vendor.Whole.Jan02.GammaPeriods.ZeroOne
import Vendor.Whole.Jan01.LerchPort.OddValues

/-!
# The periods of an imaginary quadratic field are Gamma at the fractions

Tom, 2027-01-02: "Write it now".

Alpöge's `GlobalTheory.chowla_selberg` gives the mean of `log(4π y |η(τ)|⁴)` over the ideal classes of `K`, of discriminant `−d`, as
`γ + log(2π/√d) − L′/L(χ, 1)`. Lerch's formula, whole since join 981, gives `L′(χ, 0)` as a sum of `χ(a) log Γ(a/d)`. `ZeroOne.lean`
carries `1` to `0`; Euler's constant and `log 2π` cancel, and `L(χ, 0) = h` clears the denominator.

* **`sum_log_eta`**: `∑_c log(4π y_c |η(τ_c)|⁴) = ∑_a χ(a) log Γ(a/d) − (h/2) log d`, for every `d > 4`.
* **`prod_eta`**: `∏_c 4π √d y_c |η(τ_c)|⁴ = ∏_{a mod d} Γ(a/d)^{χ(a)}`.
* `prod_eta_prime`: the same for `K = ℚ(√−p)`, `p ≡ 3 (mod 4)` a prime above `4`, with the quadratic character: `7, 11, 163, 167`.
* `classNumber_eq_sum`: `h = −(1/d) ∑_a χ(a) a`.

No hypothesis beyond the field: `K` quadratic of discriminant `−d`, `χ` its Kronecker character (which exists,
`GlobalTheory.exists_isKroneckerChar_of_discr`), `τ_c` a point of each class (`GlobalTheory.exists_isIdealClassPoint`).

Checked numerically before it was written, at `d = 7, 11, 23, 163, 167` (`h = 1, 1, 3, 1, 11`), by reduced forms: the two sides of the
logarithm of `prod_eta` agree to `10⁻¹³`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GammaPeriods

open Complex Filter Topology NumberField Module GlobalTheory
open scoped Real UpperHalfPlane

variable {K : Type} [Field K] [NumberField K] {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}

/-- The Kronecker character of `−d` is odd. -/
theorem odd_kronecker (hχ : IsKroneckerChar χ) : Function.Odd χ :=
  DirichletCharacter.Odd.to_fun (show χ (-1) = -1 from hχ.apply_neg_one (Nat.pos_of_ne_zero (NeZero.ne d)))

/-- The sum of Lerch's values. -/
def gammaSum (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ j : ZMod d, χ j * (Real.log (Real.Gamma ((j.val : ℝ) / d)) : ℂ)

/-- Lerch's formula at the Kronecker character. -/
theorem deriv_zero (hχ : IsKroneckerChar χ) :
    deriv χ.LFunction 0 = -(χ.LFunction 0) * Complex.log d + gammaSum χ :=
  (RH.Lerch.hasDerivAt_LFunction_odd (N := d) (fun j ↦ χ j) (odd_kronecker hχ)).deriv

/-- **Chowla and Selberg's formula in Gamma values**, as a sum over the classes. -/
theorem sum_log_eta (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d) (hχ : IsKroneckerChar χ) (σ : K →+* ℂ)
    {τ : ClassGroup (𝓞 K) → ℍ} (hτ : ∀ c, IsIdealClassPoint σ c (τ c)) :
    ((∑ c, Real.log (4 * π * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4) : ℝ) : ℂ) =
      gammaSum χ - ((classNumber K * (Real.log d / 2) : ℝ) : ℂ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hh : (classNumber K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (classNumber_pos K).ne'
  have v := LFunction_zero h2 hD hd hχ σ
  have h0 : χ.LFunction 0 ≠ 0 := by rw [v]; exact hh
  have e1 := chowla_selberg_eta h2 hD hd hχ σ hτ
  have e2 := logDeriv_add h2 hD hχ h0
  have e3 : Real.log (2 * π / √(d : ℝ)) = Real.log (2 * π) - Real.log d / 2 := by
    rw [Real.log_div (by positivity) (Real.sqrt_pos.2 hd0).ne', Real.log_sqrt hd0.le]
  have q4 : Complex.log (d : ℂ) = ((Real.log d : ℝ) : ℂ) := Complex.natCast_log.symm
  rw [deriv_zero hχ, v, q4] at e2
  rw [e3, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_iff hh] at e1
  have e4 : (-(classNumber K : ℂ) * ((Real.log d : ℝ) : ℂ) + gammaSum χ) / (classNumber K : ℂ) * (classNumber K : ℂ) =
      -(classNumber K : ℂ) * ((Real.log d : ℝ) : ℂ) + gammaSum χ := div_mul_cancel₀ _ hh
  rw [e1]
  push_cast at e2 e4 ⊢
  linear_combination (-(classNumber K : ℂ)) * e2 + e4

/-- The same over the reals. -/
theorem sum_log_eta_real (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d) (hχ : IsKroneckerChar χ) (σ : K →+* ℂ)
    {τ : ClassGroup (𝓞 K) → ℍ} (hτ : ∀ c, IsIdealClassPoint σ c (τ c)) :
    ∑ c, Real.log (4 * π * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4) =
      ∑ j : ZMod d, (χ j).re * Real.log (Real.Gamma ((j.val : ℝ) / d)) - classNumber K * (Real.log d / 2) := by
  have h := congrArg Complex.re (sum_log_eta h2 hD hd hχ σ hτ)
  rw [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re, gammaSum, Complex.re_sum] at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Complex.re_mul_ofReal _ _

/-- **The periods of `K` multiply to Gamma at the fractions**: `∏_c 4π √d y_c |η(τ_c)|⁴ = ∏_a Γ(a/d)^{χ(a)}`. -/
theorem prod_eta (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d) (hχ : IsKroneckerChar χ) (σ : K →+* ℂ)
    {τ : ClassGroup (𝓞 K) → ℍ} (hτ : ∀ c, IsIdealClassPoint σ c (τ c)) :
    ∏ c, 4 * π * √(d : ℝ) * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4 =
      ∏ j : ZMod d, Real.Gamma ((j.val : ℝ) / d) ^ (χ j).re := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have hpos : ∀ c, 0 < 4 * π * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4 := fun c ↦ by
    have h1 := (τ c).im_pos
    have h3 : 0 < ‖ModularForm.eta (τ c)‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero (τ c).2)
    positivity
  have hl : ∀ c, 4 * π * √(d : ℝ) * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4 =
      Real.exp (Real.log (4 * π * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4) + Real.log d / 2) := fun c ↦ by
    rw [Real.exp_add, Real.exp_log (hpos c), ← Real.log_sqrt hd0.le, Real.exp_log hs]
    ring
  have hg : ∀ j : ZMod d, Real.Gamma ((j.val : ℝ) / d) ^ (χ j).re =
      Real.exp ((χ j).re * Real.log (Real.Gamma ((j.val : ℝ) / d))) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.val with h | h
    · have hj : χ j = 0 := by
        have h1 := odd_kronecker hχ 0
        rw [neg_zero] at h1
        rw [(ZMod.val_eq_zero j).1 h]
        linear_combination h1 / 2
      rw [hj, Complex.zero_re, Real.rpow_zero, zero_mul, Real.exp_zero]
    · have hp : 0 < Real.Gamma ((j.val : ℝ) / d) := Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast h) hd0)
      rw [Real.rpow_def_of_pos hp, mul_comm]
  rw [Finset.prod_congr rfl fun c _ ↦ hl c, Finset.prod_congr rfl fun j _ ↦ hg j, ← Real.exp_sum, ← Real.exp_sum,
    Finset.sum_add_distrib, sum_log_eta_real h2 hD hd hχ σ hτ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (ClassGroup (𝓞 K)) : ℝ) = classNumber K from rfl, sub_add_cancel]

/-- **The class number as a sum**: `h = −(1/d) ∑_a χ(a) a`. -/
theorem classNumber_eq_sum (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d) (hχ : IsKroneckerChar χ)
    (σ : K →+* ℂ) : (classNumber K : ℂ) = -∑ j : ZMod d, χ j * ((j.val : ℂ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hχ0 : χ (0 : ZMod d) = 0 := by
    have h1 := odd_kronecker hχ 0
    rw [neg_zero] at h1
    linear_combination h1 / 2
  have hsum : ∑ j : ZMod d, χ j = 0 := χ.sum_eq_zero_of_ne_one (hχ.ne_one (by omega))
  have hz : ∀ j : ZMod d, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 = χ j * (1 / 2 - (j.val : ℂ) / d) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.val with h | h
    · rw [(ZMod.val_eq_zero j).1 h, hχ0, zero_mul, zero_mul]
    · have hj : (j.val : ℝ) / d ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast h) hd0, (div_le_one hd0).2 (by exact_mod_cast (ZMod.val_lt j).le)⟩
      rw [ZMod.toAddCircle_apply, RH.Lerch.hurwitzZeta_at_zero hj]
      push_cast
      ring
  have hv : χ.LFunction 0 = ∑ j : ZMod d, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 := by
    show (d : ℂ) ^ (-(0 : ℂ)) * ∑ j : ZMod d, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 = _
    rw [neg_zero, cpow_zero, one_mul]
  rw [← LFunction_zero h2 hD hd hχ σ, hv, Finset.sum_congr rfl fun j _ ↦ hz j]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsum, zero_mul, zero_sub]

/-- **`K = ℚ(√−p)`**, `p ≡ 3 (mod 4)` prime and above `4`: the exponents are the quadratic character mod `p`. -/
theorem prod_eta_prime {p : ℕ} [Fact p.Prime] (h2 : finrank ℚ K = 2) (hp : p % 4 = 3) (hp4 : 4 < p) {r : K}
    (hr : r ^ 2 = -p) (σ : K →+* ℂ) {τ : ClassGroup (𝓞 K) → ℍ} (hτ : ∀ c, IsIdealClassPoint σ c (τ c)) :
    ∏ c, 4 * π * √(p : ℝ) * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4 =
      ∏ j : ZMod p, Real.Gamma ((j.val : ℝ) / p) ^ ((quadraticChar (ZMod p) j : ℤ) : ℝ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [prod_eta h2 (discr_eq_neg_of_sq_eq h2 (Fact.out : p.Prime).squarefree hp hr) hp4 (isKroneckerChar_quadraticChar hp) σ hτ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  rw [MulChar.ringHomComp_apply, eq_intCast, Complex.intCast_re]
  congr!

instance fact_prime_167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- **Level 167**: one Gamma product for all the classes of `ℚ(√−167)`. -/
theorem prod_eta_167 (h2 : finrank ℚ K = 2) {r : K} (hr : r ^ 2 = -(167 : ℕ)) (σ : K →+* ℂ)
    {τ : ClassGroup (𝓞 K) → ℍ} (hτ : ∀ c, IsIdealClassPoint σ c (τ c)) :
    ∏ c, 4 * π * √((167 : ℕ) : ℝ) * (τ c).im * ‖ModularForm.eta (τ c)‖ ^ 4 =
      ∏ j : ZMod 167, Real.Gamma ((j.val : ℝ) / (167 : ℕ)) ^ ((quadraticChar (ZMod 167) j : ℤ) : ℝ) :=
  prod_eta_prime h2 (by norm_num) (by norm_num) hr σ hτ

end RH.GammaPeriods
