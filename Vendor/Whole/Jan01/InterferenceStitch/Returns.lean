import Vendor.Whole.Dec28.DensityFabric.KohnSham
import Vendor.Whole.Jan01.SchrodingerJoin.Interference

/-!
# The density of a prime is the fringe pattern of all its returns

Tom, 2027-01-01: "now stitch the rest of the older work to the newer stuff / wave cancelingation", "interferences".

**What the tree had**, used by name. The density of a prime is Poisson's kernel turned to its Satake angle (`RH.DensityFunctional.density`, 24 December), and the Kohn–Sham density of a family of states is the mean of those (`RH.DensityFabric.ksDensity`, 28 December). Ways to one place add as amplitudes, with a third term
(`RH.SchrodingerJoin.two_ways`, join 835). Neither used the other.

A wave that goes round and comes back `n` times has the amplitude `rⁿ e^{inθ}`. `allReturns r θ` is the sum over every number of returns.

* **`kernel_is_fringes`**: Poisson's kernel is `(1 − r²)` times the strength of that sum. **`density_is_fringes`**: so the density of a prime `p` is the fringe pattern of all its returns, `r = p^{−σ}`, `θ` measured from the angle of Frobenius.
* `one_return`: the first return alone is `two_ways`, `1 + r² + 2r cos θ`.
* **`bright`**, **`dark`**, **`between`**: the returns are in step at the angle of Frobenius, where the kernel is `(1 + r)/(1 − r)`, and cancel the most opposite to it, where it is `(1 − r)/(1 + r)`; every angle lies between. `never_dark`: at a prime, for `σ > 0`, they never cancel altogether.
* **`returns_wash`**: the mean over the circle of the strength of the sum is the sum of the strengths, `∑ r^{2n}`: no fringe is left.
* **`family_does_not_interfere`**: the Kohn–Sham density of a family adds the strengths of its states, not their amplitudes.

**What it teaches.** Within one state every return of a prime interferes with every other, and that pattern is the density which fixes the wave (`hohenberg_kohn`). Between the states of a family there is no third term.

**Triviality check.** `kernel_is_fringes` is the geometric series; it is the law of a Fabry–Pérot cavity. `family_does_not_interfere` is the definition of `ksDensity` read through it.

**What it is not.** That something goes round: `rⁿ e^{inθ}` is the `n`-th power of the local letter. The interaction of two primes (`RH.DensityStitch.pair_interaction`) is a covariance over a family, not a fringe.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InterferenceStitch

open Real MeasureTheory RH.DensityFabric RH.DensityFunctional
open RH.Hammer.WeilCohnElkies (poissonK)

/-- The amplitude of one return: it shrinks by `r` and turns by `θ`. -/
def ret (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)

/-- The sum over every number of returns. -/
def allReturns (r θ : ℝ) : ℂ := ∑' n : ℕ, ret r θ ^ n

theorem norm_ret {r : ℝ} (h0 : 0 ≤ r) (θ : ℝ) : ‖ret r θ‖ = r := by
  rw [ret, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]

theorem ret_re (r θ : ℝ) : (ret r θ).re = r * cos θ := by rw [ret, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem allReturns_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : allReturns r θ = (1 - ret r θ)⁻¹ :=
  tsum_geometric_of_norm_lt_one (by rw [norm_ret h0]; exact h1)

/-- **One return and none**: the third term of `two_ways`. -/
theorem one_return {r : ℝ} (h0 : 0 ≤ r) (θ : ℝ) : ‖1 + ret r θ‖ ^ 2 = 1 + r ^ 2 + 2 * (r * cos θ) := by
  rw [RH.SchrodingerJoin.two_ways, norm_one, norm_ret h0, one_mul, Complex.star_def, Complex.conj_re, ret_re, one_pow]

theorem norm_one_sub_ret {r : ℝ} (h0 : 0 ≤ r) (θ : ℝ) : ‖1 - ret r θ‖ ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := by
  rw [sub_eq_add_neg, RH.SchrodingerJoin.two_ways, norm_one, norm_neg, norm_ret h0, one_mul, Complex.star_def, Complex.conj_re, Complex.neg_re, ret_re]
  ring

theorem strength {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : ‖allReturns r θ‖ ^ 2 = (1 - 2 * r * cos θ + r ^ 2)⁻¹ := by
  rw [allReturns_eq h0 h1, norm_inv, inv_pow, norm_one_sub_ret h0]

/-- **Poisson's kernel is the fringe pattern of all the returns.** -/
theorem kernel_is_fringes {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r θ = (1 - r ^ 2) * ‖allReturns r θ‖ ^ 2 := by
  rw [strength h0 h1, poissonK, div_eq_mul_inv]

/-- **The density of a prime is the fringe pattern of its returns**, read from the angle of Frobenius. -/
theorem density_is_fringes (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    density lam σ p θ = (1 - ((p : ℝ) ^ (-σ)) ^ 2) * ‖allReturns ((p : ℝ) ^ (-σ)) (θ - angle lam p)‖ ^ 2 :=
  kernel_is_fringes (radius_mem hp hσ).1.le (radius_mem hp hσ).2 _

/-- **In step**: the brightest place. -/
theorem bright {r : ℝ} (h1 : r < 1) : poissonK r 0 = (1 + r) / (1 - r) := by
  have h : 1 - r ≠ 0 := (sub_pos.2 h1).ne'
  rw [poissonK, cos_zero, show 1 - 2 * r * 1 + r ^ 2 = (1 - r) * (1 - r) by ring, show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, mul_div_mul_right _ _ h]

/-- **Out of step**: the darkest place. -/
theorem dark {r : ℝ} (h0 : 0 ≤ r) : poissonK r π = (1 - r) / (1 + r) := by
  have h : 1 + r ≠ 0 := by positivity
  rw [poissonK, cos_pi, show 1 - 2 * r * -1 + r ^ 2 = (1 + r) * (1 + r) by ring, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, mul_div_mul_right _ _ h]

/-- **Every angle lies between the dark place and the bright one.** -/
theorem between {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r π ≤ poissonK r θ ∧ poissonK r θ ≤ poissonK r 0 := by
  have n : 0 ≤ 1 - r ^ 2 := by nlinarith
  have d := RH.PrimeLayer.denom_pos h0 h1
  constructor
  · exact div_le_div_of_nonneg_left n (d θ) (by rw [cos_pi]; nlinarith [neg_one_le_cos θ])
  · exact div_le_div_of_nonneg_left n (d 0) (by rw [cos_zero]; nlinarith [cos_le_one θ])

/-- **At a prime the returns never cancel altogether.** -/
theorem never_dark (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    0 < (1 - (p : ℝ) ^ (-σ)) / (1 + (p : ℝ) ^ (-σ)) ∧ (1 - (p : ℝ) ^ (-σ)) / (1 + (p : ℝ) ^ (-σ)) ≤ density lam σ p θ := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  refine ⟨div_pos (sub_pos.2 h1) (by positivity), ?_⟩
  rw [← dark h0.le]
  exact (between h0.le h1 _).1

/-- **Over the whole circle the fringes wash out**: the mean strength of the sum is the sum of the strengths. -/
theorem returns_wash {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖allReturns r θ‖ ^ 2 = ∑' n : ℕ, ‖ret r 0 ^ n‖ ^ 2 := by
  have n : 1 - r ^ 2 ≠ 0 := by nlinarith
  have e : (fun θ => ‖allReturns r θ‖ ^ 2) = fun θ => (1 - r ^ 2)⁻¹ * poissonK r θ := by
    funext θ; rw [kernel_is_fringes h0 h1, inv_mul_cancel_left₀ n]
  have s : ∀ k : ℕ, ‖ret r 0 ^ k‖ ^ 2 = (r ^ 2) ^ k := fun k => by rw [norm_pow, norm_ret h0, ← pow_mul, ← pow_mul, mul_comm]
  rw [e, intervalIntegral.integral_const_mul, RH.PrimeLayer.integral_poissonK h0 h1]
  simp only [s]
  rw [tsum_geometric_of_lt_one (sq_nonneg r) (by nlinarith)]
  have := Real.pi_pos
  field_simp

/-- **The states of a family do not interfere**: the Kohn–Sham density is the mean of their strengths. -/
theorem family_does_not_interfere {A : Type*} [Fintype A] {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) (θ : ℝ) :
    ksDensity α r θ = (1 - r ^ 2) * ((Fintype.card A : ℝ)⁻¹ * ∑ a, ‖allReturns r (θ - α a)‖ ^ 2) := by
  simp only [ksDensity, kernel_is_fringes h0 h1, ← Finset.mul_sum]
  ring

end RH.InterferenceStitch
