import Vendor.Whole.Dec24.PrimeLayer.WaveClocks
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Below `σ = 1`: every layer but the first converges down to the critical line, and the zeros are the first layer's

Tom, 2026-12-24: "keep chasing the zeros at sigma below 1". The lag of a prime is a sum over its layers, `Σ_k p^{−ks}/k`
(`RH.PrimeLayer.rootLag_series`): layer `k` is the `k`-fold cover of degree `pᵏ`. The Euler product stops converging at `σ = 1`.
Below that, layer by layer:

**Layer `k` of all the primes converges exactly for `kσ > 1`** (`layer_summable_iff`, from Mathlib's `Nat.Primes.summable_rpow`).
* `first_layer_iff`: the first layer, one cover of degree `p` for each prime, converges exactly for `σ > 1`.
* **`critical_line_is_second_layer`**: the second layer converges exactly for `σ > ½`, and at `σ = ½` it is the prime harmonic series
  `Σ 1/p`, which diverges. Every later layer converges at least as far down.

**The deep layers together, `k ≥ 2`.** `deep p s = −log(1 − p^{−s}) − p^{−s} = Σ_{k ≥ 2} p^{−ks}/k`.
* `norm_deep_le`: `‖deep p s‖ ≤ 2 p^{−2 Re s}` for `Re s > ½`. `deep_summable`: they converge on `Re s > ½`.
* **`deepSum_differentiable`**: their sum is analytic on `Re s > ½`.
* **`deep_real_iff`**: for real `σ > 0` the deep layers converge exactly for `σ > ½`: the critical line is where they stop.

**`ζ` is the first layer times the deep layers.** `zeta_layers`: for `Re s > 1`, `ζ(s) = exp(Σ_p p^{−s}) · exp(deepSum s)`.
* `firstZeta s = ζ(s) e^{−deepSum s}`: `firstZeta_eq`: for `Re s > 1` it is `exp(Σ_p p^{−s})`, the product over the primes of the one-layer
  clocks `e^{p^{−s}}`. `firstZeta_differentiable`: it continues analytically to `Re s > ½`, `s ≠ 1`.
* **`firstZeta_zero_iff`**: on `Re s > ½` it vanishes exactly where `ζ` does. So between the critical line and `1` a zero of `ζ` is a zero
  of the first layer alone; the deep layers cannot make one.
* `firstZeta_ne_zero`: with the tree's RH (`RH.zeta_ne_zero_of_half_lt_re`), the first layer's product, continued, never vanishes on
  `Re s > ½`.

**The Big Bang waves.** `wave_deep_summable`: for any primes' roots of modulus one (a wave inside the light cone at every prime), the deep
layers of the lag, `rootLag α β p^{−s} − (α + β) p^{−s}`, converge on `Re s > ½`. `wave_roots`: such roots exist for a wave inside the
cone.

`deep_layers` puts these together.

The tree's door `RH.DeepRH.zeta_ne_zero_of_primeSum` goes the other way: if the first layer, less its pole correction, converges locally
uniformly on `Re s > ½`, then `ζ` has no zero there. That the first layer converges there is the deep RH, not proved here and not implied by
these theorems.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset

/-! ## 1. Layer by layer -/

/-- **Layer `k` of all the primes, `Σ_p p^{−kσ}`, converges exactly for `kσ > 1`.** -/
theorem layer_summable_iff (k σ : ℝ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(k * σ))) ↔ 1 < k * σ := by
  rw [Nat.Primes.summable_rpow]; constructor <;> intro h <;> linarith

/-- The first layer, one cover of degree `p` for each prime, converges exactly for `σ > 1`. -/
theorem first_layer_iff (σ : ℝ) : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) ↔ 1 < σ := by
  have h := layer_summable_iff 1 σ
  simp only [one_mul] at h
  exact h

/-- **The critical line is where the second layer stops**: it converges exactly for `σ > ½`, and at `σ = ½` it is `Σ_p 1/p`, which
diverges. -/
theorem critical_line_is_second_layer :
    (∀ σ : ℝ, Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * σ))) ↔ 1 / 2 < σ) ∧
      (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ)))) = (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ)) ∧
      ¬ Summable (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ)) := by
  refine ⟨fun σ => by rw [layer_summable_iff]; constructor <;> intro h <;> linarith, ?_, Nat.Primes.not_summable_one_div⟩
  funext p
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, rpow_neg_one, one_div]

/-- Every layer from the second on converges on `σ > ½`. -/
theorem deep_layer_summable {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-((k : ℝ) * σ))) := by
  rw [layer_summable_iff]
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-! ## 2. The deep layers -/

/-- The deep layers of a prime's lag, `k ≥ 2`: `−log(1 − p^{−s}) − p^{−s}`. -/
def deep (p : Nat.Primes) (s : ℂ) : ℂ := -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) - ((p : ℕ) : ℂ) ^ (-s)

theorem norm_cpow_prime (p : Nat.Primes) (s : ℂ) : ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]

theorem cpow_prime_le {p : Nat.Primes} {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
  rw [norm_cpow_prime]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by linarith)

/-- `p^{−σ} < 3/4` for `σ ≥ ½`. -/
theorem rpow_prime_lt {p : Nat.Primes} {σ : ℝ} (hσ : 1 / 2 ≤ σ) : ((p : ℕ) : ℝ) ^ (-σ) < 3 / 4 := by
  have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  have h1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : ((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √((p : ℕ) : ℝ) := by
    rw [rpow_neg (by linarith), sqrt_eq_rpow]; ring
  have h3 : (4 : ℝ) / 3 < √((p : ℕ) : ℝ) := by
    rw [lt_sqrt (by norm_num)]; linarith
  have h4 : 1 / √((p : ℕ) : ℝ) < 3 / 4 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- **The deep layers of a prime are at most `2 p^{−2σ}`** for `½ ≤ σ ≤ Re s`. -/
theorem norm_deep_le (p : Nat.Primes) {s : ℂ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hs : σ ≤ s.re) :
    ‖deep p s‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
  set z : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hz
  have hz1 : ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := cpow_prime_le hs
  have hz2 : ‖z‖ < 3 / 4 := lt_of_le_of_lt hz1 (rpow_prime_lt hσ)
  have hlog := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at hlog
  have e : deep p s = -(Complex.log (1 + -z) - -z) := by unfold deep; rw [← hz]; ring_nf
  rw [e, norm_neg]
  have hn := norm_nonneg z
  have h1 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ 2 * ‖z‖ ^ 2 := by
    have hd : 0 < 1 - ‖z‖ := by linarith
    have : (1 - ‖z‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ hd (by norm_num)]; linarith
    nlinarith [sq_nonneg ‖z‖]
  have h2 : ‖z‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
    rw [show -(2 * σ) = (-σ) * 2 by ring, rpow_mul (Nat.cast_nonneg _), rpow_two]
    exact pow_le_pow_left₀ hn hz1 2
  linarith

/-- **The deep layers converge on `Re s > ½`.** -/
theorem deep_summable {s : ℂ} (hs : 1 / 2 < s.re) : Summable fun p : Nat.Primes => deep p s := by
  have h := (deep_layer_summable (k := 2) le_rfl hs).mul_left 2
  push_cast at h
  exact Summable.of_norm_bounded h fun p => norm_deep_le p hs.le le_rfl

/-- The sum of the deep layers of all the primes. -/
def deepSum (s : ℂ) : ℂ := ∑' p : Nat.Primes, deep p s

theorem one_sub_mem_slitPlane {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re) : 1 - ((p : ℕ) : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_cpow_prime]; exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have h2 := Complex.re_le_norm (((p : ℕ) : ℂ) ^ (-s))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem differentiableAt_deep (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (deep p) s := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hc : DifferentiableAt ℂ (fun w : ℂ => ((p : ℕ) : ℂ) ^ (-w)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  have hl : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - ((p : ℕ) : ℂ) ^ (-w))) s :=
    ((differentiableAt_const _).sub hc).clog (one_sub_mem_slitPlane hs)
  exact hl.neg.sub hc

/-- **The deep layers are analytic on `Re s > ½`.** -/
theorem deepSum_differentiable : DifferentiableOn ℂ deepSum {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 / 2 < s₀.re := hs₀
  set σ₀ := (1 / 2 + s₀.re) / 2 with hσ₀
  have h1 : 1 / 2 < σ₀ := by rw [hσ₀]; linarith
  have hU : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : s₀ ∈ {s : ℂ | σ₀ < s.re} := by show σ₀ < s₀.re; rw [hσ₀]; linarith
  have hsum := (deep_layer_summable (k := 2) le_rfl h1).mul_left 2
  push_cast at hsum
  have hd : DifferentiableOn ℂ deepSum {s : ℂ | σ₀ < s.re} :=
    Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun p s hs => (differentiableAt_deep p (by have : σ₀ < s.re := hs; linarith)).differentiableWithinAt) hU
      (fun p s hs => norm_deep_le p h1.le (by have : σ₀ < s.re := hs; linarith))
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-! ## 3. The critical line is where the deep layers stop -/

/-- The deep layers of a prime at a real `σ`. -/
def deepR (p : Nat.Primes) (σ : ℝ) : ℝ := -Real.log (1 - ((p : ℕ) : ℝ) ^ (-σ)) - ((p : ℕ) : ℝ) ^ (-σ)

theorem deepR_bounds (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / 2 ≤ deepR p σ ∧ deepR p σ ≤ (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / (1 - ((p : ℕ) : ℝ) ^ (-σ)) := by
  set y := ((p : ℕ) : ℝ) ^ (-σ) with hy
  have hy0 : 0 < y := rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hy1 : y < 1 := rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  constructor
  · have h := sum_le_hasSum (range 2) (fun n _ => div_nonneg (pow_nonneg hy0.le _) (by positivity)) hser
    simp only [sum_range_succ, sum_range_zero] at h
    unfold deepR
    rw [← hy]
    norm_num at h
    linarith
  · have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 - y by linarith)
    unfold deepR
    rw [← hy]
    have hne : 1 - y ≠ 0 := ne_of_gt (by linarith)
    have h2 : (1 - y)⁻¹ - 1 - y = y ^ 2 / (1 - y) := by field_simp; ring
    linarith

/-- **For real `σ > 0` the deep layers converge exactly for `σ > ½`.** -/
theorem deep_real_iff {σ : ℝ} (hσ : 0 < σ) : Summable (fun p : Nat.Primes => deepR p σ) ↔ 1 / 2 < σ := by
  constructor
  · intro h
    by_contra hc
    have hle : σ ≤ 1 / 2 := le_of_not_gt hc
    apply Nat.Primes.not_summable_one_div
    refine (h.mul_left 2).of_nonneg_of_le (fun p => by positivity) fun p => ?_
    have hb := (deepR_bounds p hσ).1
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    have h2 : 1 / ((p : ℕ) : ℝ) ≤ (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
      rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _), one_div, ← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
    linarith
  · intro h
    have hs := (deep_layer_summable (k := 2) le_rfl h).mul_left 4
    push_cast at hs
    refine hs.of_nonneg_of_le (fun p => le_trans (by positivity) (deepR_bounds p hσ).1) fun p => ?_
    have hb := (deepR_bounds p hσ).2
    have hy := rpow_prime_lt (p := p) h.le
    have hy0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
      rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _)]; ring_nf
    have h3 : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / (1 - ((p : ℕ) : ℝ) ^ (-σ)) ≤ 4 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (((p : ℕ) : ℝ) ^ (-σ))]
    rw [← h2]; linarith

/-! ## 4. `ζ` is the first layer times the deep layers -/

theorem first_summable {s : ℂ} (hs : 1 < s.re) : Summable fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s) :=
  Summable.of_norm_bounded ((first_layer_iff s.re).2 hs) fun p => le_of_eq (norm_cpow_prime p s)

/-- **`ζ(s) = exp(first layer) · exp(deep layers)`** for `Re s > 1`. -/
theorem zeta_layers {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = Complex.exp (∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)) * Complex.exp (deepSum s) := by
  rw [← Complex.exp_add, deepSum, ← (first_summable hs).tsum_add (deep_summable (by linarith)), ← riemannZeta_eulerProduct_exp_log hs]
  congr 1
  refine tsum_congr fun p => ?_
  unfold deep
  ring

/-- **The first-layer zeta**: `ζ` with its deep layers divided out. -/
def firstZeta (s : ℂ) : ℂ := riemannZeta s * Complex.exp (-deepSum s)

/-- For `Re s > 1` it is the product over the primes of the one-layer clocks, `exp(Σ_p p^{−s})`. -/
theorem firstZeta_eq {s : ℂ} (hs : 1 < s.re) : firstZeta s = Complex.exp (∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)) := by
  rw [firstZeta, zeta_layers hs, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- **It continues analytically to `Re s > ½`**, away from `s = 1`. -/
theorem firstZeta_differentiable : DifferentiableOn ℂ firstZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
  intro s hs
  have h1 : s ≠ 1 := hs.2
  have h2 : 1 / 2 < s.re := hs.1
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableAt ℂ deepSum s := deepSum_differentiable.differentiableAt (hU.mem_nhds h2)
  exact ((differentiableAt_riemannZeta h1).mul hd.neg.cexp).differentiableWithinAt

/-- **On `Re s > ½` the first layer vanishes exactly where `ζ` does**: the deep layers cannot make or remove a zero. -/
theorem firstZeta_zero_iff (s : ℂ) : firstZeta s = 0 ↔ riemannZeta s = 0 := by
  rw [firstZeta, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

/-- **With the tree's RH, the first layer's product, continued, never vanishes on `Re s > ½`.** -/
theorem firstZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : firstZeta s ≠ 0 := by
  rw [Ne, firstZeta_zero_iff]
  exact RH.zeta_ne_zero_of_half_lt_re s hs

/-! ## 5. The Big Bang waves -/

/-- **The deep layers of a tempered prime's lag are at most `4 p^{−2σ}`**: for roots of modulus one. -/
theorem norm_wave_deep_le (p : Nat.Primes) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {s : ℂ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hs : σ ≤ s.re) :
    ‖rootLag α β (((p : ℕ) : ℂ) ^ (-s)) - (α + β) * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 4 * ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
  set z : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hz
  have hz1 : ‖z‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := cpow_prime_le hs
  have hz2 : ‖z‖ < 3 / 4 := lt_of_le_of_lt hz1 (rpow_prime_lt hσ)
  have hn := norm_nonneg z
  have h2 : ‖z‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
    rw [show -(2 * σ) = (-σ) * 2 by ring, rpow_mul (Nat.cast_nonneg _), rpow_two]
    exact pow_le_pow_left₀ hn hz1 2
  have one : ∀ γ : ℂ, ‖γ‖ = 1 → ‖-Complex.log (1 - γ * z) - γ * z‖ ≤ 2 * ‖z‖ ^ 2 := fun γ hγ => by
    have hw : ‖γ * z‖ = ‖z‖ := by rw [norm_mul, hγ, one_mul]
    have hlog := Complex.norm_log_one_add_sub_self_le (z := -(γ * z)) (by rw [norm_neg, hw]; linarith)
    rw [norm_neg, hw] at hlog
    have e : -Complex.log (1 - γ * z) - γ * z = -(Complex.log (1 + -(γ * z)) - -(γ * z)) := by ring_nf
    rw [e, norm_neg]
    have hd : 0 < 1 - ‖z‖ := by linarith
    have : (1 - ‖z‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ hd (by norm_num)]; linarith
    nlinarith [sq_nonneg ‖z‖]
  have e : rootLag α β z - (α + β) * z = (-Complex.log (1 - α * z) - α * z) + (-Complex.log (1 - β * z) - β * z) := by
    unfold rootLag; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [one α hα, one β hβ]

/-- **For roots of modulus one the deep layers of the lags converge on `Re s > ½`.** -/
theorem wave_deep_summable {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable fun p : Nat.Primes => rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-s)) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-s) := by
  have h := (deep_layer_summable (k := 2) le_rfl hs).mul_left 4
  push_cast at h
  exact Summable.of_norm_bounded h fun p => norm_wave_deep_le p (hα p) (hβ p) hs.le le_rfl

/-- **A wave inside the light cone has roots of modulus one at every prime**, with `α + β = Re λ_p/√p` and `αβ = 1`. -/
theorem wave_roots {lam : ℕ → ℂ} (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ α β : Nat.Primes → ℂ, (∀ p, α p + β p = (((lam (p : ℕ)).re / √((p : ℕ) : ℝ) : ℝ) : ℂ)) ∧ (∀ p, α p * β p = 1) ∧
      (∀ p, ‖α p‖ = 1) ∧ ∀ p, ‖β p‖ = 1 := by
  choose α β hs hm using fun p : Nat.Primes => RH.SpectralShtuka.exists_satake_complex ((lam (p : ℕ)).re / √((p : ℕ) : ℝ)) 1
  have hn : ∀ p, ‖α p‖ = 1 ∧ ‖β p‖ = 1 := fun p => by
    have hc := coeff_le_two (by exact_mod_cast p.2.pos) (hcone p p.2)
    have h4 : ((lam (p : ℕ)).re / √((p : ℕ) : ℝ)) ^ 2 ≤ 4 * 1 := by
      rw [mul_one, ← sq_abs]; nlinarith [abs_nonneg ((lam (p : ℕ)).re / √((p : ℕ) : ℝ))]
    have := norm_roots (a := (lam (p : ℕ)).re / √((p : ℕ) : ℝ)) (p := 1) one_pos (hs p) (by rw [hm p]; try push_cast) h4
    simpa using this
  exact ⟨α, β, hs, fun p => by rw [hm p]; push_cast; rfl, fun p => (hn p).1, fun p => (hn p).2⟩

/-! ## 6. All of it -/

/-- **Below `σ = 1`.** Layer `k` of the primes converges exactly for `kσ > 1`, so the critical line is where the second layer stops, with `Σ 1/p`
there; the deep layers are analytic past `½` and, for real `σ`, stop exactly at `½`; `ζ` is the first layer times the deep layers, so on
`Re s > ½` its zeros are the zeros of the first layer's continued product, of which, by the tree's RH, there are none; and for a wave inside the
light cone the deep layers of its lags converge past `½` too. -/
theorem deep_layers :
    (∀ k σ : ℝ, Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(k * σ))) ↔ 1 < k * σ) ∧
      ¬ Summable (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ)) ∧
      DifferentiableOn ℂ deepSum {s : ℂ | 1 / 2 < s.re} ∧
      (∀ σ : ℝ, 0 < σ → (Summable (fun p : Nat.Primes => deepR p σ) ↔ 1 / 2 < σ)) ∧
      (∀ s : ℂ, 1 < s.re →
        riemannZeta s = Complex.exp (∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)) * Complex.exp (deepSum s)) ∧
      DifferentiableOn ℂ firstZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
      (∀ s : ℂ, firstZeta s = 0 ↔ riemannZeta s = 0) ∧
      (∀ s : ℂ, 1 / 2 < s.re → firstZeta s ≠ 0) ∧
      (∀ {α β : Nat.Primes → ℂ}, (∀ p, ‖α p‖ = 1) → (∀ p, ‖β p‖ = 1) → ∀ {s : ℂ}, 1 / 2 < s.re →
        Summable fun p : Nat.Primes => rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-s)) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-s)) :=
  ⟨layer_summable_iff, Nat.Primes.not_summable_one_div, deepSum_differentiable, fun _ hσ => deep_real_iff hσ, fun _ hs => zeta_layers hs,
    firstZeta_differentiable, firstZeta_zero_iff, fun _ hs => firstZeta_ne_zero hs, fun hα hβ _ hs => wave_deep_summable hα hβ hs⟩

end RH.PrimeLayer
