import Vendor.Whole.Dec28.DensityFabric.MertensSecond
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Mertens' third theorem: `∏_{p ≤ x}(1 − 1/p) · log x → e^{−γ}`

Tom, 2026-12-28: "Prove Mertens".

`MertensSecond.lean` gives `B(x) − log log x → K`, `B(x) = Σ_{p ≤ x} −log(1 − 1/p)`. Here `K = γ`, through `ζ` near `1`:

* **`integral_log_exp`**: `∫₀^∞ log t · e^{−t} dt = −γ`, from Mathlib's `Γ'(1) = −γ` and the derivative of Euler's integral;
  **`laplace_log`**: `ε ∫₀^∞ e^{−εu} log u du = −γ − log ε`.
* **`zetaLog_exp`**, **`zetaLog_add_log_tendsto`**: `Σ_p −log(1 − p^{−1−ε}) = log ζ(1 + ε)` (Euler's product), and with the pole
  of `ζ` at `1`, `log ζ(1 + ε) + log ε → 0` as `ε → 0⁺`.
* **`zetaLog_sub_weighted_tendsto`**: `Σ_p [−log(1 − p^{−1−ε}) − p^{−ε}(−log(1 − 1/p))] → 0` (dominated convergence,
  each term at most `2/p²`).
* **`weighted_eq_laplace`**: `Σ_p p^{−ε}(−log(1 − 1/p)) = ε ∫₀^∞ e^{−εu} B(e^u) du` (Tonelli: `p^{−ε} = ε ∫_{log p}^∞ e^{−εu} du`).
* **`laplace_rem_tendsto`**: with `B(e^u) = log u + K + r(u)`, `r → 0`, `ε ∫₀^∞ e^{−εu} r(u) du → 0`.
* **`K_eq_gamma`**: so `K = γ`; **`mertens_third`**: `Σ_{p ≤ x} −log(1 − 1/p) − log log x → γ`;
  **`mertens_product`**: `∏_{p ≤ x}(1 − 1/p) · log x → e^{−γ}` over the reals, **`mertens_product_nat`** over `ℕ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MertensProd

open Real Finset Filter Topology MeasureTheory

/-! ## 1. The Laplace transform of the logarithm -/

theorem integral_log_exp : ∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have hd := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hopen : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
  have hG := hd.congr_of_eventuallyEq (Filter.mem_of_superset hopen fun s hs => Complex.Gamma_eq_integral hs)
  have hu := hG.unique Complex.hasDerivAt_Gamma_one
  have e : ∀ t : ℝ, (t : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
      ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := fun t => by
    rw [sub_self, Complex.cpow_zero, one_mul]; push_cast; ring
  simp only [e] at hu
  rw [integral_complex_ofReal] at hu
  exact_mod_cast hu

theorem integrableOn_log_exp : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  by_contra h
  have := integral_log_exp
  rw [integral_undef h] at this
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem integrableOn_exp_neg : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi (0 : ℝ) one_pos

theorem integral_exp_neg_eps {ε : ℝ} (hε : 0 < ε) : ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) = 1 := by
  have h := integral_exp_mul_Ioi (a := -ε) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

theorem integrableOn_exp_neg_eps {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u))) (Set.Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) hε

/-- **The Laplace transform of `log`**: `ε ∫₀^∞ e^{−εu} log u du = −γ − log ε`. -/
theorem laplace_log {ε : ℝ} (hε : 0 < ε) :
    ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * Real.log u = -Real.eulerMascheroniConstant - Real.log ε := by
  have hsub := integral_comp_mul_left_Ioi (fun v : ℝ => Real.exp (-v) * Real.log (v / ε)) 0 hε
  simp only [mul_zero] at hsub
  have e1 : ∀ u : ℝ, Real.exp (-(ε * u)) * Real.log (ε * u / ε) = Real.exp (-(ε * u)) * Real.log u := fun u => by
    rw [mul_div_cancel_left₀ _ hε.ne']
  simp only [e1] at hsub
  rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have e2 : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * Real.log (v / ε) =
      ∫ v in Set.Ioi (0 : ℝ), (Real.log v * Real.exp (-v) - Real.log ε * Real.exp (-v)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [Real.log_div (ne_of_gt hv) hε.ne']; ring
  rw [e2, integral_sub integrableOn_log_exp (integrableOn_exp_neg.const_mul _), integral_log_exp,
    integral_const_mul, integral_exp_neg_Ioi_zero]
  ring

theorem integrableOn_exp_log_eps {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * Real.log u) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.log (ε * u) * Real.exp (-(ε * u))) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => Real.log v * Real.exp (-v)) 0 hε).2
      (by simpa using integrableOn_log_exp)
    simpa using this
  have h2 := (integrableOn_exp_neg_eps hε).const_mul (Real.log ε)
  refine (h1.sub h2).congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  show Real.log (ε * u) * Real.exp (-(ε * u)) - Real.log ε * Real.exp (-(ε * u)) = Real.exp (-(ε * u)) * Real.log u
  rw [Real.log_mul hε.ne' hu'.ne']
  ring

/-! ## 2. `ζ` near `1` -/

/-- `Σ_p −log(1 − p^{−(1+ε)})`, the logarithm of `ζ(1 + ε)`. -/
def zetaLog (ε : ℝ) : ℝ := ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + ε)))

theorem zetaLog_exp {ε : ℝ} (hε : 0 < ε) : ((Real.exp (zetaLog ε) : ℝ) : ℂ) = riemannZeta ((1 + ε : ℝ) : ℂ) := by
  have hs : 1 < ((1 + ε : ℝ) : ℂ).re := by simp; linarith
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.ofReal_exp]
  congr 1
  rw [zetaLog, Complex.ofReal_tsum]
  congr 1
  funext p
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hlt : ((p : ℕ) : ℝ) ^ (-(1 + ε)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hpos : 0 ≤ 1 - ((p : ℕ) : ℝ) ^ (-(1 + ε)) := by linarith
  rw [Complex.ofReal_neg, Complex.ofReal_log hpos, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow hp0.le]
  push_cast
  ring_nf

/-- **`log ζ(1 + ε) + log ε → 0`** as `ε → 0⁺`. -/
theorem zetaLog_add_log_tendsto : Tendsto (fun ε => zetaLog ε + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hmap : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro h
      have h' : ((1 + ε : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h
      have := Complex.ofReal_injective h'
      have hε' : (0 : ℝ) < ε := hε
      linarith
  have h := riemannZeta_residue_one.comp hmap
  have hc : Tendsto (fun ε : ℝ => ((ε * Real.exp (zetaLog ε) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply]
    rw [← zetaLog_exp hε]
    push_cast
    ring
  have hr : Tendsto (fun ε : ℝ => ε * Real.exp (zetaLog ε)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp hc
    rw [Complex.one_re] at this
    exact this.congr fun ε => by simp only [Function.comp_apply, Complex.ofReal_re]
  have hl := hr.log one_ne_zero
  rw [Real.log_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [Real.log_mul hε'.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-! ## 3. The comparison -/

/-- `a_p = −log(1 − 1/p)`. -/
def aP (p : Nat.Primes) : ℝ := -Real.log (1 - 1 / ((p : ℕ) : ℝ))

/-- `Σ_p p^{−ε} a_p`. -/
def weighted (ε : ℝ) : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-ε) * aP p

theorem prime_inv_le (p : Nat.Primes) : 0 ≤ 1 / ((p : ℕ) : ℝ) ∧ 1 / ((p : ℕ) : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h2⟩

theorem aP_bounds (p : Nat.Primes) : 1 / ((p : ℕ) : ℝ) ≤ aP p ∧ aP p ≤ 2 * (1 / ((p : ℕ) : ℝ)) := by
  obtain ⟨h0, h1⟩ := prime_inv_le p
  obtain ⟨a, b⟩ := neg_log_one_sub_bounds h0 h1
  refine ⟨a, ?_⟩
  unfold aP
  nlinarith

theorem rpow_split (p : Nat.Primes) (ε : ℝ) :
    ((p : ℕ) : ℝ) ^ (-(1 + ε)) = ((p : ℕ) : ℝ) ^ (-ε) * (1 / ((p : ℕ) : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one, one_div]

theorem summable_prime_rpow {r : ℝ} (hr : r < -1) : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ r :=
  Nat.Primes.summable_rpow.mpr hr

theorem summable_weighted {ε : ℝ} (hε : 0 < ε) : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-ε) * aP p := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ((summable_prime_rpow (r := -(1 + ε))
    (by linarith)).mul_left 2)
  · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have := (aP_bounds p).1
    have := (prime_inv_le p).1
    exact mul_nonneg (Real.rpow_nonneg hp0.le _) (by linarith)
  · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    rw [rpow_split]
    have hu := Real.rpow_nonneg hp0.le (-ε)
    nlinarith [(aP_bounds p).2]

theorem zetaLog_term_bounds (p : Nat.Primes) {ε : ℝ} (hε : 0 ≤ ε) :
    ((p : ℕ) : ℝ) ^ (-(1 + ε)) ≤ -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + ε))) ∧
      -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + ε))) ≤
        ((p : ℕ) : ℝ) ^ (-(1 + ε)) + 2 * (((p : ℕ) : ℝ) ^ (-(1 + ε))) ^ 2 := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
  have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg hp0.le _
  have hx1 : ((p : ℕ) : ℝ) ^ (-(1 + ε)) ≤ 1 / 2 := by
    rw [rpow_split]
    have hu : ((p : ℕ) : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have := prime_inv_le p
    have hu0 := Real.rpow_nonneg hp0.le (-ε)
    nlinarith
  exact neg_log_one_sub_bounds hx0 hx1

theorem summable_zetaLog {ε : ℝ} (hε : 0 < ε) :
    Summable fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + ε))) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ((summable_prime_rpow (r := -(1 + ε))
    (by linarith)).mul_left 2)
  · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have := (zetaLog_term_bounds p hε.le).1
    have := Real.rpow_nonneg hp0.le (-(1 + ε))
    linarith
  · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    obtain ⟨-, hb⟩ := zetaLog_term_bounds p hε.le
    have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg hp0.le _
    have hx1 : ((p : ℕ) : ℝ) ^ (-(1 + ε)) ≤ 1 / 2 := by
      rw [rpow_split]
      have hu : ((p : ℕ) : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      have := prime_inv_le p
      have hu0 := Real.rpow_nonneg hp0.le (-ε)
      nlinarith
    nlinarith

/-- **The comparison**: `Σ_p [−log(1 − p^{−1−ε}) − p^{−ε} a_p] → 0` as `ε → 0⁺`. -/
theorem zetaLog_sub_weighted_tendsto : Tendsto (fun ε => zetaLog ε - weighted ε) (𝓝[>] 0) (𝓝 0) := by
  set f : ℝ → Nat.Primes → ℝ := fun ε p =>
    -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + ε))) - ((p : ℕ) : ℝ) ^ (-ε) * aP p with hf
  have hsumb : Summable fun p : Nat.Primes => 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) :=
    (summable_prime_rpow (by norm_num)).mul_left 2
  have hlim : ∀ p : Nat.Primes, Tendsto (f · p) (𝓝[>] 0) (𝓝 0) := by
    intro p
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpne : ((p : ℕ) : ℝ) ≠ 0 := hp0.ne'
    have hc1 : ContinuousAt (fun ε : ℝ => ((p : ℕ) : ℝ) ^ (-(1 + ε))) 0 :=
      (Real.continuousAt_const_rpow hpne).comp (by fun_prop)
    have hc2 : ContinuousAt (fun ε : ℝ => ((p : ℕ) : ℝ) ^ (-ε)) 0 :=
      (Real.continuousAt_const_rpow hpne).comp (by fun_prop)
    have hv : 1 - ((p : ℕ) : ℝ) ^ (-(1 + 0 : ℝ)) ≠ 0 := by
      have := (prime_inv_le p).2
      rw [show -(1 + 0 : ℝ) = -1 by ring, Real.rpow_neg_one, ← one_div]
      linarith
    have hc : ContinuousAt (f · p) 0 := by
      refine ContinuousAt.sub (ContinuousAt.neg ?_) (hc2.mul continuousAt_const)
      exact (continuousAt_const.sub hc1).log hv
    have h0 : f 0 p = 0 := by
      simp only [hf, aP, neg_zero, Real.rpow_zero, one_mul, add_zero]
      rw [Real.rpow_neg_one, ← one_div]
      ring
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at this
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : Nat.Primes, ‖f ε p‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε p
    obtain ⟨hε0, -⟩ := hε
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    obtain ⟨z1, z2⟩ := zetaLog_term_bounds p hε0.le
    obtain ⟨a1, a2⟩ := aP_bounds p
    obtain ⟨y0, y1⟩ := prime_inv_le p
    have hu0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-ε) := Real.rpow_nonneg hp0.le _
    have hu1 : ((p : ℕ) : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have hsq : ((p : ℕ) : ℝ) ^ (-2 : ℝ) = (1 / ((p : ℕ) : ℝ)) ^ 2 := by
      rw [Real.rpow_neg hp0.le, Real.rpow_two, one_div, inv_pow]
    rw [Real.norm_eq_abs, abs_le, hsq]
    simp only [hf]
    rw [rpow_split] at z1 z2 ⊢
    set u := ((p : ℕ) : ℝ) ^ (-ε)
    set y := 1 / ((p : ℕ) : ℝ)
    have a2' : aP p ≤ y + 2 * y ^ 2 := by
      have := (neg_log_one_sub_bounds y0 y1).2
      unfold aP; exact this
    have huu : u * u ≤ 1 := by nlinarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a2' hu0, mul_le_mul_of_nonneg_right hu1 (sq_nonneg y)]
    · nlinarith [mul_le_mul_of_nonneg_left a1 hu0, mul_le_mul_of_nonneg_right huu (sq_nonneg y)]
  have h := tendsto_tsum_of_dominated_convergence hsumb hlim hbound
  rw [tsum_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  simp only [hf]
  rw [Summable.tsum_sub (summable_zetaLog hε') (summable_weighted hε')]
  rfl

/-! ## 4. The Laplace form of the weighted sum -/

theorem weighted_eq_nat {ε : ℝ} : weighted ε = ∑' n : ℕ, (n : ℝ) ^ (-ε) * cA n := by
  have hs : Function.support (fun n : ℕ => (n : ℝ) ^ (-ε) * cA n) ⊆ {n | n.Prime} := by
    intro n hn
    by_contra hp
    have hp' : ¬ n.Prime := hp
    apply hn
    simp only [cA, if_neg hp', mul_zero]
  rw [← tsum_subtype_eq_of_support_subset hs]
  unfold weighted
  refine tsum_congr fun p => ?_
  show _ = ((p : ℕ) : ℝ) ^ (-ε) * cA (p : ℕ)
  simp only [cA, aP, if_pos p.2]

theorem cA_nonneg (n : ℕ) : 0 ≤ cA n := by
  unfold cA
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hy0 : (0 : ℝ) ≤ 1 / n := by positivity
    have hy1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith [(neg_log_one_sub_bounds hy0 hy1).1]
  · exact le_rfl

theorem summable_weighted_nat {ε : ℝ} (hε : 0 < ε) : Summable fun n : ℕ => (n : ℝ) ^ (-ε) * cA n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (cA_nonneg n))
    (fun n => ?_) ((Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left 2)
  unfold cA
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hn0 : (0 : ℝ) < n := by linarith
    have hy0 : (0 : ℝ) ≤ 1 / n := by positivity
    have hy1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have hb := (neg_log_one_sub_bounds hy0 hy1).2
    have hsplit : (n : ℝ) ^ (-(1 + ε)) = (n : ℝ) ^ (-ε) * (1 / n) := by
      rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hn0, Real.rpow_neg_one, one_div]
    rw [hsplit]
    have hu0 := Real.rpow_nonneg hn0.le (-ε)
    have hb2 : -Real.log (1 - 1 / (n : ℝ)) ≤ 2 * (1 / n) := by nlinarith
    have := mul_le_mul_of_nonneg_left hb2 hu0
    linarith
  · simp only [mul_zero]; positivity

/-- The term of the Laplace form: `cA n · ε e^{−εu}` for `u ≥ log n`. -/
def lapTerm (ε : ℝ) (n : ℕ) (u : ℝ) : ℝ := (Set.Ici (Real.log n)).indicator (fun u => cA n * (ε * Real.exp (-(ε * u)))) u

theorem integral_lapTerm {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), lapTerm ε n u = (n : ℝ) ^ (-ε) * cA n := by
  by_cases hp : n.Prime
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    have hl : 0 < Real.log n := Real.log_pos hn1
    unfold lapTerm
    rw [setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.2 (Set.Ici_subset_Ioi.2 hl), integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_const_mul]
    have h := integral_exp_mul_Ioi (a := -ε) (by linarith) (Real.log n)
    simp only [neg_mul] at h
    rw [h, Real.rpow_def_of_pos (by linarith)]
    field_simp
  · unfold lapTerm
    simp [cA, if_neg hp]

theorem integrable_lapTerm {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    IntegrableOn (lapTerm ε n) (Set.Ioi 0) := by
  unfold lapTerm
  exact (((integrableOn_exp_neg_eps hε).const_mul ε).const_mul (cA n)).indicator measurableSet_Ici

theorem tsum_lapTerm {ε : ℝ} {u : ℝ} (hu : 0 < u) :
    ∑' n : ℕ, lapTerm ε n u = B (Real.exp u) * (ε * Real.exp (-(ε * u))) := by
  have hfl : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by norm_num; linarith [Real.add_one_le_exp u])
  rw [tsum_eq_sum (s := Icc 0 ⌊Real.exp u⌋₊)]
  · unfold B
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    unfold lapTerm
    by_cases hn0 : n = 0
    · subst hn0; simp [cA]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      have hle : (n : ℝ) ≤ Real.exp u :=
        (Nat.le_floor_iff (Real.exp_pos u).le).1 (mem_Icc.1 hn).2
      rw [Set.indicator_of_mem]
      exact Set.mem_Ici.2 ((Real.log_le_iff_le_exp (by linarith)).2 hle)
  · intro n hn
    have hgt : Real.exp u < n := by
      have : ⌊Real.exp u⌋₊ < n := by simp only [mem_Icc, not_and, not_le] at hn; exact hn (Nat.zero_le _)
      exact (Nat.floor_lt (Real.exp_pos u).le).1 this
    unfold lapTerm
    rw [Set.indicator_of_notMem]
    intro hmem
    have := (Real.log_le_iff_le_exp (by linarith [Real.exp_pos u])).1 (Set.mem_Ici.1 hmem)
    linarith

/-- **The weighted sum is a Laplace transform**: `Σ_p p^{−ε} a_p = ε ∫₀^∞ e^{−εu} B(e^u) du`. -/
theorem weighted_eq_laplace {ε : ℝ} (hε : 0 < ε) :
    weighted ε = ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * B (Real.exp u) := by
  rw [weighted_eq_nat]
  have hsum : Summable fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖lapTerm ε n u‖ := by
    refine (summable_weighted_nat hε).congr fun n => ?_
    rw [← integral_lapTerm hε n]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold lapTerm
    exact Set.indicator_nonneg (fun u _ => mul_nonneg (cA_nonneg n)
      (mul_nonneg hε.le (Real.exp_pos _).le)) u
  have h := integral_tsum_of_summable_integral_norm (fun n => integrable_lapTerm hε n) hsum
  simp only [integral_lapTerm hε] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [tsum_lapTerm hu]
  ring

/-! ## 5. The Abelian limit -/

/-- `r(u) = B(e^u) − log u − K`. -/
def rem (u : ℝ) : ℝ := B (Real.exp u) - Real.log u - K

theorem rem_tendsto : Tendsto rem atTop (𝓝 0) := by
  have h := (mertens_log.comp Real.tendsto_exp_atTop).sub_const K
  rw [sub_self] at h
  refine h.congr fun u => ?_
  simp only [Function.comp_apply, Real.log_exp, rem]

theorem measurable_B : Measurable B := by
  have : B = (fun n : ℕ => ∑ k ∈ Icc 0 n, cA k) ∘ Nat.floor := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

theorem measurable_rem : Measurable rem :=
  ((measurable_B.comp Real.measurable_exp).sub Real.measurable_log).sub_const K

theorem B_mono {x y : ℝ} (h : x ≤ y) : B x ≤ B y := by
  unfold B
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono h)) fun n _ _ => cA_nonneg n

theorem B_nonneg (x : ℝ) : 0 ≤ B x := sum_nonneg fun n _ => cA_nonneg n

theorem rem_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → |rem u| ≤ C + |Real.log u| := by
  obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.1 rem_tendsto) 1 one_pos
  refine ⟨1 + B (Real.exp (max U 1)) + |K|, by linarith [B_nonneg (Real.exp (max U 1)), abs_nonneg K],
    fun u hu => ?_⟩
  rcases le_or_gt (max U 1) u with h | h
  · have := hU u (le_trans (le_max_left _ _) h)
    rw [Real.dist_eq, sub_zero] at this
    have := abs_nonneg (Real.log u)
    have := B_nonneg (Real.exp (max U 1))
    have := abs_nonneg K
    linarith
  · have hB := B_mono (Real.exp_le_exp.2 h.le)
    have hB0 := B_nonneg (Real.exp u)
    unfold rem
    calc |B (Real.exp u) - Real.log u - K| ≤ |B (Real.exp u)| + |Real.log u| + |K| := by
          have := abs_sub (B (Real.exp u) - Real.log u) K
          have := abs_sub (B (Real.exp u)) (Real.log u)
          linarith
      _ ≤ 1 + B (Real.exp (max U 1)) + |K| + |Real.log u| := by
          rw [abs_of_nonneg hB0]; linarith

theorem integrableOn_abs_log_Ioc {U : ℝ} (hU : 0 ≤ U) : IntegrableOn (fun u : ℝ => |Real.log u|) (Set.Ioc 0 U) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hU).1 (intervalIntegral.intervalIntegrable_log' (a := 0) (b := U))
  exact h.abs

theorem integrableOn_exp_abs_log {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * |Real.log u|) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => |Real.exp (-(ε * u)) * Real.log u|) (Set.Ioi 0) :=
    (integrableOn_exp_log_eps hε).abs
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  show |Real.exp (-(ε * u)) * Real.log u| = Real.exp (-(ε * u)) * |Real.log u|
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

theorem integrableOn_exp_rem {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * rem u) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := rem_bound
  refine (((integrableOn_exp_neg_eps hε).const_mul C).add (integrableOn_exp_abs_log hε)).mono' ?_ ?_
  · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul measurable_rem).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    show _ ≤ C * Real.exp (-(ε * u)) + Real.exp (-(ε * u)) * |Real.log u|
    have := hC u hu
    have he := (Real.exp_pos (-(ε * u))).le
    nlinarith [mul_le_mul_of_nonneg_left this he]

/-- **The Abelian limit**: `ε ∫₀^∞ e^{−εu} r(u) du → 0` as `ε → 0⁺`. -/
theorem laplace_rem_tendsto :
    Tendsto (fun ε => ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * rem u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := rem_bound
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨U₀, hU₀⟩ := (Metric.tendsto_atTop.1 rem_tendsto) (η / 2) (by linarith)
  set U := max U₀ 1 with hUdef
  have hU1 : 1 ≤ U := le_max_right _ _
  have hIoc : IntegrableOn (fun u : ℝ => C + |Real.log u|) (Set.Ioc 0 U) :=
    (integrableOn_const (by simp)).add (integrableOn_abs_log_Ioc (by linarith))
  set A := ∫ u in Set.Ioc 0 U, (C + |Real.log u|) with hA
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun u _ => by positivity
  refine ⟨η / (2 * (A + 1)), by positivity, fun ε hε hdist => ?_⟩
  have hε0 : (0 : ℝ) < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
  rw [Real.dist_eq, sub_zero]
  have hint := integrableOn_exp_rem hε0
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ U),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (Set.Ioc_subset_Ioi_self)) (hint.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
  have h1 : |∫ u in Set.Ioc 0 U, Real.exp (-(ε * u)) * rem u| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hIoc ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun u hu => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-(ε * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
    have := hC u hu.1
    have := abs_nonneg (rem u)
    nlinarith [Real.exp_pos (-(ε * u))]
  have h2 : |∫ u in Set.Ioi U, Real.exp (-(ε * u)) * rem u| ≤ η / 2 / ε := by
    have hb : IntegrableOn (fun u : ℝ => η / 2 * Real.exp (-(ε * u))) (Set.Ioi U) := by
      have h := (exp_neg_integrableOn_Ioi U hε0).const_mul (η / 2)
      simp only [neg_mul] at h
      exact h
    calc |∫ u in Set.Ioi U, Real.exp (-(ε * u)) * rem u|
        ≤ ∫ u in Set.Ioi U, η / 2 * Real.exp (-(ε * u)) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hb ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun u hu => ?_))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          have := hU₀ u (le_trans (le_max_left _ _) (le_of_lt hu))
          rw [Real.dist_eq, sub_zero] at this
          exact mul_le_mul_of_nonneg_right this.le (Real.exp_pos _).le
      _ = η / 2 * (Real.exp (-(ε * U)) / ε) := by
          rw [integral_const_mul]
          have h := integral_exp_mul_Ioi (a := -ε) (by linarith) U
          simp only [neg_mul] at h
          rw [h]
          field_simp
      _ ≤ η / 2 / ε := by
          have he : Real.exp (-(ε * U)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hε0]
          nlinarith
  calc |ε * ((∫ u in Set.Ioc 0 U, Real.exp (-(ε * u)) * rem u) + ∫ u in Set.Ioi U, Real.exp (-(ε * u)) * rem u)|
      ≤ ε * A + ε * (η / 2 / ε) := by
        rw [abs_mul, abs_of_pos hε0]
        have h3 := abs_add_le (∫ u in Set.Ioc 0 U, Real.exp (-(ε * u)) * rem u)
          (∫ u in Set.Ioi U, Real.exp (-(ε * u)) * rem u)
        have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
        have h5 := mul_le_mul_of_nonneg_left h1 hε0.le
        have h6 := mul_le_mul_of_nonneg_left h2 hε0.le
        nlinarith
    _ < η := by
        rw [mul_div_cancel₀ _ hε0.ne']
        have : ε * A < η / 2 := by
          have h3 : ε * A ≤ η / (2 * (A + 1)) * A := mul_le_mul_of_nonneg_right hdist.le hA0
          have h4 : η / (2 * (A + 1)) * A < η / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        linarith

/-! ## 6. `K = γ` -/

/-- **`Σ_p p^{−ε} a_p + log ε → K − γ`.** -/
theorem weighted_add_log_tendsto :
    Tendsto (fun ε => weighted ε + Real.log ε) (𝓝[>] 0) (𝓝 (K - Real.eulerMascheroniConstant)) := by
  have h := laplace_rem_tendsto.add_const (K - Real.eulerMascheroniConstant)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  rw [weighted_eq_laplace hε0]
  have i1 : IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * Real.log u) (Set.Ioi 0) := integrableOn_exp_log_eps hε0
  have i2 : IntegrableOn (fun u : ℝ => K * Real.exp (-(ε * u))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_eps hε0).const_mul K
  have i3 : IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * rem u) (Set.Ioi 0) := integrableOn_exp_rem hε0
  have i12 : IntegrableOn (fun u : ℝ => Real.exp (-(ε * u)) * Real.log u + K * Real.exp (-(ε * u))) (Set.Ioi 0) :=
    i1.add i2
  have hs : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * B (Real.exp u) =
      ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-(ε * u)) * Real.log u + K * Real.exp (-(ε * u))) +
        Real.exp (-(ε * u)) * rem u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by unfold rem; ring
  rw [hs, integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have h1 := laplace_log hε0
  have h2 := integral_exp_neg_eps hε0
  have e2 : ε * ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * Real.log u) +
      K * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u))) =
      (ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u)) * Real.log u) +
        K * (ε * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(ε * u))) := by ring
  rw [mul_add, e2, h1, h2]
  ring

/-- **The constant of Mertens' product is Euler's**: `K = γ`. -/
theorem K_eq_gamma : K = Real.eulerMascheroniConstant := by
  have h1 := weighted_add_log_tendsto
  have h2 : Tendsto (fun ε => weighted ε + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have := zetaLog_add_log_tendsto.sub zetaLog_sub_weighted_tendsto
    rw [sub_zero] at this
    refine this.congr fun ε => ?_
    ring
  have := tendsto_nhds_unique h1 h2
  linarith

/-! ## 7. Mertens' third theorem -/

/-- **Mertens' third theorem, logarithmic form**: `Σ_{p ≤ x} −log(1 − 1/p) − log log x → γ`. -/
theorem mertens_third :
    Tendsto (fun x : ℝ => B x - Real.log (Real.log x)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  rw [← K_eq_gamma]; exact mertens_log

/-- `∏_{p ≤ x}(1 − 1/p) = e^{−B(x)}`. -/
theorem prod_eq_exp_neg_B (x : ℝ) :
    ∏ k ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (k : ℝ)) = Real.exp (-B x) := by
  unfold B
  rw [← sum_neg_distrib, Real.exp_sum, ← Finset.prod_filter_mul_prod_filter_not (Icc 0 ⌊x⌋₊) Nat.Prime]
  have hnp : ∏ k ∈ (Icc 0 ⌊x⌋₊).filter (fun k => ¬ k.Prime), Real.exp (-cA k) = 1 :=
    prod_eq_one fun k hk => by simp [cA, if_neg (mem_filter.1 hk).2]
  rw [hnp, mul_one]
  refine prod_congr rfl fun k hk => ?_
  have hp := (mem_filter.1 hk).2
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  simp only [cA, if_pos hp, neg_neg]
  rw [Real.exp_log hpos]

/-- **Mertens' third theorem**: `∏_{p ≤ x}(1 − 1/p) · log x → e^{−γ}`. -/
theorem mertens_product :
    Tendsto (fun x : ℝ => (∏ k ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (k : ℝ))) * Real.log x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (Real.continuous_exp.tendsto _).comp (mertens_third.neg)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [prod_eq_exp_neg_B, neg_sub, Real.exp_sub, Real.exp_log (Real.log_pos hx), Real.exp_neg]
  ring

/-- **Mertens' third theorem over the integers.** -/
theorem mertens_product_nat :
    Tendsto (fun x : ℕ => (∏ k ∈ (Icc 0 x).filter Nat.Prime, (1 - 1 / (k : ℝ))) * Real.log x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  refine (mertens_product.comp tendsto_natCast_atTop_atTop).congr fun x => ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

end RH.MertensProd
