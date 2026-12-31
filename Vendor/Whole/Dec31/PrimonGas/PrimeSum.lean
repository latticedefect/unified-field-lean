import Vendor.Whole.Dec24.RankCircuitsRH.VonKochConverse
import Vendor.Whole.Dec24.PrimeErrors.PNTError
import Vendor.Whole.Oct30.ZetaPoleDoor
import Definitions.Def_RH_DeepRH_PrimeSum
import Definitions.Def_RH_DeepRH_PoleCorrection
import Mathlib

/-!
# PrimeSum: the primes against their density, right of the critical line

With the sharp prime number theorem `|θ(x) − x| ≤ C √x log² x` (`RH.PrimeErrors.theta_sharp`, from the tree's RH; the `θ`
form of von Koch's bound `RH.RankCircuitsRH.psiBound`), the sum of `p^{−s}` over the primes below `N`, less the integral of
`t^{−s}` against the density `(1 − 1/t)/log t` up to `N` (`RH.DeepRH.EN`), converges locally uniformly on `Re s > ½`.

Partial summation is the Ward line's (`RH.BlowupReader.Line.prime_sum_abel`, weight `wt s u = u^{−s}/log u`). With
`θ = u + R`: `Σ_{P<p≤Q} p^{−s} − ∫_P^Q wt = wt(Q)R(Q) − wt(P)R(P) − ∫_P^Q wt'·R`. On `Re s ≥ σ₀ > ½`, `|s| ≤ S`, with
`δ = (σ₀ − ½)/2` and `log² u ≤ (4/δ²) u^δ`, the boundary terms are `O(P^{−δ})` and the integrand is `O(u^{−1−δ})`, so the
tail is `O(P^{−δ})` uniformly (`cauchy_bound`). The density's integrand is `wt − wt/u`; the second piece is `O(u^{−1−δ})`, and the
shift between `[P, Q]` and `[P + 1, Q + 1]` costs `O(P^{−δ})`. A uniform Cauchy criterion on each compact set gives the limit.
`EN_continuousOn` is `ZetaPoleDoor.corr_differentiable` (the same integral, entire in `s`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace RH.PrimonGas

open RH.BlowupReader.Line (wt wtD hasDerivAt_wt wtD_cont cpow_cont norm_cpow_neg one_le_log prime_sum_abel)

/-- Each `E_N` is continuous right of the line. -/
theorem EN_continuousOn (N : ℕ) : ContinuousOn (RH.DeepRH.EN N) {s : ℂ | 1 / 2 < s.re} :=
  (ZetaPoleDoor.corr_differentiable N).continuous.continuousOn

/-! ### The prime sum and the density integral between two levels -/

/-- The primes in `[P + 1, Q + 1)` are the primes in `(P, Q]`. -/
lemma primeSum_succ_sub (s : ℂ) {P Q : ℕ} (hPQ : P ≤ Q) :
    RH.DeepRH.primeSum (Q + 1) s - RH.DeepRH.primeSum (P + 1) s =
      ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) := by
  simp only [RH.DeepRH.primeSum, Nat.primesBelow, Finset.sum_filter]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : P + 1 ≤ Q + 1), add_sub_cancel_left,
    Finset.Ico_add_one_add_one_eq_Ioc]

/-- The density's integrand has size at most `1` on `t > 1`, `Re s ≥ 0`. -/
lemma integrand_norm_le {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ} (ht : 1 < t) :
    ‖(t : ℂ) ^ (-s) * ((RH.DeepRH.kern t : ℝ) : ℂ)‖ ≤ 1 := by
  have h0 : 0 ≤ RH.DeepRH.kern t := ZetaPoleDoor.kern_nonneg ht
  have h2 : RH.DeepRH.kern t ≤ 1 := ZetaPoleDoor.kern_le_one ht
  rw [norm_mul, norm_cpow_neg s (by linarith), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have h1 : t ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
  nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (-s.re)]

lemma kern_contAt {t : ℝ} (ht : 1 < t) : ContinuousAt RH.DeepRH.kern t := by
  unfold RH.DeepRH.kern
  exact (continuousAt_const.sub (continuousAt_inv₀ (by linarith))).div
    (Real.continuousAt_log (by linarith)) (Real.log_pos ht).ne'

lemma integrand_contOn (s : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s) * ((RH.DeepRH.kern t : ℝ) : ℂ)) (Ioi 1) := by
  intro t ht
  have ht' : (1 : ℝ) < t := ht
  exact ((cpow_cont (-s) (by linarith)).mul
    (continuous_ofReal.continuousAt.comp (kern_contAt ht'))).continuousWithinAt

lemma integrand_intervalIntegrable {s : ℂ} (hs : 0 ≤ s.re) {b : ℝ} (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s) * ((RH.DeepRH.kern t : ℝ) : ℂ)) volume 1 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    ((Complex.measurable_ofReal.pow_const (-s)).mul
      (Complex.measurable_ofReal.comp ZetaPoleDoor.kern_measurable)).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => integrand_norm_le hs ht.1)

/-- The density's integrand is `wt − wt/u`. -/
lemma integrand_eq (s : ℂ) (t : ℝ) :
    (t : ℂ) ^ (-s) * ((RH.DeepRH.kern t : ℝ) : ℂ) = wt s t - wt s t * (t : ℂ)⁻¹ := by
  simp only [RH.DeepRH.kern, wt]
  push_cast
  ring

lemma wt_contAt (s : ℂ) {u : ℝ} (hu : 1 < u) : ContinuousAt (wt s) u :=
  (hasDerivAt_wt s hu).continuousAt

lemma wt_intervalIntegrable (s : ℂ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (wt s) volume a b :=
  ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le hab] at hx
    exact (wt_contAt s (by linarith [hx.1])).continuousWithinAt

lemma wtInv_intervalIntegrable (s : ℂ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => wt s t * (t : ℂ)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le hab] at hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hx.1] : x ≠ 0)
    exact ((wt_contAt s (by linarith [hx.1])).mul
      (continuous_ofReal.continuousAt.inv₀ hx0)).continuousWithinAt

/-- `E_M − E_N = ∫_N^M (wt − wt/u)` for `1 < N ≤ M`. -/
lemma EN_sub {s : ℂ} (hs : 0 ≤ s.re) {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    RH.DeepRH.EN M s - RH.DeepRH.EN N s =
      (∫ t in (N : ℝ)..M, wt s t) - ∫ t in (N : ℝ)..M, wt s t * (t : ℂ)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hM1 : (1 : ℝ) ≤ M := hN1.trans hNM'
  unfold RH.DeepRH.EN
  rw [← intervalIntegral.integral_of_le hM1, ← intervalIntegral.integral_of_le hN1,
    intervalIntegral.integral_interval_sub_left (integrand_intervalIntegrable hs hM1)
      (integrand_intervalIntegrable hs hN1),
    ← intervalIntegral.integral_sub (wt_intervalIntegrable s hN1' hNM')
      (wtInv_intervalIntegrable s hN1' hNM')]
  exact intervalIntegral.integral_congr fun t _ => integrand_eq s t

/-! ### Partial summation against `θ = u + R` -/

/-- Integration by parts of the main term: `∫_P^Q wt = wt(Q)Q − wt(P)P − ∫_P^Q wt'·u`. -/
lemma integral_wt (s : ℂ) {P Q : ℝ} (hP : 1 < P) (hPQ : P ≤ Q) :
    ∫ u in P..Q, wt s u = wt s Q * Q - wt s P * P - ∫ u in P..Q, wtD s u * u := by
  have hsub : ∀ x ∈ uIcc P Q, 1 < x := fun x hx => by
    rw [uIcc_of_le hPQ] at hx; linarith [hx.1]
  have hderiv : ∀ x ∈ uIcc P Q, HasDerivAt (fun y : ℝ => wt s y * (y : ℂ)) (wtD s x * x + wt s x) x := by
    intro x hx
    refine ((hasDerivAt_wt s (hsub x hx)).mul (hasDerivAt_id x).ofReal_comp).congr_deriv ?_
    simp
  have hc1 : IntervalIntegrable (fun u => wtD s u * u) volume P Q :=
    ContinuousOn.intervalIntegrable fun x hx =>
      ((wtD_cont s (hsub x hx)).mul continuous_ofReal.continuousAt).continuousWithinAt
  have hc2 : IntervalIntegrable (wt s) volume P Q := wt_intervalIntegrable s hP hPQ
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.add hc2)
  rw [intervalIntegral.integral_add hc1 hc2] at hF
  linear_combination hF

lemma theta_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => (Chebyshev.theta u : ℂ)) volume a b := by
  have h : IntervalIntegrable Chebyshev.theta volume a b := Chebyshev.theta_mono.intervalIntegrable
  exact ⟨h.1.ofReal, h.2.ofReal⟩

/-- **Partial summation with the error `R = θ − u`.** -/
lemma prime_sum_sub_integral (s : ℂ) {P Q : ℕ} (hP : 3 ≤ P) (hPQ : P ≤ Q) :
    ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s) - ∫ u in (P : ℝ)..Q, wt s u =
      wt s Q * ((Chebyshev.theta Q - Q : ℝ) : ℂ) - wt s P * ((Chebyshev.theta P - P : ℝ) : ℂ) -
        ∫ u in (P : ℝ)..Q, wtD s u * ((Chebyshev.theta u - u : ℝ) : ℂ) := by
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hab := prime_sum_abel s hP hPQ
  have hibp := integral_wt s (by linarith) hPQ'
  have hsub : ∀ x ∈ uIcc (P : ℝ) Q, 1 < x := fun x hx => by
    rw [uIcc_of_le hPQ'] at hx; linarith [hx.1]
  have hwc : ContinuousOn (wtD s) (uIcc (P : ℝ) Q) := fun x hx => (wtD_cont s (hsub x hx)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun u => wtD s u * (Chebyshev.theta u : ℂ)) volume P Q :=
    (theta_intervalIntegrable _ _).continuousOn_mul hwc
  have hi2 : IntervalIntegrable (fun u => wtD s u * u) volume P Q :=
    ContinuousOn.intervalIntegrable fun x hx =>
      ((wtD_cont s (hsub x hx)).mul continuous_ofReal.continuousAt).continuousWithinAt
  have hsplit : ∫ u in (P : ℝ)..Q, wtD s u * ((Chebyshev.theta u - u : ℝ) : ℂ) =
      (∫ u in (P : ℝ)..Q, wtD s u * (Chebyshev.theta u : ℂ)) - ∫ u in (P : ℝ)..Q, wtD s u * u := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ => by push_cast; ring
  push_cast at hab hibp hsplit ⊢
  linear_combination hab - hibp + hsplit

/-! ### Sizes -/

/-- `√u log² u ≤ (4/δ²) u^{½ + δ}` for `u ≥ 1`, `δ > 0`. -/
lemma sqrt_log_sq_le {δ u : ℝ} (hδ : 0 < δ) (hu : 1 ≤ u) :
    Real.sqrt u * Real.log u ^ 2 ≤ 4 / δ ^ 2 * u ^ (1 / 2 + δ) := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 ≤ Real.log u := Real.log_nonneg hu
  have hl := Real.log_le_rpow_div hu0.le (by linarith : 0 < δ / 2)
  have hsq : Real.log u ^ 2 ≤ (u ^ (δ / 2) / (δ / 2)) ^ 2 := pow_le_pow_left₀ hL0 hl 2
  have he : (u ^ (δ / 2) / (δ / 2)) ^ 2 = 4 / δ ^ 2 * u ^ δ := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
    field_simp
    norm_num
  rw [Real.sqrt_eq_rpow, Real.rpow_add hu0]
  calc u ^ (1 / 2 : ℝ) * Real.log u ^ 2 ≤ u ^ (1 / 2 : ℝ) * (4 / δ ^ 2 * u ^ δ) := by
        gcongr; exact hsq.trans he.le
    _ = _ := by ring

/-- `‖wt s u‖ ≤ u^{−Re s}` for `u ≥ 3`. -/
lemma norm_wt_le (s : ℂ) {u : ℝ} (hu : 3 ≤ u) : ‖wt s u‖ ≤ u ^ (-s.re) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  rw [wt, norm_div, norm_cpow_neg s hu0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact div_le_self (Real.rpow_nonneg hu0.le _) hL

/-- `‖wt' s u‖ ≤ (‖s‖ + 1) u^{−Re s − 1}` for `u ≥ 3`. -/
lemma norm_wtD_le' (s : ℂ) {u : ℝ} (hu : 3 ≤ u) : ‖wtD s u‖ ≤ (‖s‖ + 1) * u ^ (-s.re - 1) := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hL := one_le_log hu
  have hX0 : 0 ≤ u ^ (-s.re) := Real.rpow_nonneg hu0.le _
  have he : u ^ (-s.re - 1) = u ^ (-s.re) / u := by
    rw [Real.rpow_sub hu0, Real.rpow_one]
  rw [he, wtD]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_cpow_neg s hu0,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0,
    abs_of_pos (by linarith : 0 < Real.log u)]
  have hA : ‖s‖ * u ^ (-s.re) / (u * Real.log u) ≤ ‖s‖ * (u ^ (-s.re) / u) := by
    rw [mul_div_assoc]
    gcongr
    exact le_mul_of_one_le_right hu0.le hL
  have hB : u ^ (-s.re) / (u * Real.log u ^ 2) ≤ u ^ (-s.re) / u := by
    gcongr
    exact le_mul_of_one_le_right hu0.le (by nlinarith)
  linarith

lemma rpow_le_of_le {u a b : ℝ} (hu : 1 ≤ u) (hab : a ≤ b) : u ^ a ≤ u ^ b :=
  Real.rpow_le_rpow_of_exponent_le hu hab

/-- `∫_a^b u^{−1−δ} ≤ a^{−δ}/δ`. -/
lemma integral_rpow_le {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, u ^ (-1 - δ) ≤ a ^ (-δ) / δ := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h => by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have : -1 - δ + 1 = -δ := by ring
  rw [this, div_neg, ← neg_div, neg_sub]
  have hb : 0 ≤ b ^ (-δ) := Real.rpow_nonneg (by linarith) _
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

lemma rpow_intervalIntegrable {r a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    IntervalIntegrable (fun u : ℝ => c * u ^ r) volume a b := by
  refine (intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)).const_mul c
  rw [uIcc_of_le hab]; exact fun h => by linarith [h.1]

/-- `‖∫_a^b f‖ ≤ c a^{−δ}/δ` when `‖f u‖ ≤ c u^{−1−δ}` on `(a, b]`. -/
lemma norm_integral_le_rpow {f : ℝ → ℂ} {c δ a b : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ u ∈ Ioc a b, ‖f u‖ ≤ c * u ^ (-1 - δ)) :
    ‖∫ u in a..b, f u‖ ≤ c * (a ^ (-δ) / δ) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ hf)
    (rpow_intervalIntegrable ha hab c)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_rpow_le hδ ha hab) hc

/-! ### The uniform Cauchy bound -/

lemma norm_six (a b c d e f : ℂ) : ‖a - b - c + d - e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a - b - c + d - e) f
  have h2 := norm_sub_le (a - b - c + d) e
  have h3 := norm_add_le (a - b - c) d
  have h4 := norm_sub_le (a - b) c
  have h5 := norm_sub_le a b
  linarith

/-- **The tail between two levels is `O(P^{−δ})`, uniformly on `Re s ≥ σ₀ > ½`, `‖s‖ ≤ S`.** -/
lemma cauchy_bound {σ0 S : ℝ} (hσ0 : 1 / 2 < σ0) (hS : 0 ≤ S) :
    ∃ c δ : ℝ, 0 < δ ∧ ∀ s : ℂ, σ0 ≤ s.re → ‖s‖ ≤ S → ∀ P Q : ℕ, 3 ≤ P → P ≤ Q →
      ‖(RH.DeepRH.primeSum (Q + 1) s - RH.DeepRH.EN (Q + 1) s) -
        (RH.DeepRH.primeSum (P + 1) s - RH.DeepRH.EN (P + 1) s)‖ ≤ c * (P : ℝ) ^ (-δ) := by
  obtain ⟨C, hC, hθ⟩ := RH.PrimeErrors.theta_sharp
  set δ : ℝ := (σ0 - 1 / 2) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set K0 : ℝ := C * (4 / δ ^ 2) with hK0
  have hK0n : 0 ≤ K0 := by positivity
  refine ⟨2 * K0 + (S + 1) * K0 / δ + 2 + 1 / δ, δ, hδ, fun s hs hsS P Q hP hPQ => ?_⟩
  have hσ : 0 ≤ s.re := by linarith
  have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hP0 : (0 : ℝ) < P := by linarith
  have hPδ : 0 ≤ (P : ℝ) ^ (-δ) := Real.rpow_nonneg hP0.le _
  -- error sizes
  have hR : ∀ u : ℝ, 3 ≤ u → |Chebyshev.theta u - u| ≤ K0 * u ^ (1 / 2 + δ) := fun u hu => by
    refine (hθ u (by linarith)).trans ?_
    rw [mul_assoc, hK0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_sq_le hδ (by linarith)) hC.le
  have hbd : ∀ u : ℝ, 3 ≤ u → ‖wt s u * ((Chebyshev.theta u - u : ℝ) : ℂ)‖ ≤ K0 * u ^ (-δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖wt s u‖ * |Chebyshev.theta u - u| ≤ u ^ (-s.re) * (K0 * u ^ (1 / 2 + δ)) :=
          mul_le_mul (norm_wt_le s hu) (hR u hu) (abs_nonneg _) (Real.rpow_nonneg hu0.le _)
      _ = K0 * u ^ (-s.re + (1 / 2 + δ)) := by rw [Real.rpow_add hu0 (-s.re) (1 / 2 + δ)]; ring
      _ ≤ K0 * u ^ (-δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) hK0n
  have hint : ∀ u : ℝ, 3 ≤ u →
      ‖wtD s u * ((Chebyshev.theta u - u : ℝ) : ℂ)‖ ≤ (S + 1) * K0 * u ^ (-1 - δ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖wtD s u‖ * |Chebyshev.theta u - u| ≤ ((S + 1) * u ^ (-s.re - 1)) * (K0 * u ^ (1 / 2 + δ)) := by
          refine mul_le_mul ((norm_wtD_le' s hu).trans ?_) (hR u hu) (abs_nonneg _) (by positivity)
          gcongr
      _ = (S + 1) * K0 * u ^ (-s.re - 1 + (1 / 2 + δ)) := by
          rw [Real.rpow_add hu0 (-s.re - 1) (1 / 2 + δ)]; ring
      _ ≤ (S + 1) * K0 * u ^ (-1 - δ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_le (by linarith) (by linarith)) (by positivity)
  have hwtδ : ∀ u : ℝ, 3 ≤ u → ‖wt s u‖ ≤ u ^ (-δ) := fun u hu =>
    (norm_wt_le s hu).trans (rpow_le_of_le (by linarith) (by linarith))
  have hmono : ∀ u : ℝ, (P : ℝ) ≤ u → u ^ (-δ) ≤ (P : ℝ) ^ (-δ) := fun u hu =>
    Real.rpow_le_rpow_of_nonpos hP0 hu (by linarith)
  -- the decomposition
  have hA := prime_sum_sub_integral s hP hPQ
  have hE := EN_sub hσ (N := P + 1) (M := Q + 1) (by omega) (by omega)
  have hS' := primeSum_succ_sub s hPQ
  push_cast at hE
  have hP1 : (1 : ℝ) < P := by linarith
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (wt_intervalIntegrable s hP1 (by linarith : (P : ℝ) ≤ P + 1))
    (wt_intervalIntegrable s (by linarith) (by linarith : (P : ℝ) + 1 ≤ Q + 1))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (wt_intervalIntegrable s hP1 hPQ')
    (wt_intervalIntegrable s (by linarith) (by linarith : (Q : ℝ) ≤ Q + 1))
  rw [← hadj2] at hadj1
  have hdec : (RH.DeepRH.primeSum (Q + 1) s - RH.DeepRH.EN (Q + 1) s) -
      (RH.DeepRH.primeSum (P + 1) s - RH.DeepRH.EN (P + 1) s) =
      (wt s Q * ((Chebyshev.theta Q - Q : ℝ) : ℂ) - wt s P * ((Chebyshev.theta P - P : ℝ) : ℂ) -
        ∫ u in (P : ℝ)..Q, wtD s u * ((Chebyshev.theta u - u : ℝ) : ℂ)) +
      (∫ u in (P : ℝ)..P + 1, wt s u) - (∫ u in (Q : ℝ)..Q + 1, wt s u) +
      ∫ u in (P : ℝ) + 1..Q + 1, wt s u * (u : ℂ)⁻¹ := by
    rw [← hA]
    linear_combination hS' - hE - hadj1
  rw [hdec]
  -- the pieces
  have h1 : ‖wt s Q * ((Chebyshev.theta Q - Q : ℝ) : ℂ)‖ ≤ K0 * (P : ℝ) ^ (-δ) :=
    (hbd Q (by linarith)).trans (mul_le_mul_of_nonneg_left (hmono Q hPQ') hK0n)
  have h2 : ‖wt s P * ((Chebyshev.theta P - P : ℝ) : ℂ)‖ ≤ K0 * (P : ℝ) ^ (-δ) := hbd P hP3
  have h3 : ‖∫ u in (P : ℝ)..Q, wtD s u * ((Chebyshev.theta u - u : ℝ) : ℂ)‖ ≤
      (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) :=
    norm_integral_le_rpow (by positivity) hδ hP0 hPQ' fun u hu => hint u (by linarith [hu.1])
  have h4 : ‖∫ u in (P : ℝ)..P + 1, wt s u‖ ≤ (P : ℝ) ^ (-δ) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (P : ℝ)) (b := P + 1)
      (C := (P : ℝ) ^ (-δ)) (f := wt s) fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        exact (hwtδ u (by linarith [hu.1])).trans (hmono u hu.1.le)
    simpa using this
  have h5 : ‖∫ u in (Q : ℝ)..Q + 1, wt s u‖ ≤ (P : ℝ) ^ (-δ) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (Q : ℝ)) (b := Q + 1)
      (C := (P : ℝ) ^ (-δ)) (f := wt s) fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        exact (hwtδ u (by linarith [hu.1])).trans (hmono u (by linarith [hu.1]))
    simpa using this
  have h6 : ‖∫ u in (P : ℝ) + 1..Q + 1, wt s u * (u : ℂ)⁻¹‖ ≤ 1 * ((P : ℝ) ^ (-δ) / δ) := by
    have hb := norm_integral_le_rpow (f := fun u : ℝ => wt s u * (u : ℂ)⁻¹) (c := 1) zero_le_one hδ
      (by linarith : (0 : ℝ) < P + 1) (by linarith : (P : ℝ) + 1 ≤ Q + 1) fun u hu => by
        have hu3 : 3 ≤ u := by linarith [hu.1]
        have hu0 : (0 : ℝ) < u := by linarith
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, one_mul]
        calc ‖wt s u‖ * u⁻¹ ≤ u ^ (-s.re) * u ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one]; gcongr; exact norm_wt_le s hu3
          _ = u ^ (-s.re + -1) := (Real.rpow_add hu0 _ _).symm
          _ ≤ u ^ (-1 - δ) := rpow_le_of_le (by linarith) (by linarith)
    exact hb.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hP0 (by linarith) (by linarith)) hδ.le) zero_le_one)
  refine (norm_six _ _ _ _ _ _).trans ?_
  calc _
    _ ≤ K0 * (P : ℝ) ^ (-δ) + K0 * (P : ℝ) ^ (-δ) + (S + 1) * K0 * ((P : ℝ) ^ (-δ) / δ) +
        (P : ℝ) ^ (-δ) + (P : ℝ) ^ (-δ) + 1 * ((P : ℝ) ^ (-δ) / δ) := by gcongr
    _ = (2 * K0 + (S + 1) * K0 / δ + 2 + 1 / δ) * (P : ℝ) ^ (-δ) := by field_simp; ring

/-! ### Uniform Cauchy on compact sets, and the limit -/

lemma uniformCauchy {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {s : ℂ | 1 / 2 < s.re}) :
    UniformCauchySeqOn (fun N s => RH.DeepRH.primeSum N s - RH.DeepRH.EN N s) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · intro u _
    exact Eventually.of_forall fun _ x hx => absurd hx (Set.notMem_empty x)
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨S, hS⟩ := hK.isBounded.exists_norm_le
  have hσ0 : 1 / 2 < x0.re := hKU hx0
  obtain ⟨c, δ, hδ, hc⟩ := cauchy_bound hσ0 (le_max_right S 0)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul c
    simpa using this
  obtain ⟨P0, hP0⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have key : ∀ P Q : ℕ, max P0 3 ≤ P → P ≤ Q → ∀ s ∈ K,
      dist (RH.DeepRH.primeSum (Q + 1) s - RH.DeepRH.EN (Q + 1) s)
        (RH.DeepRH.primeSum (P + 1) s - RH.DeepRH.EN (P + 1) s) < ε := by
    intro P Q hP hPQ s hs
    rw [dist_eq_norm]
    exact (hc s (hmin hs) ((hS s hs).trans (le_max_left _ _)) P Q (le_of_max_le_right hP) hPQ).trans_lt
      (hP0 P (le_of_max_le_left hP))
  refine ⟨max P0 3 + 1, fun m hm n hn s hs => ?_⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, m = Q + 1 := ⟨m - 1, by omega⟩
  obtain ⟨P, rfl⟩ : ∃ P, n = P + 1 := ⟨n - 1, by omega⟩
  rcases le_total P Q with h | h
  · exact key P Q (by omega) h s hs
  · rw [dist_comm]; exact key Q P (by omega) h s hs

/-- **The primes against their density converge right of the line**: `Σ_{p < N} p^{−s} − ∫₁ᴺ t^{−s}(1 − 1/t)/log t dt`
converges locally uniformly on `Re s > ½`. -/
theorem primeSum_sub_EN_tendsto : ∃ D : ℂ → ℂ,
    TendstoLocallyUniformlyOn (fun N s => RH.DeepRH.primeSum N s - RH.DeepRH.EN N s) D atTop {s : ℂ | 1 / 2 < s.re} := by
  refine ⟨fun s => limUnder atTop (fun N : ℕ => RH.DeepRH.primeSum N s - RH.DeepRH.EN N s), ?_⟩
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  refine (uniformCauchy hK hKU).tendstoUniformlyOn_of_tendsto fun s hs => ?_
  have hc : CauchySeq (fun N : ℕ => RH.DeepRH.primeSum N s - RH.DeepRH.EN N s) :=
    (uniformCauchy isCompact_singleton (Set.singleton_subset_iff.2 (hKU hs))).cauchySeq (Set.mem_singleton s)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

end RH.PrimonGas
