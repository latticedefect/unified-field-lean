import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Nov13.CrossPairing
import Vendor.Whole.Nov13.LevinsonStep.LevinsonEquiv
import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Theorems.Thm_RH_ConnesVSQuad_levyW_hasSum

/-!
# Weil's positivity criterion as Formal Conjectures states it

Formal Conjectures (@dafc97c4), `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`:
`weil_positivity_criterion : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
  weilArchimedean (g ⋆ g(−·)) + Σ' p, weilNonArchimedean p (g ⋆ g(−·)) ≤ 0`, and `weil_positivity_criterion_rhs`.

Both are proved here from the tree. The tree's stationary Weil form `RH.LevinsonStep.weilS` is nonnegative on every smooth
function supported in `[0, L]`, of either parity, under RH (`RH.LevinsonEquiv.statPos_of_rh`). Shifting Formal Conjectures'
`g` into `[0, L]` changes neither `g ⋆ g(−·)` (it is the autocorrelation `A`) nor the test condition, and then:
* the pole part `2 M₊ M₋` of `weilS` is `0`, since `IsTestFunction` kills `M₊ = ∫ g e^{x/2}`;
* the prime part is Formal Conjectures' sum over primes, the prime powers reindexed by Mathlib's `Nat.Primes.prodNatEquiv`;
* the archimedean part is minus `weilArchimedean A`: the tree's `RH.CrossPairing.archS_bump` puts it in Lévy form,
  `(k(0) + ∫_L^∞ w) A(0) + ∫_0^L w (A(0) − A)` with `w(x) = 2e^{−x/2}/(1 − e^{−2x})`, Formal Conjectures' integrand is
  `w(x) (A(x) − e^{−x/2} A(0))`, and the two differ by `A(0)` times `log 4π + γ + k(0) + ∫_0^∞ w(1 − e^{−x/2})`, which is `0`
  (`weil_constant`: the integral is `Σ (1/(n + ¼) − 1/(n + ½)) = ψ(½) − ψ(¼)` by the tree's digamma series, and
  `ψ(½) = −γ − 2 log 2` is Mathlib's).
So Formal Conjectures' sum is `−weilS` of the shifted `g`, which is `≤ 0`.
-/

set_option autoImplicit false

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff

namespace RH.FormalConjectures

namespace FC.Weil

/-- Formal Conjectures' additive archimedean Weil factor. -/
noncomputable def weilArchimedean (f : ℝ → ℝ) : ℝ :=
  ((4 * π).log + eulerMascheroniConstant) * f 0 +
    ∫ x in Set.Ioi 0, (f x + f (-x) - 2 * exp (-x / 2) * f 0) * exp (x / 2) / (exp x - exp (-x))

/-- Formal Conjectures' additive non-archimedean Weil factor at `p`. -/
noncomputable def weilNonArchimedean (p : ℕ) (f : ℝ → ℝ) : ℝ :=
    log p * ∑' m : ℕ, exp (-(m + 1) * log p / 2) * (f ((m + 1) * log p) + f (-(m + 1) * log p))

/-- Formal Conjectures' test condition: both pole moments vanish. -/
def IsTestFunction (g : ℝ → ℝ) : Prop := ∫ x, g x * exp (x / 2) = 0 ∧ ∫ x, g x * exp (-x / 2) = 0

end FC.Weil

open FC.Weil RH.Thesis RH.LevinsonStep RH.ConnesVSQuad

/-! ## The constant -/

/-- `∫₀^∞ 2e^{−bx}(1 − e^{−x/2}) dx = 1/(b/2) − 1/(b/2 + ¼)`, written for `b = 2n + ½`. -/
theorem integral_levy_term (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), 2 * exp (-(2 * (n : ℝ) + 1 / 2) * x) * (1 - exp (-x / 2)))
      = 1 / ((n : ℝ) + 1 / 4) - 1 / ((n : ℝ) + 1 / 2) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hb
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1 : IntegrableOn (fun x : ℝ => exp (-b * x)) (Set.Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun x : ℝ => exp (-(b + 1 / 2) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have e : (fun x : ℝ => 2 * exp (-b * x) * (1 - exp (-x / 2)))
      = fun x => 2 * exp (-b * x) - 2 * exp (-(b + 1 / 2) * x) := by
    funext x
    rw [mul_sub, mul_one, mul_assoc, ← exp_add]
    congr 3; ring
  rw [e, integral_sub (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
    RH.Thesis.LevyEnergy.integral_exp_neg_Ioi b hb0,
    RH.Thesis.LevyEnergy.integral_exp_neg_Ioi (b + 1 / 2) (by linarith)]
  rw [hb]
  field_simp
  ring

/-- The terms `1/(n + ¼) − 1/(n + ½)` sum to `ψ(½) − ψ(¼)`, by the tree's digamma series. -/
theorem hasSum_quarter_half :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1 / 4) - 1 / ((n : ℝ) + 1 / 2))
      ((Complex.digamma (1 / 2)).re - (Complex.digamma (1 / 4)).re) := by
  have hq := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := (1 / 4 : ℂ)) (by norm_num)
  have hh := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := (1 / 2 : ℂ)) (by norm_num)
  have hd := (hh.sub hq).mapL Complex.reCLM
  have e : (fun n : ℕ => Complex.reCLM ((((n : ℂ) + 1)⁻¹ - (1 / 2 + (n : ℂ))⁻¹) - (((n : ℂ) + 1)⁻¹ - (1 / 4 + (n : ℂ))⁻¹)))
      = fun n : ℕ => 1 / ((n : ℝ) + 1 / 4) - 1 / ((n : ℝ) + 1 / 2) := by
    funext n
    have hc : (((n : ℂ) + 1)⁻¹ - (1 / 2 + (n : ℂ))⁻¹) - (((n : ℂ) + 1)⁻¹ - (1 / 4 + (n : ℂ))⁻¹)
        = ((1 / ((n : ℝ) + 1 / 4) - 1 / ((n : ℝ) + 1 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [e] at hd
  convert hd using 1
  simp [Complex.reCLM_apply]

/-- **The Weil constant**: `log 4π + γ + k(0) + ∫₀^∞ w(x)(1 − e^{−x/2}) dx = 0`. -/
theorem weil_constant :
    (4 * π).log + eulerMascheroniConstant + archKernel 0
      + ∫ x in Set.Ioi (0 : ℝ), levyW x * (1 - exp (-x / 2)) = 0 := by
  -- the integral, term by term
  set f : ℕ → ℝ → ℝ := fun n x => 2 * exp (-(2 * (n : ℝ) + 1 / 2) * x) * (1 - exp (-x / 2)) with hf
  have hnn : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → 0 ≤ f n x := by
    intro n x hx
    have : exp (-x / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    simp only [hf]; positivity
  have hint : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioi 0) := by
    intro n
    have h1 : IntegrableOn (fun x : ℝ => exp (-(2 * (n : ℝ) + 1 / 2) * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) 0
    have h2 : IntegrableOn (fun x : ℝ => exp (-(2 * (n : ℝ) + 1 / 2 + 1 / 2) * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) 0
    refine ((h1.const_mul 2).sub (h2.const_mul 2)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf, Pi.sub_apply]
    rw [mul_sub, mul_one, mul_assoc, ← exp_add]
    congr 3; ring
  have hS := hasSum_quarter_half
  have hval : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f n x = 1 / ((n : ℝ) + 1 / 4) - 1 / ((n : ℝ) + 1 / 2) :=
    fun n => integral_levy_term n
  have hsum : HasSum (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), f n x)
      ((Complex.digamma (1 / 2)).re - (Complex.digamma (1 / 4)).re) := by
    simpa only [hval] using hS
  have hinter : (∫ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n x) = ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f n x := by
    refine MeasureTheory.integral_tsum (fun n => (hint n).aestronglyMeasurable) ?_
    have heq : ∀ n : ℕ, (∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ)
        = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), f n x) := by
      intro n
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint n)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => hnn n x (le_of_lt hx)))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.enorm_eq_ofReal (hnn n x (le_of_lt hx))]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi
      fun x hx => hnn n x (le_of_lt hx)) hsum.summable]
    exact ENNReal.ofReal_ne_top
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), levyW x * (1 - exp (-x / 2)) = ∑' n : ℕ, f n x := by
    intro x hx
    rw [((levyW_hasSum hx).mul_right (1 - exp (-x / 2))).tsum_eq.symm]
  have hJ : (∫ x in Set.Ioi (0 : ℝ), levyW x * (1 - exp (-x / 2)))
      = (Complex.digamma (1 / 2)).re - (Complex.digamma (1 / 4)).re := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, hinter, hsum.tsum_eq]
  rw [hJ]
  have hk0 : archKernel 0 = (Complex.digamma (1 / 4)).re - log π := by
    unfold archKernel; simp
  have hhalf : (Complex.digamma (1 / 2)).re = -2 * log 2 - eulerMascheroniConstant := by
    have hl : (Complex.log 2).re = Real.log 2 := by rw [Complex.log_re]; norm_num
    rw [Complex.digamma_one_half]
    simp [hl]
  rw [hk0, hhalf, Real.log_mul (by norm_num) Real.pi_ne_zero,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-! ## The autocorrelation -/

/-- `A(−x) = A(x)` for every function. -/
theorem autocorr_neg' (f : ℝ → ℝ) (x : ℝ) : autocorr f (-x) = autocorr f x := by
  unfold autocorr
  have := integral_add_right_eq_self (μ := volume) (fun w => f w * f (w + -x)) x
  rw [← this]
  congr 1; funext w
  rw [show w + x + -x = w by ring]; ring

/-- Formal Conjectures' `g ⋆ g(−·)` is the autocorrelation. -/
theorem conv_neg_eq_autocorr (G : ℝ → ℝ) (x : ℝ) : (G ⋆ fun y => G (-y)) x = autocorr G x := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]
  rw [← autocorr_neg' G x]
  unfold autocorr
  congr 1

/-- The autocorrelation of a function supported in `[0, L]` vanishes beyond `L`. -/
theorem autocorr_eq_zero_of_gt {L : ℝ} {u : ℝ → ℝ} (hu : ∀ w, w < 0 ∨ L < w → u w = 0) {x : ℝ} (hx : L < x) :
    autocorr u x = 0 := by
  unfold autocorr
  have : (fun w => u w * u (w + x)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases hw : w < 0
    · rw [hu w (Or.inl hw), zero_mul]
    · rw [hu (w + x) (Or.inr (by push Not at hw; linarith)), mul_zero]
  rw [this, integral_zero]

/-! ## The prime side -/

/-- Formal Conjectures' sum over primes is `2 Σ_n Λ(n) n^{−1/2} A(log n)`, for `A` even and vanishing beyond `L`. -/
theorem primes_eq {A : ℝ → ℝ} (hA : ∀ x, A (-x) = A x) {L : ℝ} (hAL : ∀ x, L < x → A x = 0) :
    ∑' p : Nat.Primes, weilNonArchimedean p A
      = 2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * A (Real.log n) := by
  classical
  set a : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt n * A (Real.log n) with ha
  -- finite support
  set N : ℕ := ⌈exp L⌉₊ with hN
  have hsupp : ∀ n, n ∉ Finset.range (N + 1) → a n = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : L < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn1]
      calc exp L ≤ (N : ℝ) := Nat.le_ceil _
        _ < n := by exact_mod_cast (show N < n by omega)
    simp only [ha, hAL _ hlog, mul_zero]
  have hsum : Summable a := summable_of_ne_finset_zero hsupp
  have hsubP : Function.support a ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    by_contra hnp
    apply hn
    simp only [ha, (ArithmeticFunction.vonMangoldt_eq_zero_iff).mpr hnp, zero_div, zero_mul]
  have h1 : ∑' n : ℕ, a n = ∑' x : {n : ℕ // IsPrimePow n}, a x :=
    (tsum_subtype_eq_of_support_subset hsubP).symm
  set F : Nat.Primes × ℕ → ℝ := fun y => a (Nat.Primes.prodNatEquiv y) with hF
  have h2 : ∑' x : {n : ℕ // IsPrimePow n}, a x = ∑' y, F y :=
    (Nat.Primes.prodNatEquiv.tsum_eq (fun x : {n : ℕ // IsPrimePow n} => a x)).symm
  have hFs : Summable F :=
    (Nat.Primes.prodNatEquiv.summable_iff (f := fun x : {n : ℕ // IsPrimePow n} => a x)).mpr
      (hsum.subtype _)
  have h3 : ∑' y, F y = ∑' p : Nat.Primes, ∑' m : ℕ, F (p, m) :=
    hFs.tsum_prod' (fun p => hFs.prod_factor p)
  have hterm : ∀ (p : Nat.Primes) (m : ℕ), F (p, m)
      = log p * (exp (-(m + 1) * log p / 2) * A ((m + 1) * log p)) := by
    intro p m
    have hp := p.prop
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    simp only [hF, ha, Nat.Primes.coe_prodNatEquiv_apply]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero m), ArithmeticFunction.vonMangoldt_apply_prime hp]
    push_cast
    rw [Real.log_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      Real.rpow_def_of_pos hp0]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    push_cast
    ring_nf
  have hFP : ∀ p : Nat.Primes, weilNonArchimedean p A = 2 * ∑' m : ℕ, F (p, m) := by
    intro p
    unfold weilNonArchimedean
    simp_rw [hterm p]
    rw [tsum_mul_left]
    have e : ∀ m : ℕ, exp (-(m + 1) * log p / 2) * (A ((m + 1) * log p) + A (-(m + 1) * log p))
        = 2 * (exp (-(m + 1) * log p / 2) * A ((m + 1) * log p)) := by
      intro m
      rw [show -(m + 1 : ℝ) * log p = -((m + 1) * log p) by ring, hA]
      ring
    simp_rw [e]
    rw [tsum_mul_left]
    ring
  simp_rw [hFP]
  rw [tsum_mul_left, ← h3, ← h2, ← h1]

/-! ## The archimedean side -/

/-- For `x > 0`, Formal Conjectures' kernel is half the Lévy weight. -/
theorem fc_kernel {x : ℝ} (hx : 0 < x) : exp (x / 2) / (exp x - exp (-x)) = levyW x / 2 := by
  unfold levyW
  have h1 : 0 < exp x - exp (-x) := by
    have : exp (-x) < exp x := exp_lt_exp.mpr (by linarith)
    linarith
  have h2 : 0 < 1 - exp (-2 * x) := by
    have : exp (-2 * x) < 1 := exp_lt_one_iff.mpr (by linarith)
    linarith
  have e1 : exp (x / 2) * (1 - exp (-2 * x)) = exp (-x / 2) * (exp x - exp (-x)) := by
    rw [mul_sub, mul_sub, mul_one, ← exp_add, ← exp_add, ← exp_add]
    congr 1 <;> congr 1 <;> ring
  rw [show 2 * exp (-x / 2) / (1 - exp (-2 * x)) / 2 = exp (-x / 2) / (1 - exp (-2 * x)) by ring,
    div_eq_div_iff h1.ne' h2.ne']
  exact e1

/-- **Formal Conjectures' archimedean factor of an autocorrelation is minus the tree's archimedean term**, for `u` smooth and
supported in `[0, L]`. -/
theorem weilArchimedean_eq {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ} (hu : IsBump 0 L u) :
    weilArchimedean (autocorr u) = -RH.CrossPairing.archS u := by
  obtain ⟨hA, hint⟩ := RH.CrossPairing.archS_bump hL hu
  simp only [sub_zero] at hA hint
  set A := autocorr u with hAdef
  have hsupp : ∀ w, w < 0 ∨ L < w → u w = 0 := hu.support
  have hAz : ∀ x, L < x → A x = 0 := fun x hx => autocorr_eq_zero_of_gt hsupp hx
  have hAe : ∀ x, A (-x) = A x := autocorr_neg' u
  rw [hA]
  unfold weilArchimedean archPair
  set A0 := A 0
  -- the integrand of Formal Conjectures' factor on `x > 0`
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      (A x + A (-x) - 2 * exp (-x / 2) * A0) * exp (x / 2) / (exp x - exp (-x))
        = levyW x * (A x - exp (-x / 2) * A0) := by
    intro x hx
    rw [mul_div_assoc, fc_kernel hx, hAe]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  -- integrability of the pieces
  have hW_Ioi : IntegrableOn levyW (Set.Ioi L) := integrableOn_levyW_Ioi hL
  have hmeasW : Measurable levyW := measurable_levyW
  have hbound1 : ∀ x ∈ Set.Ioi (0 : ℝ), |levyW x * (1 - exp (-x / 2))| ≤ 2 := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have hW0 := levyW_nonneg hx'
    have he : exp (-x / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have he0 : 0 < exp (-x / 2) := exp_pos _
    rw [abs_of_nonneg (mul_nonneg hW0 (by linarith))]
    unfold levyW
    have hd : 0 < 1 - exp (-2 * x) := by
      have : exp (-2 * x) < 1 := exp_lt_one_iff.mpr (by linarith)
      linarith
    have hsq : exp (-2 * x) = exp (-x / 2) ^ 4 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, hsq]
    set t := exp (-x / 2)
    have ht1 : t ≤ 1 := he
    have ht0 : 0 ≤ t := he0.le
    have h1t : 0 ≤ 1 - t := by linarith
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ (n := 2) ht0 ht1
    have hq : 0 ≤ t ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
    nlinarith [h1t, hq]
  have hJ_Ioi0 : IntegrableOn (fun x => levyW x * (1 - exp (-x / 2))) (Set.Ioi 0) := by
    -- dominated by `levyW` beyond `1` and by `2` on `(0, 1]`
    have hA1 : IntegrableOn (fun x => levyW x * (1 - exp (-x / 2))) (Set.Ioc 0 1) := by
      refine Measure.integrableOn_of_bounded (M := 2) (by simp [Real.volume_Ioc]) ?_ ?_
      · exact (hmeasW.mul (by fun_prop : Measurable fun x : ℝ => 1 - exp (-x / 2))).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
        rw [Real.norm_eq_abs]; exact hbound1 x hx.1
    have hA2 : IntegrableOn (fun x => levyW x * (1 - exp (-x / 2))) (Set.Ioi 1) := by
      refine (integrableOn_levyW_Ioi one_pos).mono' ?_ ?_
      · exact (hmeasW.mul (by fun_prop : Measurable fun x : ℝ => 1 - exp (-x / 2))).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
        have hx' : (0 : ℝ) < x := lt_trans one_pos hx
        have he : exp (-x / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (levyW_nonneg hx') (by linarith))]
        have := levyW_nonneg hx'
        nlinarith [exp_pos (-x / 2)]
    have := hA1.union hA2
    rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this
  have hdiff : IntegrableOn (fun x => levyW x * (A0 - A x)) (Set.Ioc 0 L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le] at hint
    refine (hint.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  have hWe : IntegrableOn (fun x => levyW x * exp (-x / 2)) (Set.Ioi L) := by
    refine hW_Ioi.mono' ?_ ?_
    · exact (hmeasW.mul (by fun_prop : Measurable fun x : ℝ => exp (-x / 2))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx' : (0 : ℝ) < x := lt_trans hL hx
      have he : exp (-x / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (levyW_nonneg hx') (exp_pos _).le)]
      have := levyW_nonneg hx'
      nlinarith [exp_pos (-x / 2)]
  -- split Formal Conjectures' integral at `L`
  have hI1 : IntegrableOn (fun x => levyW x * (A x - exp (-x / 2) * A0)) (Set.Ioc 0 L) := by
    refine ((hJ_Ioi0.mono_set Set.Ioc_subset_Ioi_self).const_mul A0).sub hdiff |>.congr ?_
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have hI2 : IntegrableOn (fun x => levyW x * (A x - exp (-x / 2) * A0)) (Set.Ioi L) := by
    refine (hWe.const_mul (-A0)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [hAz x hx]; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hL.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2]
  have hpiece2 : (∫ x in Set.Ioi L, levyW x * (A x - exp (-x / 2) * A0))
      = -A0 * ∫ x in Set.Ioi L, levyW x * exp (-x / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [hAz x hx]; ring
  have hpiece1 : (∫ x in Set.Ioc 0 L, levyW x * (A x - exp (-x / 2) * A0))
      = A0 * (∫ x in Set.Ioc 0 L, levyW x * (1 - exp (-x / 2))) - ∫ x in Set.Ioc 0 L, levyW x * (A0 - A x) := by
    rw [← integral_const_mul, ← integral_sub ((hJ_Ioi0.mono_set Set.Ioc_subset_Ioi_self).const_mul A0) hdiff]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    ring
  rw [hpiece1, hpiece2]
  -- the archimedean pairing, in set integrals
  have hpair : (∫ y in (0 : ℝ)..L, levyW y * (2 * A0 - 2 * A y)) = 2 * ∫ x in Set.Ioc 0 L, levyW x * (A0 - A x) := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    ring
  rw [hpair]
  -- the whole constant
  have hJsplit : (∫ x in Set.Ioi (0 : ℝ), levyW x * (1 - exp (-x / 2)))
      = (∫ x in Set.Ioc 0 L, levyW x * (1 - exp (-x / 2))) + ((∫ x in Set.Ioi L, levyW x)
        - ∫ x in Set.Ioi L, levyW x * exp (-x / 2)) := by
    rw [← integral_sub hW_Ioi hWe, ← Set.Ioc_union_Ioi_eq_Ioi hL.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hJ_Ioi0.mono_set Set.Ioc_subset_Ioi_self) (hJ_Ioi0.mono_set (Set.Ioi_subset_Ioi hL.le))]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  have hc := weil_constant
  rw [hJsplit] at hc
  linear_combination A0 * hc

/-! ## The criterion -/

/-- **Formal Conjectures' `weil_positivity_criterion_rhs`**, in their words. -/
theorem weil_positivity_criterion_rhs {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g) (h : IsTestFunction g) :
    weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
  set G : ℝ → ℝ := ⇑g with hG
  -- a bound on the support
  obtain ⟨R₀, hR₀⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hGz : ∀ w, R < |w| → G w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have : R₀ ≤ R := le_max_left _ _
    linarith
  -- shift into `[0, 2R]`
  set L : ℝ := 2 * R with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  set u : ℝ → ℝ := shift R G with hu
  have hbump : IsBump 0 L u := by
    refine ⟨hg.comp (contDiff_id.sub contDiff_const), fun w hw => ?_⟩
    simp only [hu, shift]
    apply hGz
    rcases hw with hw | hw
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  -- Formal Conjectures' convolution square is the autocorrelation of `u`
  have hconv : (g ⋆ fun x ↦ g (-x)) = autocorr u := by
    funext x
    rw [conv_neg_eq_autocorr G x, hu, autocorr_shift]
  rw [hconv]
  -- the two sides
  have hAe : ∀ x, autocorr u (-x) = autocorr u x := autocorr_neg' u
  have hAz : ∀ x, L < x → autocorr u x = 0 := fun x hx => autocorr_eq_zero_of_gt hbump.support hx
  rw [weilArchimedean_eq hL hbump, primes_eq hAe hAz]
  -- the pole moment `M₊(u)` vanishes
  have hpole : poleP u = 0 := by
    unfold poleP
    have e : (fun w => u w * exp (w / 2)) = fun w => exp (R / 2) * (G (w - R) * exp ((w - R) / 2)) := by
      funext w
      simp only [hu, shift]
      rw [show (w - R) / 2 = w / 2 + -(R / 2) by ring, exp_add, exp_neg]
      field_simp
    rw [e, integral_const_mul, integral_sub_right_eq_self (fun w => G w * exp (w / 2)) R, h.1, mul_zero]
  -- stationary positivity
  have hpos := RH.LevinsonEquiv.statPos_of_rh RH.riemann_hypothesis hL u hbump
  have hW := RH.CrossPairing.weilS_eq u
  rw [hpole, zero_mul, mul_zero, zero_add] at hW
  unfold combS at hW
  linarith

/-- **Formal Conjectures' `weil_positivity_criterion`**, in their words. Both sides hold. -/
theorem weil_positivity_criterion :
    _root_.RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  iff_of_true RH.riemann_hypothesis fun _ hg h => weil_positivity_criterion_rhs hg h

end RH.FormalConjectures

#print axioms RH.FormalConjectures.weil_constant
#print axioms RH.FormalConjectures.primes_eq
#print axioms RH.FormalConjectures.weilArchimedean_eq
#print axioms RH.FormalConjectures.weil_positivity_criterion_rhs
#print axioms RH.FormalConjectures.weil_positivity_criterion
