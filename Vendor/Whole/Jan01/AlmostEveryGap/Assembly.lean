import Vendor.Whole.Jan01.AlmostEveryGap.Defs
import Vendor.Whole.Jan01.AlmostEveryGap.Fringes
import Vendor.Whole.Jan01.AlmostEveryGap.BrightFringes
import Vendor.Whole.Jan01.AlmostEveryGap.SingularSeries
import Vendor.Whole.Jan01.AlmostEveryGap.MajorArcs
import Vendor.Whole.Dec26.PrimesInAP.LeastPrime

/-!
# Prime pairs at almost every gap, part A5: the assembly

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference", "fucking think", "Go ahead".

The `h`-th harmonic of the primes' intensity `|S|²` is the pair count at gap `h` (`harmonic_eq`). Split the circle into the bright
fringes and the faint background: `pairCount x h = B(h) + F(h)` (`Assembly.pair_split`).

* **The faint background** spreads over all gaps: by Bessel (`bessel`) on `1_faint |S|²`, `Σ_h |F(h)|² ≤ ∫ 1_faint |S|⁴
  ≤ (sup_faint |S|)² ∫ |S|² ≤ (C x^{7/8} log⁴ x)² · x log² x` (`faint_background`, `energy_eq`): `Assembly.faint_sum`.
* **The bright fringes** carry `𝔖_Q(h)(x − h)`, `𝔖_Q(h) = Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)²`, in mean square (`bright_integral`, A4).
* **The fringes past `Q = ⌊x^{1/4}⌋`** carry `Σ_h (x − h)² (𝔖 − 𝔖_Q)² ≤ x² · C x log⁸ x / Q` (`singSeries_tail`): `Assembly.tail_sum`.

Together (`|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)`):

* **`almost_every_gap`**: `Σ_{h ≤ x} (pairCount x h − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x`.
* **`few_exceptional_gaps`**: at most `C x^{3/4} log¹⁶ x / ε²` gaps `h ≤ x` have `|pairCount x h − 𝔖(h)(x − h)| > εx` (Chebyshev).
* **`prime_pairs_almost_every_gap`**: all but `C x^{3/4} log¹⁶ x` of the even `h ≤ x/2` have primes `p`, `p + h ≤ x`. At even `h`,
  `𝔖(h) ≥ 2C₂ > 1` (`singSeries_even`, `half_lt_twinConst`), so off the exceptional set at `ε = 1/4` the pair count is at least `x/4`;
  with no prime pair at gap `h`, every term has `n` or `n + h` a prime power `p^k`, `k ≥ 2`, and these weigh `≤ 2 √x log x`
  (`RH.PrimesInAP.sumW_not_prime_le`, Mathlib's `Chebyshev.psi_sub_theta_le`), so the pair count is `≤ 4 √x log² x < x/4` once
  `x ≥ 2⁴¹` (`Real.log_le_rpow_div`).

What this does not give: a named gap. The faint part carries energy `x log x` in all, more than the signal `x` at one gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap

open Complex

namespace Assembly

open scoped ArithmeticFunction.vonMangoldt

/-! ### The bright and the faint parts of a pair count -/

open Classical in
/-- The bright fringes' part of the `h`-th harmonic: `B(h) = ∫₀¹ 1_bright |S|² e(−hα)`. -/
def brightPart (x h : ℕ) : ℂ :=
  ∫ α in (0:ℝ)..1, (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) * ee (-(h * α))

open Classical in
/-- The faint background's part of the `h`-th harmonic: `F(h) = ∫₀¹ 1_faint |S|² e(−hα)`. -/
def faintPart (x h : ℕ) : ℂ :=
  ∫ α in (0:ℝ)..1, (if IsBright x α then 0 else ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ)) * ee (-(h * α))

/-- The clocks read: `𝔖_Q(h) = Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)²`, `Q = arcQ x`. -/
def partialSeries (x h : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 (arcQ x), fringeTerm q h

/-- **The bright fringes are measurable**: a countable union of closed arcs. -/
theorem measurableSet_bright (x : ℕ) : MeasurableSet {α : ℝ | IsBright x α} := by
  have e : {α : ℝ | IsBright x α} = ⋃ q : ℕ, ⋃ a : ℤ,
      {α : ℝ | 1 ≤ q ∧ q ≤ arcQ x ∧ |α - a / q| ≤ (arcQ x : ℝ) / (q * x)} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, IsBright]
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hq : 1 ≤ q ∧ q ≤ arcQ x
  · have e' : {α : ℝ | 1 ≤ q ∧ q ≤ arcQ x ∧ |α - a / q| ≤ (arcQ x : ℝ) / (q * x)} =
        {α : ℝ | |α - a / q| ≤ (arcQ x : ℝ) / (q * x)} := by
      ext α
      simp only [Set.mem_ofPred_eq, hq.1, hq.2, true_and]
    rw [e']
    exact measurableSet_le (by fun_prop) measurable_const
  · have e' : {α : ℝ | 1 ≤ q ∧ q ≤ arcQ x ∧ |α - a / q| ≤ (arcQ x : ℝ) / (q * x)} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hq ⟨h.1, h.2.1⟩
    rw [e']
    exact MeasurableSet.empty

open Classical in
theorem ii_bright {E : Type*} [NormedAddCommGroup E] (x : ℕ) {φ : ℝ → E} (hφ : Continuous φ) :
    IntervalIntegrable (fun α => if IsBright x α then φ α else 0) MeasureTheory.volume 0 1 := by
  have e : (fun α => if IsBright x α then φ α else 0) = Set.indicator {α | IsBright x α} φ := by
    funext α
    by_cases hb : IsBright x α <;> simp [Set.indicator, hb]
  rw [e, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.1 (hφ.intervalIntegrable 0 1)).indicator (measurableSet_bright x)

open Classical in
theorem ii_faint {E : Type*} [NormedAddCommGroup E] (x : ℕ) {φ : ℝ → E} (hφ : Continuous φ) :
    IntervalIntegrable (fun α => if IsBright x α then 0 else φ α) MeasureTheory.volume 0 1 := by
  have e : (fun α => if IsBright x α then 0 else φ α) =
      fun α => φ α - (if IsBright x α then φ α else 0) := by
    funext α
    by_cases hb : IsBright x α <;> simp [hb]
  rw [e]
  exact (hφ.intervalIntegrable 0 1).sub (ii_bright x hφ)

theorem continuous_primeWave (x : ℕ) : Continuous (primeWave x) := by
  unfold primeWave
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (Fringes.continuous_ee_mul _)

theorem continuous_ee_neg (c : ℝ) : Continuous fun α : ℝ => ee (-(c * α)) := by
  unfold ee
  fun_prop

theorem continuous_intensity (x : ℕ) : Continuous fun α => ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_primeWave x)).pow 2)

open Classical in
/-- **The pair count is the bright part plus the faint part.** -/
theorem pair_split (x h : ℕ) : (pairCount x h : ℂ) = brightPart x h + faintPart x h := by
  have hg := continuous_intensity x
  have he : ContinuousOn (fun α : ℝ => ee (-((h : ℝ) * α))) (Set.uIcc (0:ℝ) 1) :=
    (continuous_ee_neg (h : ℝ)).continuousOn
  have hsum := intervalIntegral.integral_add ((ii_bright x hg).mul_continuousOn he)
    ((ii_faint x hg).mul_continuousOn he)
  rw [brightPart, faintPart, ← hsum, ← Fringes.harmonic_eq_nat x h]
  refine intervalIntegral.integral_congr fun α _ => ?_
  by_cases hb : IsBright x α <;> simp [hb]

/-! ### The faint background, spread over the gaps -/

/-- `Σ_{n ≤ x} Λ(n)² ≤ x log² x`. -/
theorem sum_vonMangoldt_sq_le (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, Λ n ^ 2 ≤ x * Real.log x ^ 2 := by
  have h : ∀ n ∈ Finset.Icc 1 x, Λ n ^ 2 ≤ Λ n * Real.log x := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.2 hn.1) (by exact_mod_cast hn.2))
  calc ∑ n ∈ Finset.Icc 1 x, Λ n ^ 2 ≤ ∑ n ∈ Finset.Icc 1 x, Λ n * Real.log x := Finset.sum_le_sum h
    _ = (∑ n ∈ Finset.Icc 1 x, Λ n) * Real.log x := by rw [Finset.sum_mul]
    _ ≤ (x * Real.log x) * Real.log x :=
        mul_le_mul_of_nonneg_right (BrightFringes.sum_vonMangoldt_le le_rfl)
          (Real.log_nonneg (by exact_mod_cast hx))
    _ = x * Real.log x ^ 2 := by ring

/-- `(x^{7/8})² · x = x^{11/4}`. -/
theorem rpow_faint {x : ℝ} (hx : 0 < x) : (x ^ (7 / 8 : ℝ)) ^ 2 * x = x ^ (11 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add_one hx.ne']
  norm_num

open Classical in
/-- **The faint background spreads over all gaps**: `Σ_{h ≤ x} |F(h)|² ≤ C x^{11/4} log¹⁶ x` (Bessel, `faint_background`,
`energy_eq`). -/
theorem faint_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 16 ≤ x →
    ∑ h ∈ Finset.Icc 1 x, ‖faintPart x h‖ ^ 2 ≤ C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨M, hM0, hM⟩ := faint_background
  refine ⟨M ^ 2, by positivity, fun x hx => ?_⟩
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL2 : 2 ≤ Real.log x := BrightFringes.log_ge_two hxr
  let f : ℝ → ℂ := fun α => if IsBright x α then 0 else ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ)
  have hg := continuous_intensity x
  have hmeas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    have e : f = Set.indicator {α | IsBright x α}ᶜ (fun α => ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ)) := by
      funext α
      by_cases hb : IsBright x α <;> simp [f, Set.indicator, hb]
    rw [e]
    exact hg.aestronglyMeasurable.indicator (measurableSet_bright x).compl
  have hSle : ∀ α, ‖primeWave x α‖ ≤ ∑ n ∈ Finset.Icc 1 x, Λ n := by
    intro α
    unfold primeWave
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    rw [norm_mul, BrightFringes.norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hfK : ∀ α, ‖f α‖ ≤ (∑ n ∈ Finset.Icc 1 x, Λ n) ^ 2 := by
    intro α
    by_cases hb : IsBright x α
    · simp only [f, hb, if_true, norm_zero]
      positivity
    · simp only [f, hb, if_false]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hSle α) 2
  have hLp : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound hmeas _ (Filter.Eventually.of_forall hfK)
  have hB := bessel f hLp ((Finset.Icc 1 x).image (fun n : ℕ => (n : ℤ)))
  rw [Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)] at hB
  simp only [Int.cast_natCast] at hB
  -- the energy off the fringes
  set M' := M * (x : ℝ) ^ (7 / 8 : ℝ) * Real.log x ^ 4 with hM'
  have hpt : ∀ α, ‖f α‖ ^ 2 ≤ M' ^ 2 * ‖primeWave x α‖ ^ 2 := by
    intro α
    by_cases hb : IsBright x α
    · have h0 : ‖f α‖ ^ 2 = 0 := by simp [f, hb]
      rw [h0]
      positivity
    · simp only [f, hb, if_false]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2 : ‖primeWave x α‖ ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM x α hx hb) 2
      calc (‖primeWave x α‖ ^ 2) ^ 2 = ‖primeWave x α‖ ^ 2 * ‖primeWave x α‖ ^ 2 := by ring
        _ ≤ M' ^ 2 * ‖primeWave x α‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hint1 : IntervalIntegrable (fun α => ‖f α‖ ^ 2) MeasureTheory.volume 0 1 := by
    have e : (fun α => ‖f α‖ ^ 2) =
        fun α => if IsBright x α then 0 else ‖((‖primeWave x α‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      funext α
      by_cases hb : IsBright x α <;> simp [f, hb]
    rw [e]
    exact ii_faint x ((continuous_norm.comp hg).pow 2)
  have hint2 : IntervalIntegrable (fun α => M' ^ 2 * ‖primeWave x α‖ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_norm.comp (continuous_primeWave x)).pow 2)).intervalIntegrable 0 1
  have hE : ∫ α in (0:ℝ)..1, ‖f α‖ ^ 2 ≤ M' ^ 2 * ∑ n ∈ Finset.Icc 1 x, Λ n ^ 2 := by
    calc ∫ α in (0:ℝ)..1, ‖f α‖ ^ 2 ≤ ∫ α in (0:ℝ)..1, M' ^ 2 * ‖primeWave x α‖ ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun α _ => hpt α
      _ = M' ^ 2 * ∑ n ∈ Finset.Icc 1 x, Λ n ^ 2 := by
          rw [intervalIntegral.integral_const_mul, energy_eq]
  have hΛ := sum_vonMangoldt_sq_le x (by omega)
  have hpow : Real.log x ^ 10 ≤ Real.log x ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hX0 : 0 ≤ (x : ℝ) ^ (11 / 4 : ℝ) := by positivity
  calc ∑ h ∈ Finset.Icc 1 x, ‖faintPart x h‖ ^ 2
      = ∑ h ∈ Finset.Icc 1 x, ‖∫ α in (0:ℝ)..1, f α * ee (-((h : ℝ) * α))‖ ^ 2 := rfl
    _ ≤ ∫ α in (0:ℝ)..1, ‖f α‖ ^ 2 := hB
    _ ≤ M' ^ 2 * ∑ n ∈ Finset.Icc 1 x, Λ n ^ 2 := hE
    _ ≤ M' ^ 2 * (x * Real.log x ^ 2) := mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ = M ^ 2 * (((x : ℝ) ^ (7 / 8 : ℝ)) ^ 2 * x) * Real.log x ^ 10 := by rw [hM']; ring
    _ = M ^ 2 * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 10 := by rw [rpow_faint hx0]
    _ ≤ M ^ 2 * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### The fringes past `Q` -/

/-- `Q = arcQ x` has `1 ≤ Q`, `x^{1/4} ≤ 2Q` and `Q ≤ x` for `x ≥ 16`. -/
theorem arcQ_facts {x : ℕ} (hx : 16 ≤ x) :
    1 ≤ arcQ x ∧ (x : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * arcQ x ∧ (arcQ x : ℝ) ≤ x := by
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set y := (x : ℝ) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have hy4 : y ^ 4 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy2 : 2 ≤ y := by
    by_contra h
    have h' := pow_lt_pow_left₀ (not_le.1 h) hy0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hy4] at h'
    norm_num at h'
    linarith
  have hfl : (arcQ x : ℝ) ≤ y := Nat.floor_le hy0
  have hlt : y < (arcQ x : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨Nat.le_floor (by norm_num; linarith), by linarith, ?_⟩
  have h3 : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ (by linarith)
  have : y ≤ y ^ 4 := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y ^ 3 := mul_le_mul_of_nonneg_left h3 hy0
      _ = y ^ 4 := by ring
  linarith

/-- **The fringes past `Q` carry little, in mean square**: `Σ_{h ≤ x} ((𝔖 − 𝔖_Q)(x − h))² ≤ C x^{11/4} log¹⁶ x`
(`singSeries_tail`, `Q ≥ x^{1/4}/2`). -/
theorem tail_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 16 ≤ x →
    ∑ h ∈ Finset.Icc 1 x, ((singSeries h - partialSeries x h) * ((x : ℝ) - h)) ^ 2 ≤
      C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨C, hC, hT⟩ := singSeries_tail
  refine ⟨512 * C, by positivity, fun x hx => ?_⟩
  obtain ⟨hQ1, hyQ, hQx⟩ := arcQ_facts hx
  set Q := arcQ x with hQ
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hL2 : 2 ≤ Real.log x := BrightFringes.log_ge_two hxr
  -- pointwise `(x − h)² ≤ x²`
  have hsq : ∀ h ∈ Finset.Icc 1 x, ((singSeries h - partialSeries x h) * ((x : ℝ) - h)) ^ 2 ≤
      (x : ℝ) ^ 2 * (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2 := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have h0 : (0 : ℝ) ≤ (x : ℝ) - h := by
      have : (h : ℝ) ≤ x := by exact_mod_cast hh.2
      linarith
    have h1 : (x : ℝ) - h ≤ x := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith
    rw [mul_pow, mul_comm, partialSeries]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
  -- `log (x + Q + 2) ≤ 2 log x`
  have hlogQ : Real.log ((x : ℝ) + Q + 2) ≤ 2 * Real.log x := by
    calc Real.log ((x : ℝ) + Q + 2) ≤ Real.log ((x : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlogQ0 : 0 ≤ Real.log ((x : ℝ) + Q + 2) := Real.log_nonneg (by linarith)
  have hlog8 : Real.log ((x : ℝ) + Q + 2) ^ 8 ≤ 256 * Real.log x ^ 8 := by
    calc Real.log ((x : ℝ) + Q + 2) ^ 8 ≤ (2 * Real.log x) ^ 8 := pow_le_pow_left₀ hlogQ0 hlogQ 8
      _ = 256 * Real.log x ^ 8 := by ring
  -- `x³/Q ≤ 2 x^{11/4}`
  have key : (x : ℝ) ^ 3 / Q ≤ 2 * (x : ℝ) ^ (11 / 4 : ℝ) := by
    rw [div_le_iff₀ hQ0]
    set y := (x : ℝ) ^ (1 / 4 : ℝ) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
    have h11 : (x : ℝ) ^ (11 / 4 : ℝ) = y ^ 11 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have h12 : (x : ℝ) ^ 3 = y ^ 11 * y := by
      have hy4 : y ^ 4 = x := by
        rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      rw [← hy4]
      ring
    rw [h11, h12]
    calc y ^ 11 * y ≤ y ^ 11 * (2 * Q) := mul_le_mul_of_nonneg_left hyQ (by positivity)
      _ = 2 * y ^ 11 * Q := by ring
  have hpow : Real.log x ^ 8 ≤ Real.log x ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc ∑ h ∈ Finset.Icc 1 x, ((singSeries h - partialSeries x h) * ((x : ℝ) - h)) ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 x, (x : ℝ) ^ 2 * (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2 :=
        Finset.sum_le_sum hsq
    _ = (x : ℝ) ^ 2 * ∑ h ∈ Finset.Icc 1 x, (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (x : ℝ) ^ 2 * (C * x * Real.log (x + Q + 2) ^ 8 / Q) :=
        mul_le_mul_of_nonneg_left (hT x Q hQ1) (by positivity)
    _ = C * Real.log (x + Q + 2) ^ 8 * ((x : ℝ) ^ 3 / Q) := by ring
    _ ≤ C * (256 * Real.log x ^ 8) * (2 * (x : ℝ) ^ (11 / 4 : ℝ)) := by
        gcongr
    _ = 512 * C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 8 := by ring
    _ ≤ 512 * C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### Each gap: three pieces -/

theorem norm_add3_sq_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- **At each gap**: `(pairCount − 𝔖(x − h))² ≤ 3(|B − 𝔖_Q(x − h)|² + |F|² + ((𝔖 − 𝔖_Q)(x − h))²)`. -/
theorem pointwise (x h : ℕ) :
    (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 ≤
      3 * (‖brightPart x h - ((partialSeries x h * ((x : ℝ) - h) : ℝ) : ℂ)‖ ^ 2 + ‖faintPart x h‖ ^ 2 +
        ((singSeries h - partialSeries x h) * ((x : ℝ) - h)) ^ 2) := by
  have hsplit := pair_split x h
  have e : (((pairCount x h - singSeries h * ((x : ℝ) - h)) : ℝ) : ℂ) =
      (brightPart x h - ((partialSeries x h * ((x : ℝ) - h) : ℝ) : ℂ)) + faintPart x h +
        (((partialSeries x h - singSeries h) * ((x : ℝ) - h) : ℝ) : ℂ) := by
    push_cast
    rw [hsplit]
    ring
  have hn : (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 =
      ‖(((pairCount x h - singSeries h * ((x : ℝ) - h)) : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc : ‖(((partialSeries x h - singSeries h) * ((x : ℝ) - h) : ℝ) : ℂ)‖ ^ 2 =
      ((singSeries h - partialSeries x h) * ((x : ℝ) - h)) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hn, e, ← hc]
  exact norm_add3_sq_le _ _ _

/-! ### Prime pairs: the prime powers `p^k`, `k ≥ 2` -/

/-- With no prime pair `p`, `p + h ≤ x`, every term of the pair count has `n` or `n + h` a prime power `p^k`, `k ≥ 2`:
`pairCount x h ≤ 2 log x · Σ_{n ≤ x, n not prime} Λ(n)`. -/
theorem pairCount_le_of_no_pair (x h : ℕ) (hx : 1 ≤ x)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p + h).Prime ∧ p + h ≤ x) :
    pairCount x h ≤ 2 * Real.log x * ∑ n ∈ Finset.Icc 1 x, (fun n => if n.Prime then 0 else Λ n) n := by
  set w : ℕ → ℝ := fun n => if n.Prime then 0 else Λ n with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw]
    split_ifs
    exacts [le_rfl, ArithmeticFunction.vonMangoldt_nonneg]
  have hL : ∀ m, 1 ≤ m → m ≤ x → Λ m ≤ Real.log x := fun m h1 h2 =>
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.2 h1) (by exact_mod_cast h2))
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hpt : ∀ n ∈ Finset.Icc 1 (x - h),
      Λ n * Λ (n + h) ≤ Real.log x * w n + Real.log x * w (n + h) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnh : n + h ≤ x := by omega
    have hΛn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛnh : 0 ≤ Λ (n + h) := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : n.Prime
    · have hq : ¬ (n + h).Prime := fun hq => hno ⟨n, hp, hq, hnh⟩
      have e : w (n + h) = Λ (n + h) := by simp [hw, hq]
      rw [e]
      have h1 := mul_le_mul_of_nonneg_right (hL n hn.1 (by omega)) hΛnh
      have h2 := mul_nonneg hlog0 (hw0 n)
      linarith
    · have e : w n = Λ n := by simp [hw, hp]
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left (hL (n + h) (by omega) hnh) hΛn
      have h2 := mul_nonneg hlog0 (hw0 (n + h))
      linarith
  have hs1 : ∑ n ∈ Finset.Icc 1 (x - h), w n ≤ ∑ n ∈ Finset.Icc 1 x, w n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.sub_le x h)) fun n _ _ => hw0 n
  have hs2 : ∑ n ∈ Finset.Icc 1 (x - h), w (n + h) ≤ ∑ n ∈ Finset.Icc 1 x, w n := by
    rw [← Finset.sum_image (f := w) (g := fun n => n + h) (fun a _ b _ hab => by simpa using hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hw0 n
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨n, hn, rfl⟩ := hm
    rw [Finset.mem_Icc] at hn ⊢
    omega
  calc pairCount x h = ∑ n ∈ Finset.Icc 1 (x - h), Λ n * Λ (n + h) := rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 (x - h), (Real.log x * w n + Real.log x * w (n + h)) := Finset.sum_le_sum hpt
    _ = Real.log x * (∑ n ∈ Finset.Icc 1 (x - h), w n + ∑ n ∈ Finset.Icc 1 (x - h), w (n + h)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ ≤ Real.log x * (∑ n ∈ Finset.Icc 1 x, w n + ∑ n ∈ Finset.Icc 1 x, w n) :=
        mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hlog0
    _ = 2 * Real.log x * ∑ n ∈ Finset.Icc 1 x, w n := by ring

/-- `16 log² x < √x` for `x ≥ 2⁴¹` (`log x ≤ 8 x^{1/8}`). -/
theorem sixteen_log_sq_lt {x : ℝ} (hx : 2 ^ 41 ≤ x) : 16 * Real.log x ^ 2 < Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set t := x ^ (1 / 8 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have ht8 : t ^ 8 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hsq : Real.sqrt x = t ^ 4 := by
    rw [← ht8, show t ^ 8 = (t ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.log x ≤ 8 * t := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← ht] at h
    have e : t / (1 / 8) = 8 * t := by ring
    linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have ht32 : 32 < t := by
    by_contra h
    have h' : t ^ 8 ≤ 32 ^ 8 := pow_le_pow_left₀ ht0.le (not_lt.1 h) 8
    rw [ht8] at h'
    norm_num at h'
    linarith
  rw [hsq]
  have h1 : Real.log x ^ 2 ≤ (8 * t) ^ 2 := pow_le_pow_left₀ hl0 hlog 2
  have h2 : 1024 < t ^ 2 := by nlinarith
  have h3 : 1024 * t ^ 2 < t ^ 2 * t ^ 2 := mul_lt_mul_of_pos_right h2 (by positivity)
  nlinarith

/-- **With no prime pair at gap `h`, the pair count is below `x/4`** once `x ≥ 2⁴¹`: it is at most
`2 log x · 2 √x log x` (`sumW_not_prime_le`). -/
theorem pairCount_lt_of_no_pair (x h : ℕ) (hx : 2 ^ 41 ≤ x)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p + h).Prime ∧ p + h ≤ x) : pairCount x h < (x : ℝ) / 4 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hxr : (2 : ℝ) ^ 41 ≤ x := by exact_mod_cast hx
  have h1 := pairCount_le_of_no_pair x h hx1 hno
  have h2 := RH.PrimesInAP.sumW_not_prime_le (x := (x : ℝ)) (by exact_mod_cast hx1)
  simp only [RH.PrimesInAP.sumW, Nat.floor_natCast] at h2
  have h3 := sixteen_log_sq_lt hxr
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have h4 : pairCount x h ≤ 4 * Real.sqrt x * Real.log x ^ 2 := by
    calc pairCount x h ≤ 2 * Real.log x * ∑ n ∈ Finset.Icc 1 x, (fun n => if n.Prime then 0 else Λ n) n := h1
      _ ≤ 2 * Real.log x * (2 * Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * Real.sqrt x * Real.log x ^ 2 := by ring
  have h5 : 16 * Real.sqrt x * Real.log x ^ 2 < Real.sqrt x * Real.sqrt x := by
    have := mul_lt_mul_of_pos_left h3 hs0
    linarith
  linarith

/-- **At an even gap the clocks favour pairs**: `𝔖(h) ≥ 2C₂ > 1`. -/
theorem one_le_singSeries (h : ℕ) (hh : 1 ≤ h) (he : Even h) : 1 ≤ singSeries h := by
  rw [singSeries_even h hh he]
  have hT := half_lt_twinConst
  have hP : 1 ≤ ∏ p ∈ h.primeFactors, (if p = 2 then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.prod_induction _ (fun a : ℝ => 1 ≤ a) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun p hp => ?_
    split_ifs with h2
    · exact le_rfl
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h3 : (3 : ℝ) ≤ p := by
        have := hp'.two_le
        have : 3 ≤ p := by omega
        exact_mod_cast this
      rw [le_div_iff₀ (by linarith)]
      linarith
  exact one_le_mul_of_one_le_of_one_le (by linarith) hP

end Assembly

/-- **Prime pairs at almost every gap, in mean square**: `Σ_{h ≤ x} (Σ_{n ≤ x − h} Λ(n)Λ(n + h) − 𝔖(h)(x − h))² ≤ C x^{11/4} log¹⁶ x`.
The bright fringes carry `𝔖_Q(h)(x − h)` (`bright_integral`), the faint background spreads over all gaps (`faint_sum`: Bessel and
the tree's GRH through `faint_background`), the fringes past `Q` carry little (`tail_sum`). -/
theorem almost_every_gap : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 16 ≤ x →
    ∑ h ∈ Finset.Icc 1 x, (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 ≤
      C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨CB, hCB, hB⟩ := bright_integral
  obtain ⟨CF, hCF, hF⟩ := Assembly.faint_sum
  obtain ⟨CT, hCT, hT⟩ := Assembly.tail_sum
  refine ⟨3 * (CB + CF + CT), by positivity, fun x hx => ?_⟩
  have hB' : ∑ h ∈ Finset.Icc 1 x, ‖Assembly.brightPart x h - ((Assembly.partialSeries x h * ((x : ℝ) - h) : ℝ) : ℂ)‖ ^ 2 ≤
      CB * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 := hB x hx
  have hF' := hF x hx
  have hT' := hT x hx
  have hsum : ∑ h ∈ Finset.Icc 1 x, (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 ≤
      3 * (∑ h ∈ Finset.Icc 1 x, ‖Assembly.brightPart x h - ((Assembly.partialSeries x h * ((x : ℝ) - h) : ℝ) : ℂ)‖ ^ 2 +
        ∑ h ∈ Finset.Icc 1 x, ‖Assembly.faintPart x h‖ ^ 2 +
        ∑ h ∈ Finset.Icc 1 x, ((singSeries h - Assembly.partialSeries x h) * ((x : ℝ) - h)) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => Assembly.pointwise x h
  linarith

open Classical in
/-- **Few exceptional gaps** (Chebyshev): at most `C x^{3/4} log¹⁶ x / ε²` gaps `h ≤ x` have
`|pairCount x h − 𝔖(h)(x − h)| > εx`. -/
theorem few_exceptional_gaps : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (ε : ℝ), 16 ≤ x → 0 < ε →
    (((Finset.Icc 1 x).filter (fun h => ε * x < |pairCount x h - singSeries h * ((x : ℝ) - h)|)).card : ℝ) ≤
      C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 / ε ^ 2 := by
  obtain ⟨C, hC, hA⟩ := almost_every_gap
  refine ⟨C, hC, fun x ε hx hε => ?_⟩
  set s := (Finset.Icc 1 x).filter (fun h => ε * x < |pairCount x h - singSeries h * ((x : ℝ) - h)|) with hs
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hεx : 0 < ε * x := mul_pos hε hx0
  have h1 : (s.card : ℝ) * (ε * x) ^ 2 ≤
      ∑ h ∈ Finset.Icc 1 x, (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 := by
    calc (s.card : ℝ) * (ε * x) ^ 2 = ∑ h ∈ s, (ε * x) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ s, (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hlt := (Finset.mem_filter.1 hh).2
          rw [← sq_abs (pairCount x h - singSeries h * ((x : ℝ) - h))]
          exact pow_le_pow_left₀ hεx.le hlt.le 2
      _ ≤ ∑ h ∈ Finset.Icc 1 x, (pairCount x h - singSeries h * ((x : ℝ) - h)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => sq_nonneg _
  have h2 := h1.trans (hA x hx)
  have hX : (x : ℝ) ^ (11 / 4 : ℝ) = (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    norm_num
  rw [hX] at h2
  rw [le_div_iff₀ (by positivity)]
  have hx2 : 0 < (x : ℝ) ^ 2 := by positivity
  have h3 : (s.card : ℝ) * ε ^ 2 * (x : ℝ) ^ 2 ≤ C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 * (x : ℝ) ^ 2 := by
    calc (s.card : ℝ) * ε ^ 2 * (x : ℝ) ^ 2 = (s.card : ℝ) * (ε * x) ^ 2 := by ring
      _ ≤ C * ((x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ 2) * Real.log x ^ 16 := h2
      _ = C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 * (x : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_right h3 hx2

open Classical in
/-- **Prime pairs at almost every even gap**: all but `C x^{3/4} log¹⁶ x` of the even `h ≤ x/2` have primes `p` and `p + h ≤ x`.
At even `h`, `𝔖(h) ≥ 2C₂ > 1`, so `𝔖(h)(x − h) ≥ x/2`; off the exceptional set at `ε = 1/4` the pair count is at least `x/4`,
while with no prime pair the prime powers `p^k`, `k ≥ 2`, leave it below `4 √x log² x < x/4`. -/
theorem prime_pairs_almost_every_gap : ∃ C : ℝ, ∃ x₀ : ℕ, 0 ≤ C ∧ ∀ x : ℕ, x₀ ≤ x →
    (((Finset.Icc 1 (x / 2)).filter (fun h => Even h ∧
        ¬ ∃ p : ℕ, p.Prime ∧ (p + h).Prime ∧ p + h ≤ x)).card : ℝ) ≤
      C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨C, hC, hE⟩ := few_exceptional_gaps
  refine ⟨16 * C, 2 ^ 41, by positivity, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (by norm_num) hx
  have hsub : (Finset.Icc 1 (x / 2)).filter (fun h => Even h ∧ ¬ ∃ p : ℕ, p.Prime ∧ (p + h).Prime ∧ p + h ≤ x) ⊆
      (Finset.Icc 1 x).filter (fun h => (1 / 4 : ℝ) * x < |pairCount x h - singSeries h * ((x : ℝ) - h)|) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    obtain ⟨⟨h1, h2⟩, heven, hno⟩ := hh
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, ?_⟩
    by_contra hle'
    have hle := not_lt.1 hle'
    have hS : 1 ≤ singSeries h := Assembly.one_le_singSeries h h1 heven
    have h2h : 2 * h ≤ x := by omega
    have h2hr : (2 : ℝ) * h ≤ x := by exact_mod_cast h2h
    have hxh0 : (0 : ℝ) ≤ (x : ℝ) - h := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith
    have hlow := (abs_le.1 hle).1
    have hmul : (x : ℝ) - h ≤ singSeries h * ((x : ℝ) - h) := le_mul_of_one_le_left hxh0 hS
    have hup := Assembly.pairCount_lt_of_no_pair x h hx hno
    linarith
  calc (((Finset.Icc 1 (x / 2)).filter (fun h => Even h ∧
        ¬ ∃ p : ℕ, p.Prime ∧ (p + h).Prime ∧ p + h ≤ x)).card : ℝ)
      ≤ (((Finset.Icc 1 x).filter
          (fun h => (1 / 4 : ℝ) * x < |pairCount x h - singSeries h * ((x : ℝ) - h)|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 / (1 / 4) ^ 2 := hE x (1 / 4) hx16 (by norm_num)
    _ = 16 * C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 := by ring

end RH.AlmostEveryGap

#print axioms RH.AlmostEveryGap.almost_every_gap
#print axioms RH.AlmostEveryGap.few_exceptional_gaps
#print axioms RH.AlmostEveryGap.prime_pairs_almost_every_gap
